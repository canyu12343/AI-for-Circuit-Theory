"""Check a normalized record, expand congruence masks and optionally compare fresh runs.

A successful record audit is bookkeeping. Only executing the finite solver
or an independent proof checks mathematical nonmembership.
"""
import argparse
import json
from pathlib import Path
import re
import run

HERE=Path(__file__).resolve().parent
OUT=HERE.parent/'verification'
TESTS={
    'seven-one':(7,[1],[61]),
    'quartic-eleven':(4,[11],[61]),
    'seven-even':(7,list(range(2,193,2)),[61,73]),
}

def code():
    return run.hash_input()

def transcript(folder,f,h,z):
    states=run.load(folder,f,h,z,code())
    if not states:
        raise ValueError(f'no recorded rows for {f} {h} {z}')
    # Ignore timings, file-system paths and scheduling decisions.
    # Include all deterministic header fields and the final solver output.
    path=run.file_name(folder,f,h,z).with_suffix('.json')
    rec=json.loads(path.read_bytes())
    pieces=[]
    for part in rec['runs']:
        lines=(folder/part['log']).read_text(encoding='utf-8').splitlines()
        normal=[re.sub(r' +[0-9]+\.[0-9]+ s$','',s).rstrip() for s in lines]
        pieces.append({'rows':part['rows'],'lines':normal})
    return pieces

def generate(name,folder):
    f,ns,hs=TESTS[name]
    need={n:set(run.shape(n)) for n in ns}
    jobs=[]
    for h in hs:
        for z in sorted({n%(2*h) for n,rows in need.items() if rows}):
            task=transcript(folder,f,h,z)
            jobs.append({'ring':h,'index':z,'runs':task})
            for r in task:
                gone=set(r['rows'])-set(run.decode('\n'.join(r['lines']),f,h,z,r['rows']))
                for n,rows in need.items():
                    if n%(2*h)==z:
                        rows.difference_update(gone)
    return {'solver_sha256':code(),'test':name,'family':f,'first':ns[0],'last':ns[-1],'jobs':jobs}

def audit(rec,name):
    f,ns,hs=TESTS[name]
    known={}
    if (rec['test'],rec['family'],rec['first'],rec['last'],rec['solver_sha256'])!=(name,f,ns[0],ns[-1],code()):
        raise ValueError(f'wrong problem or source for {name}')
    for job in rec['jobs']:
        h,z=job['ring'],job['index']
        if h not in hs or z not in {n%(2*h) for n in ns} or not job['runs']:
            raise ValueError((name,h,z))
        for result in job['runs']:
            rows=result['rows']
            if rows!=sorted(set(rows)) or not rows or set(rows)-set(run.shape(z)):
                raise ValueError((h,z,rows))
            log='\n'.join(result['lines'])
            hits=run.decode(log,f,h,z,rows)
            # An all-zero output is deliberately retained as undecided.
            labels,t=run.expected(f,h,z)
            if not t and rows!=hits:
                raise ValueError('zero was accidentally excluded')
            for i in rows:
                if (h,z,i) in known:
                    raise ValueError('job repeated')
                known[h,z,i]=(i not in hits)
    counts={h:0 for h in hs}
    for n in ns:
        for i in run.shape(n):
            for h in hs:
                z=n%(2*h)
                if not known.get((h,z,i),False):
                    continue
                if n%2!=z%2 or run.expected(f,h,n)!=run.expected(f,h,z):
                    raise ArithmeticError('residue substitution')
                counts[h]+=1
                break
            else:
                raise ValueError(f'no exclusion at N={n} class {i}')
    print(name,len(ns),'indices,',len(rec['jobs']),'residue jobs,',len(known),'row tests, coverage',counts)
    return known

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('test',choices=sorted(TESTS),nargs='?')
    parser.add_argument('--compare',type=Path,help='directory of recomputed solver logs')
    parser.add_argument('--export',type=Path,help='maintainer: create a new record from this directory')
    args=parser.parse_args()
    if (args.compare or args.export) and args.test is None:
        parser.error('please provide a single test name')
    for name in ([args.test] if args.test else TESTS):
        path=OUT/(name+'.json')
        if args.export:
            evidence=generate(name,args.export)
            audit(evidence,name)
            # Export only to a new file. Do not silently change a reviewed record.
            with path.open('x',encoding='utf-8',newline='\n') as dest:
                dest.write(json.dumps(evidence,separators=(',',':'))+'\n')
        current=json.loads(path.read_bytes())
        states=audit(current,name)
        if args.compare:
            fresh=generate(name,args.compare)
            if audit(fresh,name)!=states:
                raise ValueError('different row results or coverage')
            print('All per-class decisions agree.')
            print('Identical normalized transcript:',fresh==current)

if __name__=='__main__':
    main()
