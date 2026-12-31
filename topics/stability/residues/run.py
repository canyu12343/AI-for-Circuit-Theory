"""Deterministic, restartable modular exclusions. Only recorded rows are trusted."""
from pathlib import Path
import argparse
import concurrent.futures
import hashlib
import json
import os
import re
import sys
import shutil
import subprocess
import tempfile
import time

HERE=Path(__file__).resolve().parent
RINGS={61:768614336404564651,73:1795918038741070627}
EXT='.exe' if os.name=='nt' else ''
INITIAL={7: (335,1512),4:(559,2160),6:(335,1512)}

def build(h,work):
    dest=work/('verify'+str(h)+EXT)
    subprocess.run(['g++','-std=c++17','-O3','-Wall','-Wextra','-DPERIOD_HALF='+str(h),
                     str(HERE/'verify.cpp'),'-o',str(dest)],check=True,cwd=work)
    return dest

def hash_input():
    h=hashlib.sha256()
    for key in ('verify.cpp','mask_data.hpp'):
        h.update((HERE/key).read_bytes())
    return h.hexdigest()

def expected(family,h,n):
    M=RINGS[h]
    if pow(2,h,M)!=M-1:
        raise ValueError('bad modulus')
    y=2**n
    if family==4:
        H=1-2*y
        J=15+2*y
        K=11+2*y
        return [x%M for x in (1,H,J,K)], ((3-2*y)*(K**2-4*y*H**2))%M
    a=1+y**15
    b=1+y**14*a
    c=b+y**2
    d=1+y**4
    e=d+y**2
    f=e+y**12
    lab=[1,a,b,c,d,e,f] if family==7 else [1,1+y**2,1+y**2+y**14,c,e,f]
    return [x%M for x in lab], (c*c-y**27*f*f)%M

def shape(n):
    return list(range(1,52 if n%2 else 15))

def decode(s,f,h,n,rows):
    G=5 if n%2 else 4
    header,values,*more=s.splitlines()
    if header!=f'family={f} ring={h} modulus={RINGS[h]} gates={G}':
        raise ValueError(header)
    labels,t=expected(f,h,n)
    if not values.startswith(' '.join(map(str,labels))+f' N={n} T={t} R='):
        raise ValueError((values,labels,t))
    got=[(int(a),int(b)) for a,b in re.findall(r'(?m)^row (\d+)\.(\d+)\b',s)]
    if got!=[(G,i) for i in rows]:
        raise ValueError('missing or repeated checks '+str(got))
    tag,num,*hits=more[-1].split()
    hits=list(map(int,hits))
    if tag!='remaining'or int(num)!=len(hits) or hits!=sorted(set(hits)&set(rows)):
        raise ValueError('invalid final result '+more[-1])
    return hits

def file_name(directory,f,h,n):
    return directory/f'b{f}-h{h}-n{n:03}'

def save(path,value):
    tmp=path.with_suffix('.part')
    tmp.write_text(json.dumps(value,sort_keys=True,separators=(',',':'))+'\n',encoding='utf-8',newline='\n')
    os.replace(tmp,path)

def load(dir_,f,h,n,signature):
    file=file_name(dir_,f,h,n).with_suffix('.json')
    if not file.exists():
        return {}
    data=json.loads(file.read_bytes())
    if (data['family'],data['h'],data['n'],data['source'])!=(f,h,n,signature):
        raise ValueError(f'{file} has a different input digest or parameter, use a new output directory')
    known={}
    for num,probe in enumerate(data['runs']):
        if probe['log']!=file.stem+f'.{num}.log':
            raise ValueError(f'unexpected log name {file}')
        text=(dir_/probe['log']).read_bytes()
        if hashlib.sha256(text).hexdigest()!=probe['sha256']:
            raise ValueError(f'log digest {file}')
        rows=probe['rows']
        hits=decode(text.decode('utf-8'),f,h,n,rows)
        if hits!=probe['hits'] or not rows or rows!=sorted(set(rows)) or set(rows)-set(shape(n)) or any(i in known for i in rows):
            raise ValueError(f'mismatch in {file}')
        known.update({i:i in hits for i in rows})
    return known

def run_one(exe,dir_,f,h,n,rows,signature):
    if not rows or set(rows)-set(shape(n)) or rows!=sorted(set(rows)):
        raise ValueError('wrong row set')
    old=load(dir_,f,h,n,signature)
    todo=[i for i in rows if i not in old]
    if not todo:
        return
    if shutil.disk_usage(dir_).free < 2*2**30:
        raise RuntimeError('disk space under 2 GiB')
    stem=file_name(dir_,f,h,n)
    rec=stem.with_suffix('.json')
    data=json.loads(rec.read_bytes()) if rec.exists() else dict(family=f,h=h,n=n,source=signature,runs=[])
    log=stem.with_suffix('.'+str(len(data['runs']))+'.log')
    start=time.monotonic()
    print('start',f,h,n,len(todo),flush=True)
    with log.open('wb') as out:
        cmd=[str(exe),str(f),str(n),*map(str,todo)]
        subprocess.run(cmd,stdout=out,stderr=subprocess.STDOUT,check=True,cwd=exe.parent)
    raw=log.read_bytes()
    hits=decode(raw.decode('utf-8'),f,h,n,todo)
    data['runs'].append(dict(rows=todo,hits=hits,log=log.name,sha256=hashlib.sha256(raw).hexdigest()))
    save(rec,data)
    print('done',f,h,n,len(todo),round(time.monotonic()-start,1),'unresolved',hits,flush=True)

def needs(f,domain,dir_,signature,hs):
    pending={}
    computed={}
    for n in domain:
        remaining=set(shape(n))
        for h in hs:
            z=n%(2*h)
            if (h,z) not in computed:
                computed[h,z]=load(dir_,f,h,z,signature)
            remaining.difference_update(u for u,hit in computed[h,z].items() if not hit)
        if remaining:
            pending[n]=remaining
    return pending

def execute(args):
    folder=args.out.resolve()
    folder.mkdir(parents=True,exist_ok=True)
    sig=hash_input()
    f=args.family
    domain=[n for n in range(args.start,1+max(INITIAL[f])) if n<=INITIAL[f][n%2] and
        (not args.stop or n<=args.stop) and (args.parity=='both' or int(args.parity)==n%2)]
    if not domain:
        raise ValueError('no parameter selected')
    if len(set(args.rings))!=len(args.rings):
        raise ValueError('repeated ring')
    used=[]
    with tempfile.TemporaryDirectory(prefix='ct_residue_')as td:
        for h in args.rings:
            todo={}
            for n,remaining in needs(f,domain,folder,sig,used).items():
                todo.setdefault(n%(2*h),set()).update(remaining)
            used.append(h)
            if not todo or args.report:
                continue
            exe=build(h,Path(td))
            # At most one worker for a given residue. Different workers write disjoint logs.
            schedule=sorted(todo,key=lambda n:(-len(todo[n]),n))
            with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs)as pool:
                futures=[pool.submit(run_one,exe,folder,f,h,n,sorted(todo[n]),sig) for n in schedule]
                for u in concurrent.futures.as_completed(futures):
                    u.result()
    u=needs(f,domain,folder,sig,used)
    print(len(domain)-len(u),'of',len(domain),'fully excluded;',len(u),'still open',flush=True)
    if u:
        print('unresolved examples',[(n,len(v),sorted(v)[:5])for n,v in sorted(u.items())[:25]])
        return 1
    return 0

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--family',type=int,choices=INITIAL,default=7)
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--jobs',type=int,choices=range(1,9),default=1)
    p.add_argument('--start',type=int,default=1)
    p.add_argument('--stop',type=int)
    p.add_argument('--parity',choices=['0','1','both'],default='both')
    p.add_argument('--rings',type=int,nargs='+',choices=RINGS,default=list(RINGS))
    p.add_argument('--report',action='store_true')
    a=p.parse_args()
    if a.start<1 or a.start>max(INITIAL[a.family]) or (a.stop is not None and a.stop<a.start):
        p.error('empty or invalid range')
    if a.report:
        return execute(a)
    a.out.mkdir(parents=True,exist_ok=True)
    lock=a.out.resolve()/'.writer'
    try:
        with lock.open('x') as marker:
            print(os.getpid(),file=marker)
    except FileExistsError:
        sys.exit(f'Output locked by another run. If interrupted, confirm it is stopped before removing {lock}')
    try:
        return execute(a)
    finally:
        lock.unlink()

if __name__=='__main__':
    raise SystemExit(main())
