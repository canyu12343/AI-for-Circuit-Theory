"""Post-build theorem dependency audit for replay.py."""
from pathlib import Path
import os,sys,collections,hashlib,json,re,subprocess,tempfile,argparse
D=Path(__file__).resolve().parent
R=D.parent
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--strict-runtime',action='store_true',help='Also reject automatic Lean constructor-index codegen and recursive compiler auxiliaries. Separate from kernel audit.')
    ap.add_argument('--manifest',type=Path,default=D/'initial.json')
    ap.add_argument('--out',type=Path,default=D/'metrics')
    ap.add_argument('--cache',type=Path,default=R/'cache')
    ap.add_argument('--src',type=Path,required=True)
    a=ap.parse_args()
    manifest=json.loads(a.manifest.read_bytes())
    c=a.cache.resolve()
    env=dict(os.environ,LEAN_NUM_THREADS='1',LEAN_PATH=str(c))
    v=subprocess.check_output(['lean','--version'],cwd=c,env=env,encoding='utf8').strip()
    if v!=manifest['lean']:raise RuntimeError('Build with exact local Lean version and pass the new build manifest.')
    modules=manifest['modules']
    def check():
        values={}
        for name,b in modules.items():
            if digest(a.src/(name+'.lean'))!=b['sha256']:raise RuntimeError(name)
            h=digest(c/(name+'.olean'))
            if (c/(name+'.hash')).read_text().strip()!=b['key']+' '+h:raise RuntimeError(name)
            values[name]=h
        return values
    before=check()
    code='import Lean\n'+''.join('import '+n+'\n'for n in manifest['roots'])
    code+=(D/'env.lean.in').read_text(encoding='utf8').replace('MODULES_HERE',' '.join(sorted(modules)))
    with tempfile.TemporaryDirectory(prefix='ref_env_') as t:
        f=Path(t)/'Inspect.lean'
        f.write_text(code,encoding='utf8')
        msg=subprocess.run(['lean','-j1','-DwarningAsError=true','-M','2650',str(f)],cwd=R,env=env,
               stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding='utf8')
        if msg.returncode:print(msg.stdout[-2600:]);raise RuntimeError(msg.returncode)
    if before!=check():raise RuntimeError('unstable .olean')
    def rec(k):return [json.loads(l[len(k):])for l in msg.stdout.splitlines()if l.startswith(k)]
    mods=dict(rec('AUDMOD '));decls=rec('AUDDECL ');graph,=rec('AUDGRAPH ')
    hist=collections.Counter(d['module']for d in decls)
    if set(mods)!=set(modules)or hist!=collections.Counter(mods):
        print('absent',sorted(set(modules)-set(mods))[:30],'extra',sorted(set(mods)-set(modules))[:30],'incomplete',[(n,z,hist[n])for n,z in mods.items()if hist[n]!=z][:40])
        (c/'problem.out').write_text(msg.stdout,encoding='utf8')
        raise RuntimeError('incomplete modules')
    kinds=collections.Counter(d['kind'] for d in decls)
    flags={k:[x['name']for x in decls if x[k]]for k in ['lowlevel','redirect','partialFlag']}
    flags['shadowed']=[x['name']for x in decls if not x['sameBody']]
    data=dict(roots=manifest['roots'],lean=v,modules=len(mods),declarations=len(decls),kinds=kinds,
              graph=graph,flags=flags)
    print({**data,'flags':{k:len(v) for k,v in flags.items()}})
    a.out.mkdir(exist_ok=True,parents=True)
    for k,v in [('environment',data),('counts',mods),('oleans',before)]:
        (a.out/(k+'.json')).write_text(json.dumps(v,ensure_ascii=False,indent=2)+'\n',encoding='utf8')
    # Lean generates ctorIdx plus native compiler stubs when defining inductives.
    # Accept only this exact form, gated by the independent logical traversal.
    target={v['name']:v['redirect'] for v in decls if v['redirect']}
    constructors={v['name'] for v in decls if v['kind']=='inductive'}
    if any(not k.endswith('.ctorIdx') or k[:-8] not in constructors or k+'._impl'!=v for k,v in target.items()):raise RuntimeError(target)
    if set(flags['lowlevel'])!=set(target.values()):raise RuntimeError('unexpected compiler implementation')
    if any(not k.endswith('._unsafe_rec')for k in flags['partialFlag']):raise RuntimeError('unexpected compiler recursion')
    # The reference to a logical ctorIdx declaration is distinct from a logical
    # dependency on its compiler-only target. The latter is rejected as unsafe.
    if not set(graph['projectRedirects'])<=set(target):raise RuntimeError('unknown redirect in graph')
    if a.strict_runtime and (flags['redirect'] or flags['lowlevel'] or flags['partialFlag']):raise RuntimeError('compiler metadata present')
    if kinds['axiom'] or flags['shadowed'] or graph['unsafe'] or graph['partial'] or graph['unknown'] or not set(graph['axioms'])<={'propext','Classical.choice','Quot.sound'}:raise RuntimeError('audit findings')
if __name__=='__main__':main()
