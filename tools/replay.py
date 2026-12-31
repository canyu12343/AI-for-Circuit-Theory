"""Rebuild named Lean roots from source, kernel replay and inspect theorem dependencies.
Usage from repository root: python -B tools/replay.py QfReview
Uses only Python 3.10+ standard library and an existing Lean 4.36.0 toolchain.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
BASE = HERE.parent
CORE = {'Std', 'Init', 'Lean'}
FORBID = re.compile(r'\b(sorry|admit|axiom|native_decide|unsafe|sorryAx|ofReduceBool|implemented_by|admitAx|leanTrustCompiler)\b')
ALLOW = {'propext', 'Quot.sound', 'Classical.choice'}

def digest(b):
    return hashlib.sha256(b).hexdigest()

def source_order(src, names, ver):
    table = {}
    stack = set()
    def walk(n):
        if n.split('.')[0] in CORE:
            return
        if not re.fullmatch('[A-Za-z][A-Za-z0-9_]*', n) or n in stack:
            raise RuntimeError('invalid name or cyclic import '+n)
        if n in table:
            return
        stack.add(n)
        f = src/(n+'.lean')
        b = f.read_bytes()
        s = b.decode('utf-8-sig')
        if (bad := FORBID.search(s)):
            raise ValueError(f'{f.name} contains forbidden word {bad.group()}')
        deps = re.findall(r'(?m)^\s*import\s+([A-Za-z0-9._]+)', s)
        for dep in deps:
            walk(dep)
        key = digest((ver+digest(b)+''.join(table[v]['key'] for v in deps if v in table)).encode())
        table[n] = dict(sha256=digest(b), deps=deps, key=key)
        stack.remove(n)
    for name in names:
        walk(name)
        if name not in table:
            raise ValueError('root is not a project module')
    return table

def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('roots', nargs='+')
    cli.add_argument('--src',type=Path,default=BASE/'topics/stability/lean')
    cli.add_argument('--out',type=Path,default=BASE/'.local/audit')
    cli.add_argument('--index-only',action='store_true',help='Check imports and source text only. Does not run Lean.')
    a = cli.parse_args()
    src = a.src.resolve()
    out = a.out.resolve()
    if a.index_only:
        table = source_order(src, a.roots, '')
        print(f'{len(table)} modules, source checks only. No kernel run.')
        return
    t0 = time.monotonic()
    def run(cmd):
        proc = subprocess.run(list(map(str,cmd)),env=env,cwd=work,
                              stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding='utf-8',errors='replace')
        s = proc.stdout.strip()
        if proc.returncode or re.search('sorryAx|admitAx|leanTrustCompiler|ofReduceBool|error:',s):
            print(s[-3800:])
            raise RuntimeError((cmd[0],proc.returncode))
        for item in re.findall(r'depends on axioms: \[([^\]]*)\]',s):
            if not set(item.split(', ')) <= ALLOW:
                raise ValueError(item)
        return s
    out.mkdir(exist_ok=True,parents=True)
    with tempfile.TemporaryDirectory(prefix='build-',dir=out) as d:
        work = Path(d)
        env = dict(os.environ,LEAN_PATH=d,LEAN_NUM_THREADS='1')
        ver = run(['lean','--version'])
        if 'version 4.36.0,' not in ver:
            raise ValueError('Select Lean 4.36.0 first. Found '+ver)
        print(ver,flush=True)
        bindir = Path(run(['lean','--print-prefix']))/'bin'
        ext = '.exe' if os.name=='nt' else ''
        table = source_order(src, a.roots, ver)
        for i,(n,m) in enumerate(table.items(),1):
            print(f'[{i}/{len(table)}] {n}  {time.monotonic()-t0:.1f}s',flush=True)
            source = src/(n+'.lean')
            dest = work/(n+'.olean')
            trace = run([bindir/('lean'+ext),'-j1','-M','1500','-DwarningAsError=true',
                         '--root='+str(src),'-o',dest,source])
            if trace:
                (work/(n+'.stdout')).write_text(trace,encoding='utf-8')
            (work/(n+'.hash')).write_text(m['key']+' '+digest(dest.read_bytes()),encoding='ascii')
        for root in a.roots:
            print('leanchecker --fresh -v '+root, flush=True)
            result = run([bindir/('leanchecker'+ext),'--fresh','-v',root])
            if 'replaying '+root+' with --fresh' not in result.splitlines():
                raise ValueError('missing --fresh acknowledgment')
        manifest = dict(lean=ver,roots=a.roots,fresh=True,modules=table)
        path = work/'sources.json'
        path.write_text(json.dumps(manifest,indent=2)+'\n',encoding='utf-8')
        subprocess.run([sys.executable,'-B','-X','utf8',str(HERE/'inspect_env.py'),
            '--src',str(src),'--manifest',str(path),'--cache',str(work),'--out',str(work/'metrics')],
            check=True,env=env,cwd=work)
        name = '-'.join(a.roots)
        for p in [path,work/'metrics/environment.json',work/'metrics/counts.json']:
            (out/(name+'.'+p.name)).write_text(p.read_text(encoding='utf-8'),encoding='utf-8',newline='\n')
        print(f'OK: {len(table)} modules, kernel replay and transitive audit, {time.monotonic()-t0:.1f}s')

if __name__ == '__main__':
    main()
