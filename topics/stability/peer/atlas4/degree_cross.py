"""Recompute three.md by integral kernels and partition keys."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import os

root=Path(__file__).resolve().parent
tests=[('grid_all',0,0,6),('triple_all',1,0,6),
       ('odd1',2,1,1),('odd34',2,3,4),('odd6',2,6,6)]


def check():
    if not __debug__:
        raise RuntimeError('Keep assertions enabled')
    with TemporaryDirectory(dir=root) as name:
        work=Path(name)
        env=os.environ.copy()
        env.update(TEMP=name,TMP=name,TMPDIR=name)
        exe=work/('degree_cross.exe' if os.name=='nt' else 'degree_cross')
        run(['g++','-O3','-Wall','-Wextra','-std=c++17',
             str(root/'degree_cross.cpp'),'-o',str(exe)],cwd=work,env=env,check=True)
        for tag,t,lo,hi in tests:
            print(tag,flush=True)
            records=(root/(tag+'.txt')).read_text(encoding='utf-8-sig')
            run([str(exe),str(t),str(lo),str(hi)],env=env,cwd=work,
                text=True,input=records,check=True)


if __name__=='__main__':
    check()
