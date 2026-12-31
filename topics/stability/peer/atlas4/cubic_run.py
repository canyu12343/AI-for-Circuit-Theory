"""Rebuild and compare cubic.md using one thread, then check certificates."""
from collections import Counter
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import os
import sys


def rebuild(cwd,work):
    env = os.environ.copy()
    env.update(TMPDIR=str(work), TEMP=str(work), TMP=str(work))
    exe=work/('cubic_families.exe' if os.name=='nt' else 'cubic_families')
    run(['g++','-O3','-std=c++17','-Wall','-Wextra',str(cwd/'cubic_families.cpp'),
         '-o',str(exe)],cwd=cwd,env=env,check=True)
    print('type assignments partitions mod9 sign_masks affine terminals integral retained')
    for t,name in enumerate(('cubic_grid','cubic_triple')):
        rec=run([str(exe),str(t)],cwd=cwd,env=env,check=True,
                capture_output=True,text=True)
        raw=(cwd/(name+'.txt')).read_text(encoding='utf-8-sig')
        log=(cwd/(name+'_log.txt')).read_text(encoding='utf-8-sig')
        assert Counter(rec.stdout.splitlines())==Counter(raw.splitlines())
        assert rec.stderr.splitlines()==log.splitlines()
        rows=[list(map(int,r.split()[1:])) for r in log.splitlines()]
        assert all(len(r)==8 for r in rows)
        totals=list(map(sum,zip(*rows)))
        assert len(raw.splitlines())==totals[-1]
        print(t,*totals,flush=True)
    run([sys.executable,'-B','-X','utf8',str(cwd/'cubic_check.py')],
        cwd=cwd,env=env,check=True)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Keep assertions enabled')
    cwd=Path(__file__).resolve().parent
    with TemporaryDirectory(dir=cwd) as temp:
        rebuild(cwd,Path(temp))
