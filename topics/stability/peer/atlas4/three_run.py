"""Recompute and compare all tables for three.md. Python 3.9+, g++ 17 mode."""
from collections import Counter
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import os
import sys


def rebuild(cwd, work):
    env = os.environ.copy()
    env.update(TMPDIR=str(work), TEMP=str(work), TMP=str(work))
    exe = work / ('degree_three.exe' if os.name=='nt' else 'degree_three')
    run(['g++','-O3','-std=c++17','-Wall','-Wextra',str(cwd/'degree_three.cpp'),
         '-o',str(exe)], cwd=cwd, env=env, check=True)
    table = [[0]*8 for _ in range(3)]
    for t,first,last,name in [(0,0,6,'grid_all'), (1,0,6,'triple_all'),
                                (2,1,1,'odd1'), (2,3,4,'odd34'), (2,6,6,'odd6')]:
        rec = run([str(exe),str(t),str(first),str(last),'emit'],cwd=cwd,env=env,
                  check=True,capture_output=True,text=True)
        raw = (cwd/(name+'.txt')).read_text(encoding='utf-8-sig')
        log = (cwd/(name+'_log.txt')).read_text(encoding='utf-8-sig')
        assert Counter(rec.stdout.splitlines()) == Counter(raw.splitlines())
        assert rec.stderr.splitlines()==log.splitlines()
        size = 0
        for line in log.splitlines():
            if not line.startswith(' '):
                continue
            rank,*cols = map(int,line.split())
            assert 0 <= rank <= 6 and len(cols)==8
            for j,v in enumerate(cols):
                table[t][j] += v
            size += cols[-1]
        assert size==len(raw.splitlines())
        print(name,size,'records matched',flush=True)
    print('type states all mod3 signs explored solutions actual hard')
    for t,row in enumerate(table):
        print(t,*row)
    print('total',*map(sum,zip(*table)),flush=True)
    run([sys.executable,'-B','-X','utf8',str(cwd/'three_verify.py')],
        cwd=cwd,env=env,check=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    cwd = Path(__file__).resolve().parent
    with TemporaryDirectory(dir=cwd) as work:
        rebuild(cwd,Path(work))
