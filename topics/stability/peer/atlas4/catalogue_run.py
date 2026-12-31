"""Rebuild the degree-eight-in-X run of cubic_families.cpp.

The only two changes are upper bound 8 in place of 6 and retaining both
target spans 6 and 8. Earlier target spans are always bounded by 8.
"""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import os
import sys


def calculate(root,work):
    text=(root/'cubic_families.cpp').read_text(encoding='utf-8-sig')
    for old,new in [('int D=6,t=', 'int D=8,t='),
                    ('A.width()+base!=6','A.width()+base!=6&&A.width()+base!=8')]:
        assert text.count(old)==1
        text=text.replace(old,new)
    src=work/'catalogue_families.cpp'
    src.write_text(text,encoding='utf-8')
    env=os.environ.copy()
    env.update(TEMP=str(work),TMP=str(work),TMPDIR=str(work))
    exe=work/('catalogue_families.exe' if os.name=='nt' else 'catalogue_families')
    run(['g++','-O3','-std=c++17','-Wall','-Wextra',str(src),'-o',str(exe)],
        cwd=work,env=env,check=True)
    for t,name in enumerate(['catalogue_grid','catalogue_triple']):
        out=run([str(exe),str(t)],env=env,cwd=work,capture_output=True,
                text=True,check=True)
        rows=[list(map(int,r.split()[1:])) for r in out.stderr.splitlines()]
        assert len(rows)==44 and all(len(r)==8 for r in rows)
        totals=list(map(sum,zip(*rows)))
        assert len(out.stdout.splitlines())==totals[-1]
        print(name,*totals,flush=True)
        for suffix,actual in [('.txt',out.stdout),('_log.txt',out.stderr)]:
            path=root/(name+suffix)
            if '--record' in sys.argv:
                path.write_text(actual,encoding='utf-8')
            else:
                assert sorted(path.read_text(encoding='utf-8-sig').splitlines())==sorted(actual.splitlines())


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Keep assertions enabled')
    root=Path(__file__).resolve().parent
    with TemporaryDirectory(dir=root) as tmp:
        calculate(root,Path(tmp))
