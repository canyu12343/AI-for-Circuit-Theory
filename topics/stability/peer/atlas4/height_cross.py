"""Second coefficient-height calculation for three.md and cubic.md.

The outer degree loops are imported from the supplied C++ programs.
The inner height search uses a separate integer-lattice implementation.
No rational row system is used in the new coefficient calculation.
"""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import os
import sys


root=Path(__file__).resolve().parent


def build_test(kind,work,env):
    cubic=(kind=='cubic')
    source='cubic_families.cpp' if cubic else 'degree_three.cpp'
    if cubic:
        tests=[('cubic_grid',0,0,0),('cubic_triple',1,0,0)]
    else:
        tests=[('grid_all',0,0,6),('triple_all',1,0,6),
               ('odd1',2,1,1),('odd34',2,3,4),('odd6',2,6,6)]
    src=(root/source).read_text(encoding='utf-8-sig')
    if cubic:
        src='#define CUBIC\n'+src
        src=src.replace('Tri tri;if(!tri.start(p,j))continue;', '')
        old='local.clear();explore(Rows{},tri);'
        new='alternate::verify(F,p,tau,-1);'
    else:
        old='local.clear();explore(Rows{},S.rank);'
        new='alternate::verify(F,P,tau,S.rank);'
    assert src.count(old)==1 and src.count('struct Run{')==1
    src='#include <map>\n'+src.replace(old,new).replace(
         'struct Run{','#include "height_cross.inc"\nstruct Run{')
    assert src.count('int main(int argc,char**argv){')==1
    src=src.replace('int main(int argc,char**argv){',
                    'int main(int argc,char**argv){\n study::alternate::read_records();')
    if cubic:
        src=src.replace('R.print();','')
        src=src.rsplit('}',1)[0]+' study::alternate::final_report();return 0;\n}\n'
    else:
        src=src.replace('a.print();','')
        src=src.rsplit(' return 0;',1)[0]+' study::alternate::final_report();return 0;\n}\n'
    cpp=work/(kind+'_alt.cpp')
    exe=work/(kind+'_alt.exe' if os.name=='nt' else kind+'_alt')
    cpp.write_text(src,encoding='utf-8')
    run(['g++','-std=c++17','-O3','-Wall','-Wextra','-I',str(root),
         str(cpp),'-o',str(exe)],check=True,cwd=work,env=env)
    for f,t,low,high in tests:
        args=[str(exe),str(t)] if cubic else [str(exe),str(t),str(low),str(high)]
        raw=(root/(f+'.txt')).read_text(encoding='utf-8-sig')
        print(f,flush=True)
        run(args,check=True,env=env,cwd=work,input=raw,text=True)


def execute(kinds):
    if not __debug__:
        raise RuntimeError('Keep assertions enabled')
    with TemporaryDirectory(dir=root) as name:
        work=Path(name)
        env=os.environ.copy()
        env.update(TEMP=name,TMP=name,TMPDIR=name)
        for kind in kinds:
            assert kind in ('three','cubic')
            build_test(kind,work,env)


if __name__=='__main__':
    execute(sys.argv[1:] or ('three','cubic'))
