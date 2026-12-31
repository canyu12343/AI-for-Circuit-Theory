"""Verify topology coverage across both implementations and replay a positive control."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from run import HERE

def check_mask():
    src = HERE.parent/'peer/atlas4'
    env = dict(os.environ, PYTHONUTF8='1')
    head = (HERE/'mask_data.hpp').read_text(encoding='utf-8-sig').strip()
    if head != (src/'mask_data.hpp').read_text(encoding='utf-8-sig').strip():
        raise ValueError('working masks differ from the atlas')
    made = subprocess.check_output(
        [sys.executable,'-B','-X','utf8',str(src/'shape_gen.py')],
        cwd=src,env=env,encoding='utf-8')
    if made.strip()!=head:
        raise ValueError('mask regeneration failed')
    subprocess.run([sys.executable,'-B','-X','utf8',str(src/'four_check.py')],
                   cwd=src,env=env,check=True)
    print('OK: regenerated masks and checked ordered topology coverage.',flush=True)

def positive():
    with tempfile.TemporaryDirectory(prefix='residue_control_') as tmp:
        exe = Path(tmp)/('positive.exe' if os.name=='nt' else 'positive')
        subprocess.run(['g++','-std=c++17','-O3','-Wall','-Wextra',str(HERE/'positive.cpp'),
                        '-o',str(exe)],cwd=tmp,check=True)
        subprocess.run([str(exe)],cwd=tmp,check=True)

if __name__=='__main__':
    if not __debug__:
        sys.exit('Assertions required.')
    check_mask()
    positive()
