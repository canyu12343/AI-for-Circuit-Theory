"""Replay atlas4 checks on a temporary copy, comparing deterministic output.
Run python -B -X utf8 tools/atlas.py --help from the repository root.
"""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
HERE = ROOT / 'topics/stability/peer/atlas4'
ANSWERS = ROOT / 'topics/stability/verification/atlas4.json'
GROUPS = {
    'quick': ['quartic_check', 'four_check', 'minimum_check', 'determinant_check'],
    'three': ['three_run'],
    'tables': ['cubic_run', 'catalogue_run', 'catalogue_check',
               'catalogue_partition', 'catalogue_audit', 'cubic_partition'],
    'cross': ['height_cross', 'degree_cross'],
    'quartic': ['quartic-12-4', 'quartic-11-5'],
    'catalogue': ['catalogue-2-4', 'catalogue-2-5', 'catalogue-3-4', 'catalogue-3-5']
}

def normalized(result):
    lines = re.sub(r' [0-9]+(?:\.[0-9]+)? CPU seconds', '', result).splitlines()
    return '\n'.join(line.rstrip() for line in lines).strip()+'\n'

def compare(name, result, expected):
    value = normalized(result)
    if '-' in name:
        exe, arg, n = name.split('-')
        last = 'Passed 0 classes.' if exe == 'quartic' else 'remaining formulas 0'
        if not value.endswith(last+'\n'):
            raise ValueError(f'{name} did not exclude all classes')
        count = 14 if n == '4' else 51
        rows = re.findall(r'^row (\d+)\.(\d+)\b', value, re.M)
        if rows[:count] != [(n,str(x)) for x in range(1,count+1)]:
            raise ValueError(f'{name} omitted one or more rows')
        extra = [('5','8'),('5','23')] if name=='catalogue-3-5' else []
        if rows[count:] != extra:
            raise ValueError(f'{name} did not match the expected follow-up checks')
    digest = hashlib.sha256(value.encode('utf8')).hexdigest()
    if digest != expected:
        print(value, file=sys.stderr)
        raise ValueError(f'{name} output differs from reference (got {digest})')

def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('groups', nargs='*', help='all, '+', '.join(GROUPS)+' (default quick)')
    cli.add_argument('--verbose', action='store_true', help='also print child output')
    a = cli.parse_args()
    groups = a.groups or ['quick']
    if groups == ['all']:
        groups = list(GROUPS)
    if any(g not in GROUPS for g in groups):
        cli.error('unknown group, see --help')
    env = dict(os.environ, PYTHONUTF8='1', PYTHONOPTIMIZE='0', OMP_NUM_THREADS='1')
    refs = json.loads(ANSWERS.read_text(encoding='utf8'))
    for key in dict.fromkeys(n for g in groups for n in GROUPS[g]):
        t = time.monotonic()
        print('Running '+key,flush=True)
        with tempfile.TemporaryDirectory(prefix='ct_atlas_') as tmp:
            work = Path(tmp)/'src'
            shutil.copytree(HERE, work, ignore=shutil.ignore_patterns('*.exe','*.o','__pycache__'))
            if '-' in key:
                unit,x,y = key.split('-')
                prog = Path(tmp)/'test.exe'
                subprocess.run(['g++','-std=c++17','-Wall','-Wextra','-O3',
                    unit+'_verify.cpp','-o',str(prog)], cwd=work,env=env,check=True)
                argv = [str(prog),x,y]
            else:
                argv = [sys.executable,'-B','-X','utf8',key+'.py']
            res = subprocess.run(argv,cwd=work,env=env,stdout=subprocess.PIPE,
                                 text=True,encoding='utf8')
            if a.verbose or res.returncode:
                print(res.stdout)
            res.check_returncode()
            compare(key,res.stdout,refs['output_sha256'][key])
        print(f'OK {key}  {time.monotonic()-t:.1f}s',flush=True)

if __name__ == '__main__':
    main()
