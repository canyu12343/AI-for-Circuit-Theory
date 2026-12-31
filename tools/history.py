"""Select the dependency closure of a historical Lean entry. No compiler invocation.
Python 3.10+. No downloads, shell commands, or archive path extraction.
"""
import argparse
from contextlib import ExitStack
import hashlib
import json
from pathlib import Path
import re
from zipfile import ZipFile

BASE = Path(__file__).resolve().parents[1]
HOME = BASE / 'topics/formal/sources'
TAG = 'Research-Extensions'
NAME = re.compile(r'[A-Za-z][A-Za-z0-9_]*')
CORE = {'Init', 'Lean', 'Std'}
WORDS = re.compile(r'\b(sorry|admit|axiom|native_decide|unsafe|sorryAx|ofReduceBool|implemented_by|admitAx|leanTrustCompiler)\b')

def sha(b):
    return hashlib.sha256(b).hexdigest()

def verify_pack(p, expected=None):
    p = p.resolve()
    if not p.is_relative_to(BASE/'topics') or p.suffix != '.zip':
        raise ValueError('archive outside topics')
    rel = p.relative_to(BASE).as_posix()
    actual = sha(p.read_bytes())
    if expected and actual != expected:
        raise ValueError(f'incompatible archive {rel}')
    lines = (BASE/'SHA256SUMS').read_text(encoding='utf8').splitlines()
    if actual+'  '+rel not in lines:
        raise ValueError(f'digest mismatch {rel}')
    return p

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('entries', nargs='*', help='module names without extension')
    parser.add_argument('--baseline', action='store_true', help='select the ReviewFinal archive alone')
    action = parser.add_mutually_exclusive_group()
    action.add_argument('--list', action='store_true')
    action.add_argument('--all', action='store_true', help='verify the full index')
    parser.add_argument('--out', type=Path, help='write sources to a NEW directory')
    args = parser.parse_args()
    if (args.list and (args.out or args.entries)) or (args.all and args.entries):
        parser.error('choose --list, --all or specific entries')
    with ExitStack() as scope:
        opened = {}
        def open_pack(key, path, expected=None):
            if key not in opened:
                z = scope.enter_context(ZipFile(verify_pack(path, expected)))
                if len(z.namelist()) != len(set(z.namelist())):
                    raise ValueError(f'duplicate name in {key}')
                opened[key] = z
            return opened[key]

        if args.baseline:
            z = open_pack('ReviewFinal', HOME/'ReviewFinal.zip')
            data = json.loads(z.read('manifest.json'))
            rows = {n:['ReviewFinal','lean/'+n+'.lean',v['source'],
                       [k for k in v['deps'] if k.split('.')[0] not in CORE]]
                    for n,v in data.items()}
            packs = {}
        else:
            z = open_pack(TAG, HOME/(TAG+'.zip'))
            data = json.loads(z.read('index.json'))
            if data.get('format') != 1:
                raise ValueError('unknown index version')
            rows = data['modules']
            packs = data['packs']
        external = set()
        for n, (_,member,h,deps) in rows.items():
            if not NAME.fullmatch(n) or Path(member).name != n+'.lean' or not re.fullmatch('[a-f0-9]{64}',h):
                raise ValueError(n)
            external.update(deps)
        if external - rows.keys():
            raise ValueError('unresolved imports: '+str(external - rows.keys()))
        roots = sorted(rows.keys() - external)
        if args.list:
            print(len(rows), 'modules,', len(roots), 'unimported entries')
            print('\n'.join(roots))
            return
        if not args.all and not args.entries:
            parser.error('give entries, --list or --all')
        included, visiting = {}, set()
        def add(n):
            if n in included:
                return
            if n in visiting or n not in rows:
                raise ValueError('unknown module or cyclic import '+n)
            visiting.add(n)
            for dep in rows[n][3]:
                add(dep)
            visiting.remove(n)
            included[n] = rows[n]
        for n in (sorted(rows) if args.all else args.entries):
            add(n)
        if args.out:
            args.out.mkdir(exist_ok=False,parents=True)
        for n,(key,member,h,deps) in included.items():
            if key not in opened:
                path,expected = packs[key]
                open_pack(key,BASE/path,expected)
            buf = opened[key].read(member)
            if sha(buf) != h:
                raise ValueError('source digest: '+n)
            s = buf.decode('utf-8-sig')
            if WORDS.search(s):
                raise ValueError('forbidden word: '+n)
            got = [b for b in re.findall(r'(?m)^\s*import\s+([A-Za-z0-9._]+)',s)
                   if b.split('.')[0] not in CORE]
            if set(got) != set(deps):
                raise ValueError('import mismatch: '+n)
            if args.out:
                with (args.out/(n+'.lean')).open('xb') as f:
                    f.write(buf)
        print(f'OK: {len(included)} sources, {len(opened)} archives. No kernel run.')

if __name__ == '__main__':
    main()
