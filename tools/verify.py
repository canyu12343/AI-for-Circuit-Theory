"""Check the public inventory, local documentation links and archive integrity."""
from pathlib import Path
from urllib.parse import unquote
import argparse,hashlib,re,subprocess,zipfile

root=Path(__file__).resolve().parents[1]
catalog=root/'SHA256SUMS'
def digest(p):
    h=hashlib.sha256()
    with p.open('rb') as f:
        for b in iter(lambda:f.read(1024*1024),b''):
            h.update(b)
    return h.hexdigest()

def generate():
    tracked=subprocess.check_output(['git','ls-files','-z'],cwd=root).decode().split('\0')
    return ''.join(digest(root/s)+'  '+s+'\n' for s in sorted(tracked) if s and s!='SHA256SUMS')

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write',action='store_true',help='maintainers only, after staging files')
    args=ap.parse_args()
    if args.write:
        with catalog.open('w',encoding='utf-8',newline='\n') as f:
            f.write(generate())
    data=catalog.read_text(encoding='utf-8').splitlines()
    seen=set()
    for line in data:
        code,s=line.split('  ',1)
        p=(root/s).resolve()
        if not p.is_relative_to(root) or p in seen or not p.is_file() or digest(p)!=code:
            raise RuntimeError('unverified '+s)
        seen.add(p)
        if p.suffix=='.zip':
            with zipfile.ZipFile(p) as z:
                if z.testzip() is not None:
                    raise RuntimeError('damaged archive '+s)
                for n in z.namelist():
                    if not (root/n).resolve().is_relative_to(root):
                        raise RuntimeError('archive member outside project')
    for p in sorted(seen):
        if p.suffix!='.md':continue
        for q in re.findall(r'\]\(([^()\n]+)\)',p.read_text(encoding='utf-8')):
            if q.startswith(('https://','http://','#','mailto:')):continue
            dest=(p.parent/unquote(q.split('#')[0])).resolve()
            if dest not in seen and dest!=catalog and not (dest/'README.md').is_file():
                raise RuntimeError(f'broken link in {p.name} -> {q}')
    print(f'OK: {len(seen)} files, archive CRCs and local Markdown links')

if __name__=='__main__':main()
