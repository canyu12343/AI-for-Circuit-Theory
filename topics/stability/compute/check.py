"""Reproduce the two independent alternating-cost obstructions.
Requires unoptimized Python >=3.10 (-B is fine), g++ or compatible C++17.
Use --resume and a private cache directory only for trusted checkpoints.
"""
from pathlib import Path
import argparse,hashlib,json,subprocess,os,time,tempfile,sys,math
from topologies import graphs,collect
if not __debug__:raise RuntimeError("assertions must be enabled")
root=Path(__file__).resolve().parent
def digest(data):return hashlib.sha256(data).hexdigest()
def dump(x):return (json.dumps(x,sort_keys=True,separators=(',',':'))+'\n').encode()
def words(K):
    return ''.join(str(j)for j in K)
def expand(s):return [i+j for i in s for j in s]
def vec(d,sign,p,mode):
    u=[0]*p
    for j,b in zip(d,sign):u[j%p]+=(-1)**(mode*j)*b
    s=sum(u)*pow(p,-1,3)
    return [(v-s)%3 for v in u]
def masks(v):
    return tuple(sum(1<<i for i,a in enumerate(v) if a==x)for x in (1,2))
def field(mode,p):
    A=[[0],[0,15],[0,14,29],[0,2,14,29],[0,4],[0,2,4],[0,2,4,12]]
    t=expand(A[3])+[i+27 for i in expand(A[6])]
    return [masks(vec(a,[1]*len(a),p,mode))for a in A]+[masks(vec(t,[1]*16+[-1]*16,p,mode))]
def patterns(n):
    direct=graphs(n);reverse=sorted(set(collect([0,0],n-1,())))
    assert reverse==sorted(direct)
    assert [len(direct),sum(map(len,direct.values()))] in [[1,1],[2,2],[5,7],[15,38],[54,295]]
    return reverse
def source(engine,mode,planted=False):
    p=[43,53][engine]
    rows=patterns(4+mode)
    if engine: rows=sorted(graphs(4+mode))
    # The planted positive case uses the actual five-gate even construction.
    if planted:
        assert mode==0
        g=((0,0),(1,1),(1,2),(2,3),(3,4))
        w,=[z for z,t in graphs(5).items() if g in t]
        rows=[w]*(15 if not engine else 1)
    if not engine:
        out=['7']+['%d %d'%v for v in field(mode,p)]+[str(len(rows))]
    else:
        out=[str(mode)+' '+str(len(rows))]
    for i,(v,r)in enumerate(rows):
        row=[words(v),str(len(r))]+list(map(words,r))
        out.append(' '.join(([str(i)]if not engine else [])+row))
    return ('\n'.join(out)+'\n').encode()
def theory():
    for p in (43,53):
        assert all(p%i for i in range(2,math.isqrt(p)+1))
        assert next(e for e in range(1,p) if pow(3,e,p)==1)==p-1
    assert math.isqrt(5**5)==55 and 5*4**4<43**2
    assert (1<<5)*4+32<2**8 and 7*7*55==2695
    for n in range(1,6):patterns(n)
    for n in [2,3,17,39,46,2696,2697]:
        x=2**n
        u=1+x**15;v=1+x**14*u;c=v+x**2
        a=1+x**4;b=a+x**2;d=b+x**12
        t=c*c-x**27*d*d
        assert 1<a<b<d<u<v<c<t
        w=x**27*d-c;s=w+x**2*w+x**31*d+x**39*d
        assert 0<w<s<x**29*c and t==x**29*c-s+x**14*c
        if n%2==0:
            y=2**(n//2)
            h=c-y**27*d;assert h>0
            l=h+y**23*h;k=h+y**4*l;f=l+y**3*k
            assert t==k+y**28*f
def compile_engine(engine,cxx,tmp):
    src=root/['first.cpp','second.cpp'][engine]
    exe=tmp/(src.stem+('.exe'if os.name=='nt'else ''))
    subprocess.run([cxx,'-std=c++17','-O3','-march=native',str(src),'-o',str(exe)],check=True)
    return exe
def control(exe,k):
    s=subprocess.run([str(exe)],input=source(k,0,True),capture_output=True)
    assert s.returncode==[1,31][k] and [b'MATCH 0',b'unexpected representation 33 2'][k]in s.stdout+s.stderr,(s.returncode,s.stdout,s.stderr)
    print('positive control: found the even five-gate pattern in engine',k+1,flush=True)
def test(exe,k,mode):
    data=source(k,mode);p=[43,53][k]
    u,v=field(mode,p)[-1]
    start=time.monotonic()
    proc=subprocess.Popen([str(exe)],stdin=subprocess.PIPE,stdout=subprocess.PIPE)
    proc.stdin.write(data);proc.stdin.close()
    lines=[]
    for b in proc.stdout:
        s=b.decode('ascii').strip().split()
        if s[0]=='ok':
            if int(s[1])%5==0:print(k,mode,*s,flush=True)
            lines.append(s[:-1])
        else:lines.append(s)
    proc.stdout.close()
    if proc.wait()!=0:raise RuntimeError(lines[-1])
    z=patterns(mode+4)
    assert len(lines)==len(z)+2 and lines[-1]==['passed',str(len(z))]
    for i,row in enumerate(lines[1:-1]):
        assert len(row)==4 and row[:3]==['ok',str(i),words(z[i][0])]
        assert int(row[-1])>0 or (not k and len(z[i][0])>=5)
    if not k:
        assert lines[0]==['EABF','7',str(2008+mode),str([361123,361792][mode]),'43',lines[0][-1]]
        x,y=map(int,lines[0][-1].split(':'))
        def rot(a,n):return ((a<<n)|(a>>(p-n)))&((1<<p)-1)
        assert any((rot(u,j),rot(v,j)) in [(x,y),(y,x)] for j in range(p))
    else:
        assert lines[0]==['sets',str(mode),'7','2499',str([567456,567452][mode]),str(u|v),str(v)]
    print('passed',p,mode,len(z),'in',round(time.monotonic()-start,2),'s',flush=True)
    return dict(input=digest(data),field=p,mode=mode,lines=lines)
def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--resume',type=Path)
    ap.add_argument('--cxx',default=os.getenv('CXX','g++'))
    ap.add_argument('--save',action='store_true',help='create the record only if absent')
    args=ap.parse_args()
    if os.name=='nt':
        import ctypes
        from ctypes import wintypes
        kernel=ctypes.WinDLL("kernel32",use_last_error=True)
        kernel.GetCurrentProcess.restype=wintypes.HANDLE
        kernel.SetPriorityClass.argtypes=[wintypes.HANDLE,wintypes.DWORD]
        kernel.SetPriorityClass.restype=wintypes.BOOL
        if not kernel.SetPriorityClass(kernel.GetCurrentProcess(),0x4000):
            print("priority unchanged (Windows error %s)"%ctypes.get_last_error(),file=sys.stderr)
    files={f:digest((root/f).read_bytes()) for f in ['check.py','topologies.py','first.cpp','second.cpp']}
    if not (root/"certificate.json").exists() and not args.save:
        raise FileNotFoundError("Missing certificate.json, use --save for first creation")
    theory()
    rows=[];reuse=0
    if args.resume:
        folder=args.resume/digest(dump(files))[:24];folder.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory()as temp:
        for k in range(2):
            exe=compile_engine(k,args.cxx,Path(temp))
            control(exe,k)
            for mode in range(2):
                cache=folder/f'{k}-{mode}.json'if args.resume else None
                if cache and cache.exists():
                    row=json.loads(cache.read_bytes());reuse+=1
                    assert row['input']==digest(source(k,mode))
                else:
                    row=test(exe,k,mode)
                    if cache:
                        tmp=cache.with_suffix('.part')
                        tmp.write_bytes(dump(row));tmp.replace(cache)
                rows.append(row)
    assert files=={f:digest((root/f).read_bytes())for f in files}
    data=dump(dict(files=files,rows=rows))
    r=root/'certificate.json'
    if args.save and not r.exists():r.write_bytes(data)
    assert r.read_bytes()==data
    print('PASS repeated',len(rows)-reuse,'trusted checkpoints',reuse,'SHA256',digest(data))
if __name__=='__main__':main()
