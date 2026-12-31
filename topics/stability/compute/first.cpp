// Reverse enumeration in the first field. Sign and phase are exact.
// F3[Z] / (1+Z+...+Z^(p-1)). Each class has a unique lift of value 0 at 1.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cassert>
#include <iostream>
#include <ctime>
#include <vector>
#include <string>
#include <utility>
#include <cstdlib>
#ifdef NDEBUG
#error need assertions
#endif
using namespace std;
using I=uint64_t;
using N=unsigned;
constexpr N p=43, q=2*p;
constexpr I M=(I(1)<<p)-1;
struct V {
    I a,b;
    bool operator==(V y)const{return a==y.a&&b==y.b;}
    bool operator<(V y)const{return a<y.a||(a==y.a&&b<y.b);}
    bool nz()const{return (a|b)!=0;}
    V operator-()const{return {b,a};}
    V operator+(V y)const{
        I z=~(a|b),w=~(y.a|y.b);
        return {(z&y.a)|(w&a)|(b&y.b), (z&y.b)|(w&b)|(a&y.a)};
    }
    V operator-(V y)const{return *this + -y;}
    V rot(N i=1)const{return {((a<<i)&M)|(a>>(p-i)),((b<<i)&M)|(b>>(p-i))};}
    V unit(N i)const{return (i>=p)?-rot(i-p):rot(i);}
    V operator*(V y)const{
        // Any shift of the representative by the all-ones polynomial suffices.
        I u=a,v=b,w=M^a^b;
        int x=__builtin_popcountll(a),t=__builtin_popcountll(b);
        if(x>=t && x>int(p)-x-t)u=b,v=w;
        else if(t>=x && t>int(p)-x-t)u=w,v=a;
        V s{0,0};
        for(;u;u&=u-1)s=s+y.rot(__builtin_ctzll(u));
        for(;v;v&=v-1)s=s-y.rot(__builtin_ctzll(v));
        return s;
    }
    V inv()const;
    V canon()const{
        I h=a|b;
        if(!h)return *this;
        if(h==M){
            V z=*this;
            for(N i=0;i<p;i++)z=min(z,unit(i)),z=min(z,-unit(i));
            return z;
        }
        I u=h;
        for(N i=1;u&(u-1);i++){
            I v=u&((h>>i)|(h<<(p-i)));
            if(v)u=v;
        }
        V z=rot(p-__builtin_ctzll(u));
        return (z.a&1)?z:-z;
    }
};
constexpr V one{0,M^1},zero{0,0};
ostream&operator<<(ostream& o,V x){return o<<x.a<<':'<<x.b;}
V V::inv()const{
    assert(nz());
    V r=one;
    // x^(3^42-2): ternary 222...221
    V t=(*this)*(*this);r=one;
    for(N i=0;i<p-2;i++)r=(r*r)*r*t;
    r=(r*r)*r*(*this);
    assert((*this)*r==one);return r;
}
using Q=vector<V>;
void uniq(Q &a){
    sort(a.begin(),a.end());a.erase(unique(a.begin(),a.end()),a.end());
}
I mix(V a){
    I x=a.a*0xba1839dd295da915ULL+a.b*0x9e3779b97f4a7c15ULL;
    x^=x>>31;x*=0x2127599bf4325c37ULL;return x^(x>>32);
}
struct Table{
    Q d; I mask;
    vector<I>bloom;
    void put(const Q& v,bool full){
        I k=64;while(k<2*v.size()*(full?q:1))k<<=1;
        mask=k-1;d.resize(k);bloom.assign((k+63)/64,0);
        for(V x:v){
            assert(x.nz());
            for(N i=0;i<(full?q:1);i++){
                V y=x.unit(i);
                I t=mix(y)&mask;
                bloom[t>>6]|=I(1)<<(t&63);
                while(d[t].nz()&&!(d[t]==y))t=(t+1)&mask;
                d[t]=y;
            }
        }
    }
    bool has(V x)const{
        I t=mix(x)&mask;
        if(!(bloom[t>>6]>>(t&63)&1))return false;
        while(d[t].nz()){
            if(d[t]==x)return true;
            t=(t+1)&mask;
        }
        return false;
    }
};
Q E,A,B,F;
Table hA,hB,hT;
V T;
V read(){I a,b;cin>>a>>b;assert(cin);return V{a,b};}
Q sums(const Q& S,const Q& U){
    Q R;
    for(V x:S)for(V y:U)for(N i=0;i<q;i++){
        V z=x+y.unit(i);if(z.nz())R.push_back(z.canon());
    }
    uniq(R);return R;
}
void init(){
    int e;cin>>e;
    for(int i=0;i<e;i++)E.push_back(read().canon());
    T=read().canon();
    uniq(E);
    A=sums(E,E);B=sums(E,A);F=sums({one},{one});
    cout<<"EABF "<<E.size()<<" "<<A.size()<<" "<<B.size()<<" "<<F.size()<<" "<<T<<endl;
    hA.put(A,true);hB.put(B,false);
    Q w;
    for(V x:A)w.push_back((x.inv()*T).canon());
    hT.put(w,true);
}
double elapsed(){return double(clock())/CLOCKS_PER_SEC;}
int id;
[[noreturn]]void fail(V a,V b=zero,V c=zero,V d=zero){
    cout<<"MATCH "<<id<<" "<<a<<" "<<b<<" "<<c<<" "<<d<<" at "<<elapsed()<<endl;
    exit(1);
}
void trees(){
    for(V x:B)for(N i=0;i<q;i++){
        V z=T-x.unit(i);
        if(!z.nz()||hB.has(z.canon()))fail(x.unit(i),z);
    }
}

void five(int j){
    // j=0 for a tree with five leaves. Otherwise f occurs j times.
    Q slopes=j?F:Q{one};
    for(V f:slopes){
        V g=f.inv();
        if(j==4){
            for(V e:E)for(N i=0;i<q;i++){
                V t=g*(T-e.unit(i));
                if(!t.nz())fail(f,e.unit(i));
                for(V x:E)for(N k=0;k<q;k++){
                    V z=t-x.unit(k);
                    if(!z.nz()||hB.has(z.canon()))fail(f,e.unit(i),x.unit(k),z);
                }
            }
        }else{
            assert(j==0||j==2||j==3||j==5);
            V t=j==2?T:g*T;
            if(hB.has(t.canon()))fail(f,t);
            for(V x:A){
                V y=(j==2?f:(j==3?g:one))*x;
                for(N i=0;i<q;i++){
                    V z=t-y.unit(i);
                    if(!z.nz()||hB.has(z.canon()))fail(f,x.unit(i),z);
                }
            }
        }
    }
}

string leaves;vector<string> rows;
array<V,5> coef;
I calls=0;
void ports(){
    calls++;
    int s=int(leaves.size());
    V f=coef[int(leaves.back()-'0')];
    assert(leaves.at(s-2)==leaves.back());
    if(s==2){
        if(hT.has(f))fail(f);
        return;
    }
    V g=f.inv(),t=g*T,u=g*coef[leaves[0]-'0'];
    if(s==3){
        for(V x:E){
            V y=u*x;
            for(N i=0;i<q;i++){
                V z=t-y.unit(i);
                if(!z.nz()||hA.has(z))fail(f,u,x.unit(i),z);
            }
        }
        return;
    }
    assert(s==4);
    V v=g*coef[leaves[1]-'0'];
    for(V a:E){
        V aa=u*a;
        for(V b:E){
            if(v==u&&b<a)continue;
            V bb=v*b;
            for(N i=0;i<q;i++){
                V y=aa+bb.unit(i);
                for(N j=0;j<q;j++){
                    V z=t-y.unit(j);
                    if(!z.nz()||hA.has(z))fail(f,aa.unit(j),bb.unit(i).unit(j),z);
                }
            }
        }
    }
}
void expand(N row,N k,V x,N start){
    if(row==rows.size()){
        ports();
        return;
    }
    const string& w=rows[row];
    if(k==w.size()){
        if(!x.nz())return;
        coef[row+1]=x;
        expand(row+1,0,zero,0);
        return;
    }
    V v=coef[w[k]-'0'];
    N last=(k==0)?1:q;
    for(N i=start;i<last;i++){
        if(k==1 && w[0]==w[1] && (w.size()==2||w[2]!=w[1]) && i%p>p/2)continue;
        expand(row,k+1,x+v.unit(i),(k+1<w.size() && w[k+1]==w[k])?i:0);
    }
}
int main(){
    init();
    int count;cin>>count;assert(cin&&(count==15||count==54));
    coef[0]=one;
    for(int j=0;j<count;j++){
        int n;cin>>id>>leaves>>n;assert(cin&&j==id&&n>=0&&n<=4);
        rows.resize(n);for(string& w:rows){cin>>w;assert(cin);}
        calls=0;
        if(leaves.size()==6){assert(leaves=="000000"&&n==0);trees();}
        else if(leaves.size()==5){
            assert((n==0&&leaves=="00000")||(n==1&&rows[0]=="00"));
            five(std::count(leaves.begin(),leaves.end(),'1'));
        }
        else expand(0,0,zero,0);
        cout<<"ok "<<id<<" "<<leaves<<" "<<calls<<" "<<elapsed()<<endl;
    }
    cout<<"passed "<<count<<endl;
}
