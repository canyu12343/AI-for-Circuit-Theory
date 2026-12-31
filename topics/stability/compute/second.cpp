// Independent test using characteristic 3 and a 53rd root, not a 43rd root.
// Input graphs are enumerated FORWARDS by the companion script.
// Only positivity of the membership answers would require a witness.
#include <array>
#include <algorithm>
#include <iostream>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <cassert>
#include <vector>
#include <string>
#include <map>
#include <tuple>
#ifdef NDEBUG
#error build with assertions
#endif
using namespace std;
using U=uint64_t;
constexpr int P=53;
constexpr U full=(U(1)<<P)-1;
inline U rotateP(U a,int n){return ((a<<n)&full) | (a>>(P-n));}
int wt(U x){return __builtin_popcountll(x);}
int low(U x){return __builtin_ctzll(x);}
int high(U x){return 63-__builtin_clzll(x);}
// x is support, y marks the coefficients -1 on that support.
struct F {
    U x,y;
    bool operator<(F o)const{return x==o.x?y<o.y:x<o.x;}
    bool operator==(F o)const{return x==o.x && y==o.y;}
    bool empty()const{return x==0;}
    F shift(int n)const{return {rotateP(x,n),rotateP(y,n)};}
    F phase(int n)const{
        F v=shift(n>>1);
        return n%2?-v:v;
    }
    F operator-()const{return {x,y^x};}
    F operator+(F v)const{
        U repeat=x&v.x&~(y^v.y);    // equal nonzero coefficients change sign
        return {(x^v.x)|repeat, (repeat&~y)|((x^v.x)&(y|v.y))};
    }
    F operator-(F v)const{return *this+(-v);}
    F operator*(F v)const{
        F r{0,0};
        for(U bits=x;bits;bits&=bits-1){
            int j=low(bits);
            if((y>>j)&1)r=r-v.shift(j);else r=r+v.shift(j);
        }
        return r;
    }
    F inverse()const;
    F normal()const{
        if(!x)return *this;
        // put a zero first, then greedily enforce as many zero bits as possible
        if(x!=full){
            U a=x^full, cand=a;
            int i=P;
            while(cand&(cand-1)){
                --i;
                assert(i>0);
                U t=cand&rotateP(a,i);
                cand=t?t:cand;
            }
            F t=shift(P-low(cand));
            return t.y<(t.y^t.x)?t:-t;
        }
        F b=*this;for(int i=0;i<2*P;i++)b=min(b,phase(i));return b;
    }
};
// P=2 mod 3. The zero-sum lift of 1 is 2+z+...+z^52.
constexpr F I{full,1}, O{0,0}, PHI{full,0};
F F::inverse()const{
    assert(!empty());
    F a=*this,b=PHI,r=I,s=O;
    // subtract leading terms modulo the ordinary cyclotomic polynomial
    while(!b.empty()){
        if(high(a.x)<high(b.x)){swap(a,b);swap(r,s);}
        int i=high(a.x),j=high(b.x);
        if(((a.y>>i)^(b.y>>j))&1){a=a+b.shift(i-j);r=r+s.shift(i-j);}
        else {a=a-b.shift(i-j);r=r-s.shift(i-j);}
        if(a.empty()){a=b;r=s;break;}
    }
    assert(a.x==1);
    if(a.y)r=-r;
    assert((r*(*this))==I);
    return r;
}
using V=vector<F>;
void distinct(V& a){
    sort(a.begin(),a.end());a.erase(unique(a.begin(),a.end()),a.end());
}
// This is an exact membership dictionary with a small negative filter.
struct Set{
    vector<F>w;
    vector<U>f;
    U h;
    static U mix(F t){
        U m=(t.x+0x1ca5371fd11360b3ULL)*(t.y+0x74864d7a893a103dULL);
        m^=t.x*0xe927ed04e1af6e93ULL;
        return m^(m>>27);
    }
    void insert(const V& a,int times){
        U n=1;
        while(n<2*a.size()*times)n*=2;
        h=n-1;w.resize(n,O);f.resize(1+n/16,0);
        for(F x:a){
            assert(!x.empty());
            for(int i=0;i<times;i++){
                F y=x.phase(i);U t=mix(y);U k=t&h;
                f[k>>4]|=U(1)<<(t>>58);
                while(!w[k].empty() && !(w[k]==y)) k=(k+1)&h;
                w[k]=y;
            }
        }
    }
    bool contains(F v)const{
        U t=mix(v);U k=t&h;
        if(!(f[k>>4]>>(t>>58)&1))return false;
        while(!w[k].empty()){
            if(w[k]==v)return true;
            k=(k+1)&h;
        }
        return false;
    }
};
V atoms,pairs_,triples,terms;
Set h2,h3,scalar;
F target;
int mode;
V extend(const V& v){
    V a;
    for(F x:v)for(F y:terms){
        F z=x+y;
        if(!z.empty())a.push_back(z.normal());
    }
    distinct(a);return a;
}
F term(int e){
    return mode && e%2 ? -I.shift(e%P) : I.shift(e%P);
}
void start(){
    F c1=I+term(15),c2=I+c1*term(14),c=c2+term(2);
    F d1=I+term(4),d2=d1+term(2),d=d2+term(12);
    target=c*c-term(27)*(d*d);
    atoms={I,c1,c2,c,d1,d2,d};
    for(F a:atoms){
        assert(!a.empty());assert((wt(a.x)-2*wt(a.y))%3==0);
        assert(a*I==a);
        for(int i=0;i<2*P;i++){
            assert(a.normal()==a.phase(i).normal());
            terms.push_back(a.phase(i));
        }
    }
    distinct(terms);
    assert(terms.size()==2*P*7);
    assert(!target.empty());assert(target*I==target);
    pairs_=extend(atoms);triples=extend(pairs_);
    h2.insert(pairs_,2*P);h3.insert(triples,1);
    V v;for(F a:pairs_)v.push_back(target*a.inverse());
    scalar.insert(v,2*P);
    cout<<"sets "<<mode<<" "<<atoms.size()<<" "<<pairs_.size()<<" "<<triples.size()<<" "<<target.x<<" "<<target.y<<endl;
}

// The field factors are coefficients of named linear forms in reverse order.
string slots;
vector<string> blocks;
array<F,6> factor;
U answers;
[[noreturn]]void collision(int k){
    cerr<<"unexpected representation "<<slots<<" "<<k<<endl;exit(31);
}
void finish(){
    ++answers;
    int d=int(slots.size());
    if(d==2){
        assert(slots[0]==slots[1]);
        if(scalar.contains(factor[slots[0]-'0']))collision(2);
        return;
    }
    if(d==6){
        assert(slots=="000000");
        for(F x:triples)for(int i=0;i<2*P;i++){
            F v=target+x.phase(i);
            if(v.empty()||h3.contains(v.normal()))collision(6);
        }
        return;
    }
    // Pick 3 copies of one coefficient for five ports; 2 copies for 3 or 4.
    int take=d==5?3:2;
    int i=0;
    while(slots.at(i)!=slots.at(i+take-1))i++;
    string r=slots.substr(0,i)+slots.substr(i+take);
    F f=factor[slots[i]-'0'], inv=f.inverse(),t=target*inv;
    assert(r.size()==1||r.size()==2);
    F a=factor[r[0]-'0']*inv;
    if(r.size()==1){
        for(F x:atoms){
            F u=a*x;
            for(int j=0;j<2*P;j++){
                F v=t+u.phase(j);
                if(v.empty()||h2.contains(v))collision(3);
            }
        }
        return;
    }
    F b=factor[r[1]-'0']*inv;
    // All phased choices are generated, not just a list of orbits.
    vector<F> last;
    for(F x:atoms){
        F bx=b*x;
        for(int j=0;j<2*P;j++)last.push_back(bx.phase(j));
    }
    int m=0;
    for(F y:atoms){
        F ay=a*y;
        for(int j=0;j<2*P;j++){
            F v=t+ay.phase(j);
            if(take==3){
                for(F z:last)if((v+z).empty()||h3.contains((v+z).normal()))collision(5);
            }else{
                int stop=(a==b)?m+1:int(last.size());
                for(int k=0;k<stop;k++){
                    F x=v+last[k];
                    if(x.empty()||h2.contains(x))collision(4);
                }
            }
            ++m;
        }
    }
}
// All summands other than the first get a phase. Even equal coefficients
// may have arbitrary phase quotients. Only permutations among entries
// OTHER THAN the fixed first one are removed.
void enumerate(int layer,int pos,int lo,F acc){
    if(layer==int(blocks.size())){finish();return;}
    const string &b=blocks[layer];
    if(pos==int(b.size())){
        if(!acc.empty()){
            factor[layer+1]=acc;
            enumerate(layer+1,0,0,O);
        }
        return;
    }
    F h=factor[b[pos]-'0'];
    for(int k=lo;k<(pos?2*P:1);k++){
        int m=(pos>0 && pos+1<int(b.size()) && b[pos]==b[pos+1])?k:0;
        enumerate(layer,pos+1,m,acc+h.phase(k));
    }
}
int main(){
    int n;
    cin>>mode>>n;
    assert(cin && (mode==0||mode==1));
    start();factor[0]=I;
    for(int i=0;i<n;i++){
        int m;
        cin>>slots>>m;blocks.resize(m);
        for(auto &w:blocks)cin>>w;
        assert(cin);
        answers=0;
        enumerate(0,0,0,O);
        cout<<"ok "<<i<<" "<<slots<<" "<<answers<<" "<<(double(clock())/CLOCKS_PER_SEC)<<endl;
    }
    cout<<"passed "<<n<<endl;
}
