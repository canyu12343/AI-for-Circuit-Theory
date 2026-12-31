// Necessary tests over F_3[x]/(1+x+...+x^52).
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <vector>
#include <string>

using U=uint64_t;
constexpr int p=53;
constexpr U all=(U(1)<<p)-1, pivot=U(1)<<(p-1);
inline int mod(int x){ return ((x%p)+p)%p; }
inline U rotate(U x,int n){return ((x<<n)&all)|(x>>(p-n));}

struct F {
    U a,b; // disjoint bit masks of coefficients +1 and -1
    friend bool operator==(F u,F v){return u.a==v.a&&u.b==v.b;}
    friend bool operator!=(F u,F v){return !(u==v);}
    friend bool operator<(F u,F v){return u.a!=v.a?u.a<v.a:u.b<v.b;}
    F operator-()const{return {b,a};}
    bool empty()const{return !(a|b);}
    F canonical()const{
        if(a&pivot)return {b,all^(a|b)};
        if(b&pivot)return {all^(a|b),a};
        return *this;
    }
    F rot(int n)const{return {rotate(a,n),rotate(b,n)};}
    F shift(int n)const{return rot(mod(n)).canonical();}
    friend F operator+(F x,F y){
        U s=x.a^y.a, t=x.b^y.b;
        return {(s&~t)|(x.b&y.b),(t&~s)|(x.a&y.a)};
    }
    friend F operator-(F x,F y){return x+(-y);}
    friend F operator*(F x,F y){
        F r{0,0};
        U a=x.a,b=x.b;
        while(a){
            r=r+y.rot(__builtin_ctzll(a));
            a&=a-1;
        }
        while(b){
            r=r-y.rot(__builtin_ctzll(b));
            b&=b-1;
        }
        return r.canonical();
    }
};
constexpr F zero{0,0},one{1,0};
F mono(int n){return one.shift(n);}
void show(F f){
    for(int i=0;i<p;i++)if(((f.a|f.b)>>i)&1)std::printf("%c%d",((f.a>>i)&1)?'+':'-',i);
    if(f.empty())std::printf("0");
}
F inverse(F x){
    // Polynomial extended Euclid, normalizing only the Bezout coefficient mod Phi_p.
    assert(!x.empty());
    F a=x,b{all,0},u=one,v=zero;
    while((a.a|a.b)!=1){
        assert(!a.empty());
        int i=63-__builtin_clzll(a.a|a.b);
        int j=63-__builtin_clzll(b.a|b.b);
        if(i<j){std::swap(a,b);std::swap(u,v);std::swap(i,j);}
        bool same=(((a.a>>i)^(b.a>>j))&1)==0;
        int t=i-j;
        F c=b.rot(t), w=v.rot(t);
        if(same){a=a-c;u=u-w;}else{a=a+c;u=u+w;}
    }
    F result=(a.a?u:-u).canonical();
    assert(x*result==one);
    return result;
}

// A negative set-membership filter. A positive hit is checked against
// the complete sorted list of 135045 pair sums.  Initialization also
// checks that the filter accepts every element of that list.
constexpr int BITS=24;
U bloom[U(1)<<(BITS-6)];
std::vector<F> G,R,P;
std::array<F,5> labels;
F target;
U hash1(F f){
    U x=f.a*0x9e3779b97f4a7c15ULL+f.b*0xd6e8feb86659fd93ULL;
    x^=x>>31;
    x*=0x94d049bb133111ebULL;
    return x^(x>>32);
}
inline bool bit(U x){return bloom[x>>6]&(U(1)<<(x&63));}
void mark(U x){bloom[x>>6]|=U(1)<<(x&63);}
constexpr U mask=(U(1)<<BITS)-1;
inline bool pair_sum(F f){
    U h=hash1(f);
    if(!bit(h&mask)||!bit((h>>32)&mask))return false;
    return std::binary_search(P.begin(),P.end(),f);
}
void uniq(std::vector<F>& V){
    std::sort(V.begin(),V.end());
    V.erase(std::unique(V.begin(),V.end()),V.end());
}
void print_pair(F x){
    for(F y:R)if(std::binary_search(R.begin(),R.end(),x-y)){
        show(y);std::printf(" | ");show(x-y);return;
    }
    std::abort();
}

void init(int k){
    assert(mod(k));
    for(int i=0;i<p;i++){G.push_back(mono(i));G.push_back(-mono(i));}
    F u=mono(1),v=mono(k),r2=one+u,r4=r2+mono(2)+mono(3);
    F a=one-v*r4,b=one-mono(4)-mono(5);
    labels={one,r2,r4,a,b};
    target=(one-u)*(a*a+mono(k-6)*b*b);
    R.push_back(zero); // a relaxation, harmless in a necessary test
    for(F x:labels)for(F y:G)R.push_back(x*y);
    uniq(R);
    for(F x:R)for(F y:R)P.push_back(x+y);
    uniq(P);
    for(F x:P){
        U h=hash1(x);
        mark(h&mask);mark((h>>32)&mask);
    }
    for(F x:P){
        assert(pair_sum(x));
        if(!x.empty())assert(x*inverse(x)==one);
    }
    std::printf("projection %d letters %zu pairs %zu target ",k,R.size(),P.size());
    show(target);std::puts("");
    std::fflush(stdout);
}
// C(X+Y)+DZ+EW.  The fourth input is zero in three-port rows.
struct Config{ F c,d,e; int n; };
Config coefficients(int type,F a,F b,F c){
    F A=one+a, B=one+b;
    switch(type){
      case 1:return {one+a+b+c,one,zero,3};
      case 2:return {A+b+c,A,zero,3};
      case 3:return {A*B+c,one,zero,3};
      case 4:return {A+b+c,A+b,zero,3};
      case 5:return {A*B+c,A,zero,3};
      case 6:return {A*B+c,A+c*inverse(b),zero,3};
      case 7:return {A*(B+c),B,zero,3};
      case 8:return {A*B+c,A*B,zero,3};
      case 9:return {A+b,A,one,4};
      case 10:return {A*B,one,one,4};
      case 11:return {A+b,A+b,one,4};
      case 12:return {A+b,A,A,4};
      case 13:return {A+b,A+b,A,4};
      default: std::abort();
    }
}
bool possible(Config cfg){
    F c=cfg.c,d=cfg.d,e=cfg.e;
    // R and P contain zero, so unused ports are allowed in this test.
    if(c.empty()){
        if(d.empty()&&e.empty())return false;
        if(d.empty())return std::binary_search(R.begin(),R.end(),target*inverse(e));
        F id=inverse(d),t=target*id,k=e*id;
        for(F r:R)if(std::binary_search(R.begin(),R.end(),t-k*r))return true;
        return false;
    }
    F h=inverse(c), t=target*h, a=d*h,b=e*h;
    if(b.empty()){
        if(a.empty())return pair_sum(t);
        for(F x:labels){
            F q=a*x;
            for(int j=0;j<p;j++){
                F z=q.rot(j).canonical();
                if(pair_sum(t-z)||pair_sum(t+z))return true;
            }
        }
        return pair_sum(t);
    }
    std::array<F,531> tmp;
    int n=0;tmp[n++]=t;
    for(F x:labels){
        F q=a*x;
        for(int j=0;j<p;j++){
            F z=q.rot(j).canonical();
            tmp[n++]=t-z;tmp[n++]=t+z;
        }
    }
    for(int i=0;i<n;i++)if(pair_sum(tmp[i]))return true;
    for(F x:labels){
        F q=b*x;
        for(int j=0;j<p;j++){
            F z=q.rot(j).canonical();
            for(int i=0;i<n;i++)if(pair_sum(tmp[i]-z)||pair_sum(tmp[i]+z))return true;
        }
    }
    return false;
}
int main(int argc,char**argv){
 int k=argc>1?std::atoi(argv[1]):17;
 init(k);
 int lo=argc>2?std::atoi(argv[2]):1,hi=argc>3?std::atoi(argv[3]):13;
 for(int type=lo;type<=hi;type++){
    clock_t start=clock();
    int seen=0,ok=0;
    // Only divide out visibly symmetric permutations of the coefficient
    // formulas. In rows 9-13 the third monomial is absent.
    for(F a:G){
        for(F b:G){
            if((type==1||type==3||type==4||type==8||type==10||type==11)&&b<a)continue;
            for(F c:G){
                if((type==1||type==2)&&c<b)continue;
                if(type>=9&&c!=one)continue;
                auto cfg=coefficients(type,a,b,c);
                ++seen;
                if(possible(cfg)){
                    ok++;
                    if(ok<4){
                        std::printf("pass %d: ",type);show(a);std::printf(" ");show(b);std::printf(" ");show(c);
                        std::printf("  coeff ");show(cfg.c);std::printf(",");show(cfg.d);std::printf(",");show(cfg.e);
                        std::puts("");std::fflush(stdout);
                    }
                }
            }
        }
    }
    std::printf("type %d: %d of %d feasible, %.2f cpu s\n",type,ok,seen,double(clock()-start)/CLOCKS_PER_SEC);
    std::fflush(stdout);
    if(k==17 && ok) return 1;
 }
 if(k==17&&lo==1&&hi==13)std::puts("All field assertions passed.");
}
