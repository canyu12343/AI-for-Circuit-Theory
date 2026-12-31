// Second degree enumeration for three.md.
// Integral kernels, exact parity by column span, vertex tests for the
// product cone, and partitions as injective keys for generated spaces.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <numeric>
#include <set>
#include <unordered_set>
#include <vector>
#ifdef NDEBUG
#error Assertions must remain enabled
#endif

namespace proof {
constexpr int n=7,N=40;
using Masks=std::vector<int>;
struct Family{
 int type,diagram,par;
 Masks A,B,E,O,terms;
 Family(int t,int f):type(t),diagram(f){
    par=(t==0?10:t==1?7:15)+64;
    const Masks unit{0},H{0,16},J{0,32},S{0,16,32},P{0,16,32,48};
    A=std::array<Masks,7>{unit,S,unit,P,H,H,S}[f];
    B=std::array<Masks,7>{S,unit,P,unit,J,S,H}[f];
    for(auto&x:B)x+=64;
    auto include=[&](int m){
      (__builtin_parity(m&par)?O:E).push_back(m);
    };
    if(t==0){
      for(int i:{0,1,2})for(int j:{0,4,8})if(i+j!=5)include(i+j);
    }else{
      for(int i=0;i<(t==1?9:16);i++)include(i);
    }
    for(int i:A)for(int j:O)terms.push_back(i+j);
    for(int i:B)for(int j:E)terms.push_back(i+j);
    assert(terms.size()<=N&&std::set<int>(terms.begin(),terms.end()).size()==terms.size());
 }
};
struct Fiber{int mask[N]{},len=0;};
struct Part{Fiber g[N]{};int count=0;};

#include "height_cross.inc"

using alternate::State;
using alternate::Vec;
using alternate::Int;
using alternate::Large;
using alternate::narrow;

bool integral_parity(const State&S,int y){
  // All integral solutions are integer combinations of the columns.
  int piv[n]{};
  for(int j=1;j<=S.k;j++){
    int v=0;
    for(int i=0;i<n;i++)if(S.V[i][j]%2)v|=1<<i;
    while(v){
      int b=__builtin_ctz(v);
      if(!piv[b]){piv[b]=v;break;}
      v^=piv[b];
    }
  }
  while(y){
    int b=__builtin_ctz(y);
    if(!piv[b])return false;
    y^=piv[b];
  }
  return true;
}

struct Polyhedron{
 int k,m=0;
 Vec rows[8];
 Polyhedron(const State&S,int diagram):k(S.k){
    auto at_least=[&](int pos,int neg,int strict){
       Vec a=alternate::linear_form(S.V,pos);
       Vec b=alternate::linear_form(S.V,neg);
       a[0]=strict;
       for(int i=1;i<=k;i++)a[i]-=b[i];
       rows[m++]=a;
    };
    at_least(1,0,1);
    for(int a=1;a<8;a*=2)at_least(2*a,a,0);
    at_least(64,0,1);
    if(diagram==1||diagram==3){
       at_least(16,0,0);at_least(32,16,0);
       at_least(diagram==1?32:48,64,1);
    }else if(diagram==4){
       at_least(32,0,0);at_least(16,96,1);
    }else{
       assert(diagram==6);at_least(16,0,0);at_least(32,80,1);
    }
    assert(m<=8);
 }
 bool feasible()const{
   // After scaling strict inequalities have RHS one. The rows span,
   // so if feasible there is a point with k independent tight rows.
   for(int mask=1;mask<(1<<m);mask++){
     if(__builtin_popcount(mask)!=k)continue;
     Vec A[n+1];
     int p=0;
     for(int a=mask;a;a&=a-1)A[++p]=rows[__builtin_ctz(a)];
     Int det=1;
     for(int j=1;j<=k;j++){
        int i=j;
        while(i<=k&&!A[i][j])i++;
        if(i>k){det=0;break;}
        if(i!=j)std::swap(A[i],A[j]);
        Int d=A[j][j];
        for(i=1;i<=k;i++)if(i!=j){
          Int b=A[i][j];
          for(int c=0;c<=k;c++)if(c!=j){
             Large z=Large(d)*A[i][c]-Large(b)*A[j][c];
             assert(z%det==0);
             A[i][c]=narrow(z/det);
          }
          A[i][j]=0;
        }
        det=d;
     }
     if(!det)continue;
     bool ok=true;
     for(int i=1;i<=k;i++)assert(A[i][i]==det);
     for(int i=0;i<m;i++){
        Large z=-Large(rows[i][0])*det;
        for(int j=1;j<=k;j++)z+=Large(rows[i][j])*A[j][0];
        if(((mask>>i)&1))assert(!z);
        if(det>0?z<0:z>0){ok=false;break;}
     }
     if(ok)return true;
   }
   return false;
 }
};

using Code=std::array<unsigned char,N>;
struct Hash{
 std::size_t operator()(const Code&c)const{
   std::uint64_t h=0;
   for(unsigned x:c)h=h*1000003+x;
   return h^(h>>31);
 }
};
struct Driver{
 Family F;
 std::unordered_set<Code,Hash> visited;
 long long valid=0,signed_count=0;
 explicit Driver(Family f):F(f){}
 bool ternary(const Part&Q,int tau){
    for(int j=0;j<Q.count;j++){
       auto &g=Q.g[j];int sum=g.len;
       for(int i=0;i<g.len;i++)sum-=2*__builtin_parity(g.mask[i]&tau);
       if(sum%3)return false;
    }
    return true;
 }
 void visit(const State&S){
    // Use the partition on the raw masks as a canonical key. Every
    // equation used to build the kernel is recoverable from that partition.
    Vec labels[N];
    int size[N]{},first[N]{},count=0,pos=0;
    Code code{};
    for(int i:F.terms){
       auto a=alternate::linear_form(S.V,i);
       int j=0;
       while(j<count&&!std::equal(a.begin()+1,a.begin()+1+S.k,labels[j].begin()+1))j++;
       if(j==count){first[j]=i;labels[j]=a;count++;}
       code[pos++]=j;size[j]++;
    }
    if(!visited.insert(code).second)return;
    if(visited.size()>2200000){
      std::fprintf(stderr,"degree cache limit\n");std::exit(3);
    }
    if(!integral_parity(S,F.par))return;
    if(F.type==2&&!Polyhedron(S,F.diagram).feasible())return;
    int single=-1;
    for(int i=0;i<count;i++)if(size[i]==1&&(single==-1||first[i]>first[single]))single=i;
    if(single==-1){
       valid++;
       Part Q;Q.count=count;pos=0;
       for(int i:F.terms){
         auto&g=Q.g[code[pos++]];g.mask[g.len++]=i;
       }
       std::sort(Q.g,Q.g+count,[](auto&a,auto&b){
         return a.len!=b.len?a.len<b.len:a.mask[0]<b.mask[0];
       });
       for(int tau=0;tau<128;tau++)if(ternary(Q,tau)){
         signed_count++;
         alternate::verify(F,Q,tau,n-S.k);
       }
    }
    if(S.k==1)return;
    auto join=[&](int i,int j){
       State v=S;
       assert(v.intersect(first[i],first[j],0));
       visit(v);
    };
    if(single!=-1){
       for(int i=0;i<count;i++)if(i!=single)join(i,single);
    }else{
       for(int i=0;i<count;i++)for(int j=0;j<i;j++)join(i,j);
    }
 }
 void run(){
   visit(State{});
   std::printf("%d.%d spaces %llu exact-parity partitions %lld signs %lld\n",
               F.type,F.diagram,(unsigned long long)visited.size(),valid,signed_count);
   std::fflush(stdout);
 }
};
}

int main(int argc,char**argv){
 using namespace proof;
 if(argc!=4)return 2;
 int t=std::atoi(argv[1]),lo=std::atoi(argv[2]),hi=std::atoi(argv[3]);
 alternate::read_records();
 for(int f=lo;f<=hi;f++)Driver(Family(t,f)).run();
 alternate::final_report();
 return 0;
}
