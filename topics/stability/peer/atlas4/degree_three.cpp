// Companion to three.md. Enumerate the two exponent coordinates of signed
// Laurent monomials, with no bound on the exponents. Build with assertions.
// Arguments: multiplier type, first diagram, last diagram, optional "emit".
#ifdef NDEBUG
#error "Assertions must be enabled"
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <set>
#include <unordered_set>
#include <vector>

namespace study{
constexpr int n=7,N=40;
using I=std::int64_t;
using U=std::uint64_t;
using Wide=__uint128_t;
using Row=std::array<int,n+1>;
using Dim=std::array<int,n>;
struct KeyHash {
 std::size_t operator()(Wide x)const{
   U w=U(x)*0xe65bd15d4e5e470dULL+U(x>>64)*0xf31c9e14c43f4fdfULL;
   w^=w>>31;w*=0xace15966fe814515ULL;return w^(w>>29);
 }
};
// A primitive reduced echelon system p[j].x = p[j][7], indexed by pivot.
// In extend(a,b,v) the new homogeneous row is the difference of two masks.
// A failed exact division of the constant precludes integral solutions.
struct Rows{
 std::array<Row,n> p{};
 int rank=0,delta=1;
 static void reduce(Row&r){
   int g=0,s=0;
   for(int i=0;i<n;i++)if(r[i]){
     if(!s)s=r[i]<0?-1:1;
     g=std::gcd(g,r[i]);if(g==1)break;
   }
   assert(g&&s);
   if(r[n]%g){r[n]=0;r[0]=1<<30;return;}
   int f=g*s;
   if(f!=1)for(int&i:r)i/=f;
 }
 static void kill(Row &x,const Row &y,int j){
   if(!x[j])return;
   int a=x[j],b=y[j];assert(b);
   for(int k=0;k<=n;k++){
    I v=I(x[k])*b-I(a)*y[k];assert(std::abs(v)<(I(1)<<29));
    x[k]=int(v);
   }
 }
 bool extend(int a,int b,int val=0,int par=-1){
  Row x{};
  for(int j=0;j<n;j++)x[j]=((a>>j)&1)-((b>>j)&1);
  x[n]=val;
  for(int j=0;j<n;j++)if(p[j][j]&&x[j]){
   kill(x,p[j],j); // normalize if extending large rank
   reduce(x);if(x[0]==1<<30)return false;
  }
  int c=0;while(c<n&&!x[c])c++;assert(c<n);
  reduce(x);if(x[0]==1<<30)return false;
  p[c]=x;
  ++rank;
  delta=1;
  for(int j=0;j<n;j++)if(p[j][j]){
    if(j!=c&&p[j][c]){
      kill(p[j],x,c);reduce(p[j]);if(p[j][0]==1<<30)return false;
    }
    assert(p[j][j]>0&&p[j][j]<=216&&delta<=216);
    for(int k=0;k<n;k++)assert(std::abs(p[j][k])<=216);
    delta=std::lcm(delta,p[j][j]);
    if(par>=0){
     int d=0;for(int k=0;k<n;k++)if(par>>k&1)d+=p[j][k];
     if(d&1)return false;
    }
  }
  assert(delta<=216);return true;
 }
 Wide key()const{
   int piv=0;for(int j=0;j<n;j++)if(p[j][j])piv|=1<<j;
   Wide x=(delta<<n)+piv;
   for(int j=0;j<n;j++)if(p[j][j])for(int k=0;k<n;k++)if(!p[k][k]){
    int v=p[j][k]*(delta/p[j][j]);assert(std::abs(v)<=216);
    x=(x<<9)+v+216;
   }
   return x;
 }
};
// Rows of the rational solution parametrization multiplied by delta.
// The same formulas are used on raw terms (binary masks).
struct Project{
 std::array<Dim,n> dir{};
 std::array<int,n> bias{};
 int delta;
 explicit Project(const Rows&rows):delta(rows.delta){
   for(int j=0;j<n;j++){
     auto &p=rows.p[j];
     if(!p[j])dir[j][j]=delta;
     else{
       assert(std::abs(p[n])<=100000);
       int f=delta/p[j];bias[j]=p[n]*f;
       for(int k=0;k<n;k++)if(k!=j)dir[j][k]=-f*p[k];
     }
   }
 }
 Dim operator()(int mask)const{
  Dim v{};
  while(mask){
   auto &a=dir[__builtin_ctz(mask)];
   for(int j=0;j<n;j++)v[j]+=a[j];
   mask&=mask-1;
  }
  return v;
 }
 int height(int mask)const{
   int v=0;
   while(mask){v+=bias[__builtin_ctz(mask)];mask&=mask-1;}
   return v;
 }
};
// Bit order a,b,c,d,u,v,x. t is the complete list of terms of AO+BE.
struct Family{
 int type,diagram,par;
 std::vector<int> E,O,A,B,t;
 explicit Family(int f,int d):type(f),diagram(d){
  if(type==0){
   E={0,1,4,10};O={2,8,6,9};par=2+8+64;
  }else if(type==1){
   E={0,3,5,6,8};O={1,2,4,7};par=7+64;
  }else{
   assert(type==2);
   for(int i=0;i<16;i++)(__builtin_parity(i)?O:E).push_back(i);
   par=15+64;
  }
  switch(diagram){
   case 0:A={0};B={0,16,32};break; //1T
   case 1:A={0,16,32};B={0};break; //T1
   case 2:A={0};B={0,16,32,48};break;
   case 3:A={0,16,32,48};B={0};break;
   case 4:A={0,16};B={0,32};break;
   case 5:A={0,16};B={0,16,32};break;
   case 6:A={0,16,32};B={0,16};break;
   default:std::abort();
  }
  for(int&i:B)i+=64;
  for(int a:A)for(int o:O)t.push_back(a|o);
  for(int b:B)for(int e:E)t.push_back(b|e);
  assert(t.size()<=N);
  assert(std::set<int>(t.begin(),t.end()).size()==t.size());
  for(int i:t)assert(__builtin_parity(i&par));
 }
};
struct Fiber{
 int mask[N]{},len=0;
 Dim dir;
};
struct Part{
 Fiber g[N]{};int count=0;
 explicit Part(const Family&F,const Project&P){
   for(int i:F.t){
     auto v=P(i);
     int j=0;while(j<count&&g[j].dir!=v)++j;
     if(j==count){g[j].dir=v;++count;}
     g[j].mask[g[j].len++]=i;
   }
   std::sort(g,g+count,[](const Fiber&a,const Fiber&b){return a.len!=b.len ? a.len<b.len : a.mask[0]<b.mask[0];});
 }
};
struct Counts{
 long long states=0,all=0,f3=0,signs=0,sub=0,sol=0,actual=0,hard=0;
};
bool emit=false;
struct Run{
 Family F;
 std::unordered_set<Wide,KeyHash> seen;
 std::array<Counts,n> stats{};
 explicit Run(Family f):F(f){}
 static bool ternary(const Part&Q,int tau){
  for(int j=0;j<Q.count;j++){
    auto&g=Q.g[j];int d=0;
    for(int i=0;i<g.len;i++)d+=__builtin_parity(tau&g.mask[i])?-1:1;
    if(d%3)return false;
  }
  return true;
 }

 struct Valuation{
  int rep=0,shift=0;
 };
 struct Sub{
  Dim dir;
  int mask[N],length=0;
 };
 std::set<std::array<Row,n>> local;
 int tau=0;
 const Part *Q=nullptr;
 Counts *counts=nullptr;
 // Sign of a mask m is (-1)^(tau.m) times the sign of (-2)^(h.m).
 // Compute v2 of the signed sum relative to its first term, or signal zero.
 int valuation(const Project&H,Sub&q,Valuation&v)const{
  int first=q.mask[0];
  std::pair<int,int> A[N];
  for(int j=0;j<q.length;j++){
    int c=q.mask[j],d=H.height(c)-H.height(first);
    if(d%H.delta)return -1; // necessary integer valuation
    int e=d/H.delta;
    int sign=__builtin_parity(c&tau)^(e&1);
    A[j]={e,sign?-1:1};
  }
  std::sort(A,A+q.length);
  int carry=0,h=0;
  for(int j=0;j<q.length;){
    auto [e,z]=A[j];
    if(!carry)h=e;
    while(carry&&h<e){
     if(carry%2)break;
     carry/=2;h++;
    }
    if(h<e)break;
    while(j<q.length&&A[j].first==h)carry+=A[j++].second;
  }
  if(!carry)return 0;
  while(carry%2==0){carry/=2;h++;}
  v.rep=first;v.shift=h;return 1;
 }
 int compact(const Project&H,const int* row,int len,Valuation*out)const{
   Sub groups[N];int m=0;
   for(int i=0;i<len;i++){
     int mask=row[i];auto v=H(mask);
     int z=0;while(z<m&&groups[z].dir!=v)z++;
     if(z==m){groups[z].dir=v;++m;}
     auto &s=groups[z];s.mask[s.length++]=mask;
   }
   int w=0;
   for(int i=0;i<m;i++){
    int t=valuation(H,groups[i],out[w]);
    if(t<0)return -1;
    w+=t;
   }
   return w;
 }
 bool possible(const Project&H)const{
  Valuation v[N];
  for(auto p:{&F.A,&F.B,&F.E,&F.O}){
   if(compact(H,p->data(),int(p->size()),v)<=0)return false;
  }
  return true;
 }

 // For pivot integrality only the free residues modulo delta matter.
 // Testing d with a prescribed parity requires residues modulo 2*delta.
 bool integral(const Project&P,Dim&x,bool parity,int i=0)const{
  if(i<n){
   if(!P.dir[i][i])return integral(P,x,parity,i+1);
   if(parity){
    for(int k=0;k<P.delta;k++){
     x[i]=2*k+((F.par>>i)&1);
     if(integral(P,x,parity,i+1))return true;
    }
   }else{
    for(int k=0;k<P.delta;k++){
     x[i]=k%2?(k+1)/2:-(k/2);
     if(integral(P,x,parity,i+1))return true;
    }
   }
   return false;
  }
  for(int j=0;j<n;j++)if(!P.dir[j][j]){
   int b=parity?0:P.bias[j];
   for(int k=0;k<n;k++)b+=x[k]*P.dir[j][k];
   if(b%P.delta)return false;
   x[j]=b/P.delta;
   if(parity&&((x[j]&1)!=((F.par>>j)&1)))return false;
  }
  return true;
 }
 static int wt(I x){
  if(x<0)x=-x;
  int w=0;
  while(x){if(x%2){++w;x+=(x%4==1?-1:1);}x/=2;}
  return w;
 }
 int weight(const Project&P,const std::vector<int>&terms)const{
  int w=0;
  std::set<Dim> done;
  for(int m:terms){
   Dim v=P(m);
   if(!done.insert(v).second)continue;
   int low=P.height(m);
   for(int q:terms)if(P(q)==v)low=std::min(low,P.height(q));
   I c=0;
   for(int q:terms)if(P(q)==v){
    assert((P.height(q)-low)%P.delta==0);
    int h=(P.height(q)-low)/P.delta;
    if(h>56)return 100;
    bool neg=__builtin_parity(q&tau)^(h&1);
    c+=neg?-(I(1)<<h):I(1)<<h;
   }
   w+=wt(c);
  }
  return w;
 }
 void terminal(const Rows& H){
   ++counts->sol;
   Project P(H);
   Dim h{},d{};
   if(!integral(P,h,false)||!integral(P,d,true))return;
   ++counts->actual;
   if(weight(P,F.E)+weight(P,F.O)<=6)return;
   if(weight(P,F.A)+weight(P,F.B)<=3)return;
   ++counts->hard;
   if(emit){
     std::printf("%d %d %d %d",F.type,F.diagram,n-H.rank,tau);
     for(int j=0;j<n;j++){
       std::printf(" %d",h[j]);
       for(int k=0;k<n;k++)if(P.dir[k][k])std::printf(" %d",P.dir[j][k]);
     }
     std::puts("");
   }
 }
 // H contains the affine relations on coefficient heights. Branch on
 // a tied valuation. A terminal with smaller rank is covered by a
 // strictly smaller degree row space (minimality lemma in three.md).
 void explore(const Rows&H,int r){
  if(!local.insert(H.p).second)return;
  ++counts->sub;
  Project h(H);
  Valuation best[N],pending[N];int m=N+1;
  for(int j=0;j<Q->count;j++){
   auto&g=Q->g[j];
   int k=compact(h,g.mask,g.len,pending);
   if(k<0||k==1)return;
   if(!k||k>=m)continue;
   std::copy(pending,pending+k,best);
   m=k;
  }
  if(m==N+1){
   if(H.rank==r&&possible(h))terminal(H);
   return;
  }
  assert(H.rank<r);
  if(m>=3&&!possible(h))return;
  for(int i=0;i<m;i++)for(int j=i+1;j<m;j++){
   Rows h2=H;
   if(h2.extend(best[i].rep,best[j].rep,best[j].shift-best[i].shift))explore(h2,r);
  }
 }
 void full(const Rows&S,const Part&P){
   auto &c=stats[S.rank];++c.all;
   bool ok=false;
   Q=&P;counts=&c;
   for(int j=0;j<128;j++)if(ternary(P,j)){
    ++c.signs;ok=true;tau=j;
    local.clear();explore(Rows{},S.rank);
   }
   if(ok)++c.f3;
 }

 struct Constraint {
  std::array<I,n> v{};
  bool strict=false;
 };
 // Exact homogeneous Fourier-Motzkin elimination in the product case.
 bool cone(const Project&P)const{
  if(F.type!=2)return true;
  std::vector<Constraint> L;
  auto push=[&](int a,int b,bool strict){
    Dim u=P(a),v=P(b);Constraint c;
    for(int j=0;j<n;j++)c.v[j]=u[j]-v[j];
    c.strict=strict;L.push_back(c);
  };
  push(1,0,true);push(2,1,false);push(4,2,false);push(8,4,false);
  push(64,0,true);
  if(F.diagram==4){
   push(32,0,false);push(16,32|64,true);
  }else if(F.diagram==6){
   push(16,0,false);push(32,16|64,true);
  }else{
   assert(F.diagram==1||F.diagram==3);
   push(16,0,false);push(32,16,false);
   push(F.diagram==1?32:48,64,true);
  }
  while(!L.empty()){
   int col=-1,score=1<<20;
   for(int i=0;i<n;i++){
     int a=0,b=0;
     for(auto&c:L){a+=c.v[i]>0;b+=c.v[i]<0;}
     if(a+b&&a*b<score)col=i,score=a*b;
   }
   if(col<0)return std::none_of(L.begin(),L.end(),[](auto&c){return c.strict;});
   std::vector<Constraint> Q;
   for(auto&A:L){
    if(!A.v[col]){Q.push_back(A);continue;}
    if(A.v[col]<0)continue;
    for(auto&B:L)if(B.v[col]<0){
      Constraint c;c.strict=A.strict||B.strict;
      I g=0;
      for(int j=0;j<n;j++){
       __int128_t z=__int128_t(A.v[col])*B.v[j]-__int128_t(B.v[col])*A.v[j];
       assert(z>-(I(1)<<56)&&z<(I(1)<<56));
       c.v[j]=I(z);g=std::gcd(g,c.v[j]);
      }
      if(!g){
       if(c.strict)return false;
      }else{
       for(auto &z:c.v)z/=g;
       Q.push_back(c);
      }
    }
   }
   L.swap(Q);
  }
  return true;
 }
 // Degree row-space closure. If any fiber is a singleton it must
 // merge first. Otherwise record the space and try every further merge.
 void dfs(const Rows&S){
  if(!seen.insert(S.key()).second)return;
  auto&c=stats[S.rank];++c.states;
  if(seen.size()>1500000){std::puts("cap");print();std::exit(2);}
  Project proj(S);if(!cone(proj))return;Part Q(F,proj);
  bool single=Q.g[0].len==1;
  if(!single)full(S,Q);
  if(S.rank>=6)return;
  int top=single?1:Q.count-1;
  for(int i=0;i<top;i++)for(int j=i+1;j<Q.count;j++){
   auto next=S;
   if(next.extend(Q.g[i].mask[0],Q.g[j].mask[0],0,F.par))dfs(next);
  }
 }
 void print()const{
   std::fprintf(stderr,"case %d.%d\nrank   states     all     mod3   signs   explored     solutions    actual     hard\n",F.type,F.diagram);
   for(int i=0;i<n;i++){
    auto&s=stats[i];
    std::fprintf(stderr,"%4d %8lld %8lld %8lld %8lld %10lld %8lld %8lld %8lld\n",i,s.states,s.all,s.f3,s.signs,s.sub,s.sol,s.actual,s.hard);
   }
   if(std::fflush(stdout)||std::ferror(stdout))std::abort();
 }
};
}
int main(int argc,char**argv){
 if(argc<4)return 1;
 int f=std::atoi(argv[1]);study::emit=argc>=5;
 for(int d=std::atoi(argv[2]);d<=std::atoi(argv[3]);d++){
  study::Run a(study::Family(f,d));
  a.dfs(study::Rows{});a.print();
 }
 return 0;
}
