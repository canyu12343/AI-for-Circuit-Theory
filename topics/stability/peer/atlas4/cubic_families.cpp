// Exact width-six enumeration in cubic.md. Signed monomial bits index
// a,b,c,d,u,v,w,x. External argument t=0 or 1 selects the multiplier.

#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <numeric>
#include <set>
#include <vector>
#ifdef NDEBUG
#error Assertions must remain enabled
#endif
namespace study {
constexpr int n=8,N=60;
using I=std::int64_t;
using U=std::uint64_t;
using Row=std::array<int,n+1>;
using Dim=std::array<int,n>;
using Masks=std::vector<int>;

int deg(const Dim&z,int mask){
 int j=0;
 while(mask){j+=z[__builtin_ctz(mask)];mask&=mask-1;}
 return j;
}
struct Span{
 int lo,hi;
 int width()const{return hi-lo;}
};
Span hull(const Dim&z,const Masks&P){
 Span s{500,-500};
 for(int m:P){int d=deg(z,m);s.lo=std::min(s.lo,d);s.hi=std::max(s.hi,d);}
 assert(s.width()>=0);
 return s;
}
// Only entire repeated levels can disappear. Include every possible
// pair of outside endpoints left after at most maxloss raw terms vanish.
std::vector<Span> options(const Dim&z,const Masks&P,int maxloss){
 std::map<int,int> M;
 for(int m:P)M[deg(z,m)]++;
 std::vector<std::pair<int,int>>low,high;
 int k=0;
 for(auto [d,c]:M){
   low.emplace_back(d,k);
   if(c==1||(k+=c)>maxloss)break;
 }
 k=0;
 for(auto it=M.rbegin();it!=M.rend();++it){
   auto [d,c]=*it;
   high.emplace_back(d,k);
   if(c==1||(k+=c)>maxloss)break;
 }
 std::vector<Span> S;
 for(auto [a,ka]:low)for(auto [b,kb]:high)if(a<=b&&ka+kb<=maxloss)S.push_back({a,b});
 return S;
}
// Earlier labels are prev[0]=one, prev[1]=H, prev[2]=J, prev[3]=K.
// K=prev[u]+w*prev[v]. The other label is prev[y]. Bit swap records
// which of these is the odd component, after multiplication by x.
struct Family{
 int type,f,u,v,y,swap,id;
 Masks E,O,A,B,t;
 std::array<Masks,4>prev;
 Family(int typ,int second,int l,int r,int other,int flip):type(typ),f(second),u(l),v(r),y(other),swap(flip){
  if(type==0){E={0,1,4,10};O={2,8,6,9};}
  else {assert(type==1);E={0,3,5,6,8};O={1,2,4,7};}
  prev[0]={0};prev[1]={0,16};
  if(f==0)prev[2]={0,32};
  else if(f==1)prev[2]={0,16,32};
  else {assert(f==2);prev[2]={0,16,32,48};}
  prev[3]=prev[u];
  for(int i:prev[v])prev[3].push_back(i+64);
  A=prev[swap?y:3];B=prev[swap?3:y];
  for(int&i:B)i+=128;
  for(int a:A)for(int o:O)t.push_back(a|o);
  for(int b:B)for(int e:E)t.push_back(b|e);
  assert(t.size()<=N);
  assert(std::set<int>(t.begin(),t.end()).size()==t.size());
  id=10000*f+1000*u+100*v+10*y+swap;
 }
 bool useful()const{
   if(v<2&&y<2)return false;
   if(f==0&&u!=1&&v!=1&&y!=1)return false;
   // Interchanging independent H and J removes three symmetric choices.
   if(f==0&&(u==2||(u==0&&v==2)||(u==1&&v==2&&y==2)))return false;
   if(u==v&&y==u)return false;
   // Common factor H throughout all data used after H in the M diagram.
   if(f==2&&u>=1&&y>=1)return false;
   return true;
 }
};
struct Patt{
 int i,j,k,l,off,base;
};
using Patterns=std::map<int,std::vector<Patt>>;
Patterns make_patterns(int type,int D){
 Family F(type,0,1,2,0,0);
 Patterns P;
 Dim z{};
 auto add=[&](int i,int j,int k,int l){
  z[0]=i;z[1]=j;z[2]=k;z[3]=l;
  std::set<std::array<int,3>> best;
  int loss=type==0?1:2;
  for(Span E:options(z,F.E,loss))for(Span O:options(z,F.O,loss)){
   int len=std::max(E.hi,O.hi)-std::min(E.lo,O.lo);
   if(len>=D)continue;
   int delta=E.width()-O.width(),off=O.lo-E.lo,base=2*len-E.width();
   best.insert({delta,off,base});
  }
  for(auto [delta,off,base]:best)P[delta].push_back({i,j,k,l,off,base});
 };
 if(type==0){
  for(int i=-D+2;i<D;i+=2)for(int j=-D+1;j<D;j+=2)
  for(int k=-D+2;k<D;k+=2)for(int l=-D+1;l<D;l+=2){
    using Q=std::array<int,4>;
    auto z=Q{i,j,k,l};
    if(z<=Q{k,l,i,j}&&z<=Q{-i,-j,-k,-l}&&z<=Q{-k,-l,-i,-j})add(i,j,k,l);
  }
 }else if(type==1){
  for(int i=1;i<D;i+=2)for(int j=i;j<D;j+=2)for(int k=j;k<D;k+=2)
  for(int l=-D+2;l<D;l+=2)add(i,j,k,l);
 }
 return P;
}
template<typename Run>
void degree_search(Run& R,const Patterns&P,int D){
 auto& F=R.F;Dim z{};
 for(z[4]=0;z[4]<=D;z[4]+=2){
  int vmin=F.f==1?z[4]-D:0;
  int vmax=F.f==2?D-z[4]:D;
  for(z[5]=vmin;z[5]<=vmax;z[5]+=2){
   auto lo=hull(z,F.prev[F.u]).lo;
   auto hi=hull(z,F.prev[F.v]).lo;
   auto other=hull(z,F.prev[F.y]);
   for(int p=F.u==F.v?0:-D;p<=D;p+=2){
    z[6]=p+lo-hi;
    std::set<std::array<int,5>> seen;
    for(auto W:options(z,F.prev[3],N)){
      if(W.width()>D)continue;
      Span A=F.swap?other:W,B=F.swap?W:other;
      auto it=P.find(A.width()-B.width());if(it==P.end())continue;
      for(auto [i,j,k,l,off,base]:it->second){
        if(A.width()+base!=6)continue;
        z[0]=i;z[1]=j;z[2]=k;z[3]=l;
        z[7]=A.lo-B.lo+off;
        if(seen.insert({i,j,k,l,z[7]}).second)R.check(z);
      }
    }
   }
  }
 }
}
// A primitive reduced echelon system p[j].x = p[j][8], indexed by pivot.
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
 bool extend(int a,int b,int val){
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
    assert(p[j][j]>0&&p[j][j]<=908&&delta<=908);
    for(int k=0;k<n;k++)assert(std::abs(p[j][k])<=908);
    delta=std::lcm(delta,p[j][j]);
  }
  assert(delta<=908);return true;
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
       assert(std::abs(p[n])<=10000);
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

struct Fiber{int mask[N],len;};
struct Part{Fiber g[N];int count=0;};

// Modulo nine, (-2)^h is 1-3h. After division by three each
// vanishing group imposes an affine condition on h modulo three.
struct Tri{
 std::array<Row,n> p{};
 bool add(Row x){
   for(int j=0;j<n;j++){
     int a=x[j]%3;if(!a)continue;
     if(a>1)a-=3;
     if(a<-1)a+=3;
     if(p[j][j]){
       for(int k=j+1;k<=n;k++)x[k]-=a*p[j][k];
     }else{
       p[j][j]=1;
       for(int k=j+1;k<=n;k++)p[j][k]=(x[k]*a)%3;
       return true;
     }
   }
   return x[n]%3==0;
 }
 bool pair(int x,int y,int s){
   Row r{};for(int j=0;j<n;j++)r[j]=((x>>j)&1)-((y>>j)&1);r[n]=s;
   return add(r);
 }
 bool start(const Part&Q,int tau){
   for(int j=0;j<Q.count;j++){
     auto&g=Q.g[j];Row r{};
     for(int i=0;i<g.len;i++){
       int m=g.mask[i],sgn=__builtin_parity(m&tau)?-1:1;
       r[n]+=sgn;
       while(m){r[__builtin_ctz(m)]+=sgn;m&=m-1;}
     }
     if(r[n]%3)return false;
     r[n]/=3;
     if(!add(r))return false;
   }
   return true;
 }
};
struct Counts{
 long long states=0,all=0,f3=0,signs=0,sub=0,sol=0,actual=0,hard=0;
};
struct Run{
 Family F;
 Counts total{};
 std::set<std::array<unsigned char,N>> seen;
 Dim degree{};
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
  int rep,shift;
 };
 struct Sub{
  Dim dir;
  int mask[N],length;
 };
 std::set<std::array<Row,n>> local;
 int tau=0;
 const Part *Q=nullptr;
 Counts *counts=nullptr;
 // Sign of a mask m is (-1)^(tau.m) times the sign of (-2)^(h.m).
 // Compute v2 of the signed sum relative to its first term, or signal zero.
 int valuation(const Project&H,Sub&q,Valuation&v)const{
  int first=q.mask[0];
  if(q.length==1){v={first,0};return 1;}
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
     if(z==m){groups[z].dir=v;groups[z].length=0;++m;}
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
  for(auto p:{&F.A,&F.B,&F.E,&F.O,&F.prev[1],&F.prev[2]}){
   if(compact(H,p->data(),int(p->size()),v)<=0)return false;
  }
  return true;
 }

 // For pivot integrality only the free residues modulo delta matter.
 bool integral(const Project&P,Dim&x,int i=0)const{
  if(i<n){
   if(!P.dir[i][i])return integral(P,x,i+1);
   for(int k=0;k<P.delta;k++){
    x[i]=k%2?(k+1)/2:-(k/2);
    if(integral(P,x,i+1))return true;
   }
   return false;
  }
  for(int j=0;j<n;j++)if(!P.dir[j][j]){
   int b=P.bias[j];
   for(int k=0;k<n;k++)b+=x[k]*P.dir[j][k];
   if(b%P.delta)return false;
   x[j]=b/P.delta;
  }
  return true;
 }
 static int wt(I x){
  if(x<0)x=-x;
  int w=0;
  while(x){if(x%2){++w;x+=(x%4==1?-1:1);}x/=2;}
  return w;
 }
 int weight(const Project&P,const Masks&v)const {
    int m=int(v.size());assert(m<=8);
    Dim dir[8];int h[8];bool used[8]{};
    for(int i=0;i<m;i++){dir[i]=P(v[i]);h[i]=P.height(v[i]);}
    int cost=0;
    for(int i=0;i<m;i++){
      if(used[i])continue;
      int lo=h[i];
      for(int j=i+1;j<m;j++)if(dir[i]==dir[j])lo=std::min(lo,h[j]);
      I c=0;
      for(int j=i;j<m;j++)if(dir[i]==dir[j]){
        used[j]=true;
        int l=h[j]-lo;
        if(l%P.delta)return -1000;
        l/=P.delta;
        if(l>56)return 100;
        c+=(__builtin_parity(v[j]&tau)^(l&1))?-(I(1)<<l):I(1)<<l;
      }
      cost+=wt(c);
    }
    return cost;
 }
 bool short_case(const Project&P)const{
   int a=weight(P,F.E);if(a<=0)return true;
   int b=weight(P,F.O);if(b<=0||a+b<=6)return true;
   a=weight(P,F.A);if(a<=0)return true;
   b=weight(P,F.B);if(b<=0||a+b<=3)return true;
   for(int i=1;i<4;i++)if(weight(P,F.prev[i])<=1)return true;
   return false;
 }
 std::set<std::pair<int,std::array<Row,n>>> emitted;
 void terminal(const Rows& H){
   ++counts->sol;
   Project P(H);
   Dim h{};
   if(!integral(P,h))return;
   ++counts->actual;
   if(short_case(P))return;
   if(!emitted.insert({tau,H.p}).second)return;
   ++counts->hard;
   {
     std::printf("%d %d %d %d",F.type,F.id,n-H.rank,tau);
     for(int m:degree)std::printf(" %d",m);
     for(int j=0;j<n;j++){
       std::printf(" %d",h[j]);
       for(int k=0;k<n;k++)if(P.dir[k][k])std::printf(" %d",P.dir[j][k]);
     }
     std::puts("");
   }
 }
 // H contains the affine relations on coefficient heights. Branch on
 // a tied valuation. Here all terminal ranks are retained.
 void explore(const Rows&H,const Tri&tri){
  if(!local.insert(H.p).second)return;
  assert(local.size()<400000);
  ++counts->sub;
  Project h(H);
  Valuation best[N],pending[N];int m=N+1;
  for(int j=0;j<Q->count;j++){
   auto&g=Q->g[j];
   int k=compact(h,g.mask,g.len,pending);
   if(k<0||k==1)return;
   if(!k||k>=m)continue;
   std::copy(pending,pending+k,best);
   m=k;if(m==2)break;
  }
  if(m==N+1){
   if(possible(h))terminal(H);
   return;
  }
  assert(H.rank<7);
  if(m>=3&&short_case(h))return;
  for(int i=0;i<m;i++)for(int j=i+1;j<m;j++){
   int x=best[i].rep,y=best[j].rep,d=best[j].shift-best[i].shift;
   Tri nt=tri;if(!nt.pair(x,y,d))continue;
   Rows h2=H;
   if(h2.extend(x,y,d))explore(h2,nt);
  }
 }

 void check(const Dim&z){
    ++total.states;
    int group[512];std::fill(group,group+512,-1);
    Part p{}; std::array<unsigned char,N> code{};
    int j=0;
    for(int m:F.t){
       assert((deg(z,m)&1)==1);
       int v=deg(z,m)+256;assert(v>0&&v<512);
       if(group[v]==-1){group[v]=p.count;p.g[p.count++].len=0;}
       auto&g=p.g[group[v]];g.mask[g.len++]=m;
       code[j++]=group[v];
    }
    for(int i=0;i<p.count;i++)if(p.g[i].len==1)return;
    if(!seen.insert(code).second)return;
    ++total.all;
    std::sort(p.g,p.g+p.count,[](const Fiber&a,const Fiber&b){
      return a.len!=b.len?a.len<b.len:a.mask[0]<b.mask[0];});
    degree=z;counts=&total;Q=&p;
    bool ok=false;
    // tau_x=0 by X -> -X. This does not change any even input.
    for(int j=0;j<128;j++)if(ternary(p,j)){
       Tri tri;if(!tri.start(p,j))continue;
       ++total.signs;ok=true;tau=j;
       local.clear();explore(Rows{},tri);
    }
    if(ok)++total.f3;
 }
 void print()const{
   auto &s=total;
   std::fprintf(stderr,"%d.%05d %8lld %8lld %8lld %8lld %10lld %8lld %8lld %8lld\n",F.type,F.id,s.states,s.all,s.f3,s.signs,s.sub,s.sol,s.actual,s.hard);
   std::fflush(stderr);if(std::fflush(stdout)||std::ferror(stdout))std::abort();
 }
};
}
int main(int argc,char**argv){
 if(argc!=2)return 1;
 using namespace study;
 int D=6,t=std::atoi(argv[1]);assert(t==0||t==1);
 Patterns P=make_patterns(t,D);
 for(int f=0;f<3;f++)for(int u=0;u<3;u++)for(int v=u;v<3;v++)
 for(int y=0;y<3;y++)for(int q=0;q<2;q++){
   Family F(t,f,u,v,y,q);
   if(!F.useful())continue;
   Run R(F);degree_search(R,P,D);R.print();
 }
}
