// Finite residue exclusions for seven and four specified integer targets.
// Select a binary cycle by setting PERIOD_HALF=61 or 73 at compilation.
// Bank port masks are regenerated and verified separately in Python.
#ifdef NDEBUG
#error Assertions must remain enabled
#endif
#ifndef PERIOD_HALF
#define PERIOD_HALF 61
#endif
constexpr int H=PERIOD_HALF;
static_assert(H==61 || H==73);

#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <vector>

using U=uint64_t;
using V=__uint128_t;
constexpr U M=(H==61?768614336404564651ULL:1795918038741070627ULL);
static_assert(((V(1)<<H)+1)==V(M)*(H==61?3:5259));
constexpr U add(U a,U b){U x=a+b;return x>=M?x-M:x;}
constexpr U sub(U a,U b){return a>=b?a-b:(a+M)-b;}
constexpr U neg(U a){return a==0?0:M-a;}
constexpr U mul(U a,U b){return (V(a)*b)%M;}
template<class T>T power(T a,U b){
 T d=1;
 while(b){
  if(b&1)d=mul(d,a);
  a=mul(a,a);b>>=1;
 }
 return d;
}
U inv(U a){
 assert(a);
 U x=power(a,M-2);
 assert(mul(a,x)==1);
 return x;
}
constexpr int K=2*H;
std::vector<U> G,R,P;
std::vector<U> labels;
U target;
void uniq(std::vector<U>&a){
 std::sort(a.begin(),a.end());
 a.erase(std::unique(a.begin(),a.end()),a.end());
}
void init(int k,int family){
 G.clear();R.clear();P.clear();
 for(int i=0;i<K;i++)G.push_back(power<U>(2,i));
 assert(G[H]==M-1 && power<U>(2,K)==1);
 U y=power<U>(2,k),y2=mul(y,y);
 U a=add(1,power<U>(y,15)),b=add(1,mul(power<U>(y,14),a)),c=add(b,y2);
 U d=add(1,power<U>(y,4)),e=add(d,y2),f=add(e,power<U>(y,12));
 if(family==7){
  target=sub(mul(c,c),mul(power<U>(y,27),mul(f,f)));
  labels={1,a,b,c,d,e,f};
 }else if(family==4){
  U h=sub(1,mul(2,y)),j=add(15,mul(2,y)),z=add(11,mul(2,y));
  target=mul(sub(3,mul(2,y)),sub(mul(z,z),mul(mul(4,y),mul(h,h))));
  labels={1,h,j,z};
 }else{
  assert(family==6);
  U h=add(1,y2),j=add(h,power<U>(y,14));
  target=sub(mul(c,c),mul(power<U>(y,27),mul(f,f)));
  labels={1,h,j,c,e,f};
 }
 assert(labels.size()<=7);

 R.push_back(0);
 for(U z:labels)for(U h:G)R.push_back(mul(z,h));
 uniq(R);
 for(U x:R)for(U y:R)P.push_back(add(x,y));
 uniq(P);
 for(U x:labels)std::printf("%llu ",(unsigned long long)x);
 std::printf("N=%d T=%llu R=%zu P=%zu ",k,(unsigned long long)target,R.size(),P.size());
 std::fflush(stdout);
}

struct Shape{
 int n,index,ports,freedom,common,diagrams;
 unsigned row[6];
};
#include "mask_data.hpp"
#include <ctime>
using Slots=std::array<U,4>;
U evaluate(unsigned mask,const Slots&params){
 U sum=0;
 while(mask){
  int term=__builtin_ctz(mask);
  U v=1;
  while(term){
    int k=__builtin_ctz(term);
    v=mul(v,params[k]);
    term&=term-1;
  }
  sum=add(sum,v);
  mask&=mask-1;
 }
 return sum;
}
struct Lookup{
 static constexpr int B=23;
 U bits[(U(1)<<B)/64];
 std::vector<U> exact;
 static inline U pos(U x){return (x^(x>>25))*0x6c30de643f07c57dULL;}
 inline bool has(U x)const{
   U i=pos(x);
   U m=(U(1)<<(i&63))|(U(1)<<((i>>6)&63));
   if((bits[i>>(64-B+6)]&m)!=m)return false;
   return std::binary_search(exact.begin(),exact.end(),x);
 }
 void prepare(std::vector<U> v){
   uniq(v);
   exact=std::move(v);
   std::fill(std::begin(bits),std::end(bits),0);
   for(U x:exact){
    U i=pos(x);bits[i>>(64-B+6)]|=(U(1)<<(i&63))|(U(1)<<((i>>6)&63));
   }
   for(U x:exact)assert(has(x));
 }
};
Lookup pairs,quotients;
inline bool member(U x){
 return std::binary_search(R.begin(),R.end(),x);
}
void prepare(){
 pairs.prepare(P);
 std::vector<U> ratios;
 for(U a:P)if(a)ratios.push_back(mul(target,inv(a)));
 quotients.prepare(ratios);
 for(U a:R)if(a)assert(mul(a,inv(a))==1);
 assert(G.size()==K);
}
void write_mon(U z){
 if(!z){std::printf(" zero");return;}
 for(int i=0;i<(int)labels.size();i++)for(int j=0;j<K;j++)
   if(mul(labels[i],G[j])==z){std::printf(" %d*2^%d",i,j);return;}
 std::abort();
}
void write_pair(U x){
 for(U r:R)if(member(sub(x,r))){write_mon(r);write_mon(sub(x,r));return;}
 std::abort();
}
void write_vars(const Slots&u){
 std::printf(" variables ");
 for(U a:u)if(a)write_mon(a);
}
bool residual(U l,U m,U n,const Slots&z){
 if(!l){
   if(!m&&!n)return false;
   if(!m)std::swap(m,n);
   U id=inv(m);
   for(U r:R){
    U w=mul(sub(target,mul(n,r)),id);
    if(member(w)){
       write_vars(z);std::printf(" zero primary ");write_mon(w);write_mon(r);return true;
    }
   }
   return false;
 }
 U h=inv(l),t=mul(target,h),d=mul(m,h),e=mul(n,h);
 if(d==e&&d){
    for(U p:P){
      U s=sub(t,mul(d,p));
      if(pairs.has(s)){
       write_vars(z);std::printf(" two pairs ");write_pair(s);write_pair(p);return true;
      }
    }
    return false;
 }
 if(!d)std::swap(d,e);
 auto test=[&](U p,U q){
  U x=sub(sub(t,mul(d,p)),mul(e,q));
  if(pairs.has(x)){
   write_vars(z);std::printf(" singles ");write_pair(x);write_mon(p);write_mon(q);return true;
  }
  return false;
 };
 if(!d)return test(0,0);
 std::array<U,1+7*K> v;
 int sz=0;v[sz++]=t;
 for(U x:labels){
   U r=mul(d,x);
   for(int j=0;j<K;j++){v[sz++]=sub(t,r);r=add(r,r);}
 }
 auto which=[&](int i){return i?mul(labels[(i-1)/K],G[(i-1)%K]):U(0);};
 for(int i=0;i<sz;i++)if(pairs.has(v[i]))return test(which(i),0);
 if(!e)return false;
 for(U x:labels){
   U r=mul(e,x);
   for(int j=0;j<K;j++){
     for(int i=0;i<sz;i++)if(pairs.has(sub(v[i],r)))return test(which(i),mul(x,G[j]));
     r=add(r,r);
   }
 }
 return false;
}

#include <set>
#include <map>
U canonical(U x){
 // The two signs occur at a difference of H binary shifts.
 U t=x;
 for(int j=0;j<H;++j){
   t=std::min(t,std::min(x,neg(x)));
   x=add(x,x);
 }
 return t;
}
std::vector<U> orbit(const std::vector<U>&A){
 std::vector<U> w;w.reserve(A.size());
 for(U x:A)w.push_back(canonical(x));
 uniq(w);return w;
}
std::vector<U> p0;
Lookup triples;
void make_trip(){
 p0=orbit(P);
 std::vector<U> w{0};
 // Zero is allowed. Use one of the nonzero leaves to normalize the tuple.
 for(U x:labels)for(U p:P)w.push_back(canonical(add(x,p)));
 triples.prepare(w);
 std::printf(" pair classes %zu triple classes %zu",p0.size(),triples.exact.size());
 std::fflush(stdout);
}
bool D(U z){return triples.has(canonical(z));}
template<size_t n>using Coef=std::array<U,n>;
template<size_t n>std::vector<Coef<n>> classes(const Shape&s){
 std::vector<Coef<n>> out;
 Slots z{};
 assert(s.freedom<=3&&int(n)==s.ports-1);
 for(int i=0;i<(s.freedom>=1?K:1);i++){
  z[0]=G[i];
  for(int j=0;j<(s.freedom>=2?K:1);j++){
   z[1]=G[j];
   for(int k=0;k<(s.freedom>=3?K:1);k++){
    z[2]=G[k];
    Coef<n> v{};v[0]=canonical(evaluate(s.row[0],z));
    for(size_t l=1;l<n;l++)
       v[l]=s.row[l+1]==s.row[0]?v[0]:canonical(evaluate(s.row[l+1],z));
    out.push_back(v);
   }
  }
 }
 std::sort(out.begin(),out.end());
 out.erase(std::unique(out.begin(),out.end()),out.end());
 return out;
}
bool three(const Shape&s){
 auto W=classes<2>(s);
 std::printf(" %zu classes ",W.size());std::fflush(stdout);
 U l0=0,u=0;
 for(auto [l,m]:W){
  if(!l){
    if(m&&member(mul(target,inv(m))))return true;
    continue;
  }
  if(l0!=l){u=inv(l);l0=l;}
  U t=mul(target,u);
  if(l==m){if(D(t))return true;continue;}
  if(pairs.has(t))return true;
  if(m){
    U f=mul(m,u);
    for(U x:labels){
      U h=mul(f,x);
      for(int j=0;j<K;j++){
       if(pairs.has(sub(t,h))){
         std::printf("positive %llu %llu ",(unsigned long long)l,(unsigned long long)m);
         write_pair(sub(t,h));write_mon(mul(x,G[j]));return true;
       }
       h=add(h,h);
      }
    }
   }
 }
 return false;
}

Lookup sums;
bool sums_of_four(std::vector<U> query){
 // The set P+P is invariant under G. Normalize the first pair.
 sums.prepare(orbit(query));
 for(U q:p0)for(U z:P)if(sums.has(canonical(add(q,z))))return true;
 return false;
}
bool four(const Shape&s){
 auto W=classes<3>(s);std::printf(" %zu classes ",W.size());std::fflush(stdout);
 std::vector<U> solo;
 std::map<U,std::vector<U>> paired;
 for(auto [l,m,n]:W){
  if(l==m&&l==n){
   if(l)solo.push_back(mul(target,inv(l)));
   continue;
  }
  if(l==m||l==n){
   if(l==n)std::swap(m,n);
   if(!l){
    if(n&&member(mul(target,inv(n))))return true;
    continue;
   }
   U h=inv(l);
   for(U z:R)if(D(mul(h,sub(target,mul(n,z)))))return true;
   continue;
  }
  if(m==n){
   paired[m].push_back(l);continue;
  }
  if(residual(l,m,n,{}))return true;
 }
 for(auto &[m,els]:paired){
  std::vector<U> z;
  for(U p:P)z.push_back(canonical(sub(target,mul(m,p))));
  sums.prepare(std::move(z));
  for(U l:els)for(U p:p0)if(sums.has(canonical(mul(l,p))))return true;
 }
 if(!solo.empty()&&sums_of_four(std::move(solo)))return true;
 return false;
}
bool five(const Shape&s){
 // Exactly one variable in a five-gate diagram, none in a four-gate one.
 int r=0;
 for(int i=0;i<5;i++){
  assert(s.row[i]==1||s.row[i]==3);
  r+=(s.row[i]==3);
 }
 if(s.n==4){
  assert(!r);
  for(U p:P)if(D(sub(target,p)))return true;
  return false;
 }
 assert(2<=r&&r<=5);
 std::vector<U> hs,query;
 for(U a:G)hs.push_back(canonical(add(1,a)));
 uniq(hs);
 std::printf(" %zu classes ",hs.size());std::fflush(stdout);
 for(U h:hs){
  if(r==2){
   for(U p:P)if(D(sub(target,mul(h,p))))return true;
   continue;
  }
  if(!h){
   if((r==3&&pairs.has(target))||(r==4&&member(target)))return true;
   continue;
  }
  U w=inv(h);
  if(r==3){
   for(U p:P)if(D(mul(sub(target,p),w)))return true;
  }
  if(r==4){
   for(U x:R)query.push_back(mul(sub(target,x),w));
  }
  if(r==5){
   U v=mul(target,w);
   for(U p:P)if(D(sub(v,p)))return true;
  }
 }
 if(!query.empty()&&sums_of_four(std::move(query)))return true;
 return false;
}
bool six(const Shape&s){
 assert(s.freedom==0);
 for(U x:triples.exact){
  U v=x;
  for(int j=0;j<K;j++){
   if(D(sub(target,v)))return true;
   v=add(v,v);
  }
 }
 return false;
}

bool variable_swap(const Shape&s,int i,int j){
 std::array<unsigned,6> a{},b{};
 for(int r=0;r<6;r++){
   unsigned row=a[r]=s.row[r];
   while(row){
    unsigned m=__builtin_ctz(row);
    if(bool(m&(1<<i))!=bool(m&(1<<j)))m^=(1<<i)|(1<<j);
    b[r]|=1u<<m;
    row&=row-1;
   }
 }
 std::sort(a.begin(),a.end());std::sort(b.begin(),b.end());return a==b;
}
struct Run {
 const Shape& s;
 bool ord[4][4]{};
 int idx[4]{};
 Slots z{};
 long long visits=0;
 explicit Run(const Shape&t):s(t){
  assert(s.ports>=2&&s.ports<=4&&s.row[0]==s.row[1]);
  for(int j=0;j<s.freedom;j++)for(int i=0;i<j;i++)ord[j][i]=variable_swap(s,i,j);
 }
 bool check(int level=0){
  if(level==s.freedom){
   visits++;
   return residual(evaluate(s.row[0],z),evaluate(s.row[2],z),evaluate(s.row[3],z),z);
  }
  int a=0;
  for(int i=0;i<level;i++)if(ord[level][i])a=std::max(a,idx[i]);
  if(level+1==s.freedom&&s.ports==2){
   int n=1<<level;
   U base=evaluate(s.row[0]&((1u<<n)-1),z),v=evaluate(s.row[0]>>n,z);
   U w=mul(v,G[a]);
   for(int i=a;i<K;i++){
    ++visits;
    U l=add(base,w);
    if(quotients.has(l)){
     z[level]=G[i];
     assert(evaluate(s.row[0],z)==l);
     write_vars(z);std::printf(" pair ");write_pair(mul(target,inv(l)));return true;
    }
    w=add(w,w);
   }
   return false;
  }
  for(int i=a;i<K;i++){
   z[level]=G[i];idx[level]=i;
   if(check(level+1))return true;
  }
  z[level]=0;
  return false;
 }
};

bool check_shape(const Shape&s){
 if(s.ports==6)return six(s);
 if(s.ports==5)return five(s);
 if(s.ports==4)return four(s);
 if(s.ports==3)return three(s);
 if(s.ports==2){
  Run t(s);bool z=t.check();
  std::printf(" %lld assignments ",t.visits);return z;
 }
 return true;
}
bool examine(const Shape&s){
 std::printf("\nrow %d.%d",s.n,s.index);std::fflush(stdout);
 auto start=std::clock();
 bool ok=check_shape(s);
 std::printf(" %s %.3f CPU seconds",ok?"PASSES":"excluded",double(std::clock()-start)/CLOCKS_PER_SEC);
 std::fflush(stdout);return ok;
}

namespace testseven {
std::map<U,std::set<int>> pending;
void defer(int row,U z){pending[canonical(z)].insert(row);}

void finish(std::set<int>&unresolved){
 if(pending.empty())return;
 std::printf("\n%zu distinct pending four-term orbits",pending.size());std::fflush(stdout);
 if(pending.size()<=200){
    for(auto&[z,rows]:pending)for(U p:P)if(pairs.has(sub(z,p))){
       unresolved.insert(rows.begin(),rows.end());break;
    }
 }else{
    std::vector<U> keys;
    for(auto&z:pending)for(U k:G)keys.push_back(mul(z.first,k));
    sums.prepare(std::move(keys));
    for(U q:p0)for(U p:P){
       U z=add(q,p);
       if(sums.has(z)){
         const auto& rows=pending.at(canonical(z));
         unresolved.insert(rows.begin(),rows.end());
       }
    }
 }
 pending.clear();
}

// Same four-port calculation as in four_verify.cpp. The all-equal case
// appends its four-term queries to the common list.
bool batch_four(const Shape&s){
 auto W=classes<3>(s);std::printf(" %zu classes ",W.size());std::fflush(stdout);
 std::vector<U> solo;
 std::map<U,std::vector<U>> paired;
 for(auto [l,m,n]:W){
  if(l==m&&l==n){
   if(l)solo.push_back(mul(target,inv(l)));
   continue;
  }
  if(l==m||l==n){
   if(l==n)std::swap(m,n);
   if(!l){
    if(n&&member(mul(target,inv(n))))return true;
    continue;
   }
   U h=inv(l);
   for(U z:R)if(D(mul(h,sub(target,mul(n,z)))))return true;
   continue;
  }
  if(m==n){
   paired[m].push_back(l);continue;
  }
  if(residual(l,m,n,{}))return true;
 }
 for(auto &[m,els]:paired){
  std::vector<U> z;
  for(U p:P)z.push_back(canonical(sub(target,mul(m,p))));
  sums.prepare(std::move(z));
  for(U l:els)for(U p:p0)if(sums.has(canonical(mul(l,p))))return true;
 }
 for(U z:solo)defer(s.index,z);
 return false;
}

bool check(const Shape&s){
 if(s.ports==4)return batch_four(s);
 if(s.n==5&&s.index==4){
    assert(s.ports==5&&s.freedom==1);
    assert(std::count(s.row,s.row+5,3u)==4&&std::count(s.row,s.row+5,1u)==1);
    std::vector<U> h;
    for(U z:G)h.push_back(canonical(add(1,z)));
    uniq(h);
    for(U l:h){
       if(!l){if(member(target))return true;continue;}
       U w=inv(l);
       for(U x:R)defer(s.index,mul(sub(target,x),w));
    }
    return false;
 }
 return check_shape(s);
}


}
int main(int argc,char**argv){
 if(argc<3)return 2;
 int family=std::atoi(argv[1]); int n=std::atoi(argv[2]);
 assert(n>=0&&n<K&&(family==4||family==6||family==7));
 int gates=(n%2==0?4:5), nr=gates==4?14:51;
 std::printf("family=%d ring=%d modulus=%llu gates=%d\n",family,H,(unsigned long long)M,gates);
 init(n,family);
 if(target){prepare();make_trip();}
 std::set<int> bad,seen;
 for(int j=3;j<argc||(j<nr+3&&argc==3);++j){
  int i=argc>3?std::atoi(argv[j]):j-2;
  assert(1<=i&&i<=nr&&seen.insert(i).second);
  auto&s=gates==4?cases4[i-1]:cases5[i-1];
  assert(s.index==i&&s.n==gates);
  std::printf("\nrow %d.%d",gates,i);std::fflush(stdout);
  auto start=std::clock();
  if(!target||testseven::check(s)){bad.insert(i);std::printf(" HIT");}
  std::printf(" %.2f s",double(std::clock()-start)/CLOCKS_PER_SEC);std::fflush(stdout);
 }
 testseven::finish(bad);
 std::printf("\nremaining %d",(int)bad.size());
 for(int i:bad)std::printf(" %d",i);
 std::puts("");
 return 0;
}
