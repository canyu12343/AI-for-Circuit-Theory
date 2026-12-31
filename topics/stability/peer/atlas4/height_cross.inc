// Included by height_cross.py in a temporary instrumented build.
// No rational echelon arithmetic or coefficient-height pruning is imported.
// Each h_j is expressed as a constant plus integral linear combinations
// of a free integer basis. A new constraint updates that basis by Bezout.
namespace alternate {
using Int=std::int64_t;
using Large=__int128_t;
using Vec=std::array<Int,n+1>;
using Key=std::array<int,4>;
using Sig=std::array<std::uint16_t,N>;
struct Link{int a,b,c;};
struct Record{std::array<Vec,n> V{};bool seen=false;};
std::map<Key,std::vector<Record>> records;
long long initial=0,visited=0,found=0;
int maxgap=0,maxcache=0;
Int peak=0;
Int narrow(Large x){
 const auto lim=Large(1)<<48;
 assert(x>-lim&&x<lim);return Int(x);
}

void read_records(){
 int t,f,k,tau;
 while(std::scanf("%d%d%d%d",&t,&f,&k,&tau)==4){
   assert(k>=1&&k<n);
   Record W;
#ifdef CUBIC
   int d;for(int j=0;j<n;j++)assert(std::scanf("%d",&d)==1);
#endif
   for(int j=0;j<n;j++)for(int i=0;i<=k;i++){
     int x;assert(std::scanf("%d",&x)==1);W.V[j][i]=x;
   }
   // Every free column has a pure nonzero coordinate.
   for(int i=1;i<=k;i++){
     bool ok=false;
     for(auto &v:W.V)if(v[i]){
       bool pure=true;
       for(int j=1;j<=k;j++)if(j!=i&&v[j])pure=false;
       if(pure)ok=true;
     }
     assert(ok);
   }
   records[{t,f,k,tau}].push_back(W);
 }
 assert(std::feof(stdin));
}
void final_report(){
 int total=0,miss=0;
 for(const auto&[key,L]:records)for(const auto&r:L){
    total++;if(!r.seen)++miss;
 }
 std::fprintf(stdout,"sign cases %lld, nodes %lld, matched terminals %lld, records reached %d/%d\n",initial,visited,found,total-miss,total);
 std::fprintf(stdout,"max gap %d, largest branching cache %d, largest lattice entry %lld\n",maxgap,maxcache,(long long)peak);
 std::fflush(stdout);assert(!miss);
}
std::pair<Int,Int> bezout(Int a,Int b){
  if(!b){assert(a);return {a>0?1:-1,0};}
  auto [x,y]=bezout(b,a%b);
  return {y,narrow(Large(x)-Large(a/b)*y)};
}
Vec linear_form(const std::array<Vec,n>&V,int mask){
 Vec a{};
 while(mask){
   const auto &v=V[__builtin_ctz(mask)];
   for(int i=0;i<=n;i++)a[i]+=v[i];
   mask&=mask-1;
 }
 return a;
}
struct State{
 int k=n;
 std::array<Vec,n> V{};
 std::array<Link,n> links{};
 State(){for(int j=0;j<n;j++)V[j][j+1]=1;}
 bool intersect(int a,int b,int c){
   assert(k>=2);links[n-k]={a,b,c};
   auto r=linear_form(V,a),s=linear_form(V,b);
   for(int i=0;i<=k;i++)r[i]-=s[i];
   Int rhs=c-r[0];
   for(int j=1;j<k;j++)if(r[j]){
     auto [x,y]=bezout(r[k],r[j]);Int g=std::gcd(r[k],r[j]);
     assert(Large(x)*r[k]+Large(y)*r[j]==g);
     for(auto&v:V){
       Int u=v[k],w=v[j];
       v[k]=narrow(Large(x)*u+Large(y)*w);
       v[j]=narrow(Large(r[k]/g)*w-Large(r[j]/g)*u);
     }
     r[k]=g;r[j]=0;
   }
   assert(r[k]);
   if(rhs%r[k])return false;
   Int fix=rhs/r[k];
   for(auto&v:V){
     v[0]=narrow(Large(v[0])+Large(v[k])*fix);
     v[k]=0;
     for(int j=0;j<k;j++)peak=std::max(peak,std::abs(v[j]));
   }
   --k;return true;
 }
 bool fits(const Record&r)const{
   for(int j=0;j<n-k;j++){
     auto [a,b,c]=links[j];
     auto x=linear_form(r.V,a),y=linear_form(r.V,b);
     if(x[0]-y[0]!=c)return false;
     for(int i=1;i<=k;i++)if(x[i]!=y[i])return false;
   }
   return true;
 }
};

int binary_weight(Large c){
 if(c<0)c=-c;
 int w=0;
 while(c){
    if(c&1){++w;if((c&3)==1)--c;else ++c;}
    c>>=1;
 }
 return w;
}

struct Term{
    int mask,adjust;
};
struct Check{
 const Family&F;const Part&Q;
 int tau,required;
 std::set<Sig> cache;
 Check(const Family&f,const Part&q,int t,int r):F(f),Q(q),tau(t),required(r){}
 // Sum each coefficient directly in signed 128-bit arithmetic.
 int combine(const State&S,const int*terms,int m,Term*out,
             std::uint16_t*key)const{
   Vec v[N];
   int id[N],nr=0,first[N];
   Int lo[N];
   Large sum[N];
   for(int i=0;i<m;i++){
     v[i]=linear_form(S.V,terms[i]);
     int j=0;
     while(j<nr&&!std::equal(v[i].begin()+1,v[i].begin()+S.k+1,v[first[j]].begin()+1))j++;
     if(j==nr){
       first[j]=i;lo[j]=v[i][0];sum[j]=0;nr++;
     }
     id[i]=j;lo[j]=std::min(lo[j],v[i][0]);
   }
   for(int i=0;i<m;i++){
     int j=id[i];Int h=v[i][0]-lo[j];assert(h>=0&&h<=112);
     maxgap=std::max(maxgap,int(h));
     if(key){
       int u=first[j];int gap=int(v[i][0]-v[u][0]);
       key[i]=std::uint16_t(terms[u]*256+128+gap);
     }
     bool minus=bool(__builtin_parity(terms[i]&tau))!=(v[i][0]%2!=0);
     sum[j]+=minus ? -(Large(1)<<h) : (Large(1)<<h);
   }
   int nout=0;
   for(int j=0;j<nr;j++)if(sum[j]){
      if(!out){nout+=binary_weight(sum[j]);continue;}
      int offset=int(lo[j]-v[first[j]][0]);
      while(sum[j]%2==0){sum[j]/=2;++offset;}
      out[nout++]={terms[first[j]],offset};
   }
   return nout;
 }
 bool shortcut(const State&S)const{
   auto weight=[&](auto&v){return combine(S,v.data(),int(v.size()),nullptr,nullptr);};
   int e=weight(F.E),o=weight(F.O);
   if(!e||!o||e+o<=6)return true;
   int a=weight(F.A),b=weight(F.B);
   if(!a||!b||a+b<=3)return true;
#ifdef CUBIC
   for(int j=1;j<4;j++)if(weight(F.prev[j])<2)return true;
#endif
   return false;
 }
 void terminal(const State&S){
#ifdef CUBIC
   int diagram=F.id;
#else
   int diagram=F.diagram;
#endif
   Key key{F.type,diagram,S.k,tau};
   auto it=records.find(key);
   if(it!=records.end()){
      bool matched=false;
      for(auto&r:it->second)if(S.fits(r)){
         r.seen=true;matched=true;
      }
      if(matched){++found;return;}
   }
   std::fprintf(stderr,"uncovered t=%d diagram=%d k=%d tau=%d\n",F.type,diagram,S.k,tau);
   for(int j=0;j<n-S.k;j++){
     auto [a,b,c]=S.links[j];
     std::fprintf(stderr,"  mask %d - mask %d = %d\n",a,b,c);
   }
   std::fflush(stderr);std::exit(4);
 }
 void search(const State&S){
   ++visited;
   Sig key{};
   int off=0,m=N+1;Term chosen[N],work[N];
   for(int j=0;j<Q.count;j++){
      auto&g=Q.g[j];
      int count=combine(S,g.mask,g.len,work,key.data()+off);
      off+=g.len;
      if(count==1)return;
      if(count&&count<m){
         m=count;std::copy(work,work+m,chosen);
      }
   }
   if(m>N){
     if(required>=0&&S.k!=n-required)return;
     if(!shortcut(S))terminal(S);
     return;
   }
   if(m>2){
      if(shortcut(S))return;
      // The full partition into equal free directions, together with
      // all fixed relative heights, recovers every generating equality.
      if(!cache.insert(key).second)return;
      maxcache=std::max(maxcache,int(cache.size()));assert(maxcache<400000);
   }
   for(int a=0;a<m;a++)for(int b=0;b<a;b++){
      State V=S;
      if(V.intersect(chosen[a].mask,chosen[b].mask,chosen[b].adjust-chosen[a].adjust))
        search(V);
   }
 }
};
void verify(const Family&f,const Part&q,int tau,int required){
 ++initial;
 Check c(f,q,tau,required);c.search(State{});
}
}
