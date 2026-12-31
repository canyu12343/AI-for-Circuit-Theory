// Two extra quartic lists in catalogue.md. Group identical four-term
// membership queries across rows. Every hit is attributed back to the row.
#ifdef NDEBUG
#error Assertions must remain enabled
#endif
#define main first_example_main
#include "four_verify.cpp"
#undef main

namespace catalogue {
void initialize(int which,int k){
 G.clear();R.clear();P.clear();
 for(int i=0;i<K;i++)G.push_back(power<U>(2,i));
 assert(G[61]==M-1&&power<U>(2,K)==1);
 U y=power<U>(2,k),a,b,c;
 if(which==2){
   a=sub(1,mul(2,y));b=add(7,mul(2,y));c=add(11,mul(2,y));
   target=mul(sub(3,mul(2,y)),sub(mul(c,c),mul(mul(4,y),mul(a,a))));
 }else{
   assert(which==3);
   a=add(1,mul(4,y));b=add(4,mul(15,y));c=add(4,mul(11,y));
   target=mul(sub(1,mul(3,y)),sub(mul(a,a),mul(y,mul(c,c))));
 }
 labels={1,a,b,c};assert(target);
 R.push_back(0);
 for(U v:labels)for(U z:G)R.push_back(mul(v,z));
 uniq(R);
 for(U x:R)for(U z:R)P.push_back(add(x,z));
 uniq(P);
 std::printf("\nexample %d k=%d T=%llu singles=%zu pairs=%zu ",which,k,(unsigned long long)target,R.size(),P.size());
 prepare();make_trip();
}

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
    for(auto&z:pending)keys.push_back(z.first);
    sums.prepare(std::move(keys));
    for(U q:p0)for(U p:P){
       U z=canonical(add(q,p));
       if(sums.has(z)){
         const auto& rows=pending.at(z);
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

int run(int which,int n){
 assert((which==2||which==3)&&(n==4||n==5));
 std::set<int> needed;
 for(int i=1;i<=(n==5?51:14);i++)needed.insert(i);
 for(int k:std::array<int,3>{n==5?11:12,n==5?17:14,n==5?19:20}){
   initialize(which,k);
   std::set<int> next;
   for(int i:needed){
      auto&s=n==5?cases5[i-1]:cases4[i-1];assert(s.index==i&&s.n==n);
      std::printf("\nrow %d.%d",n,i);std::fflush(stdout);
      if(check(s)){next.insert(i);std::printf(" residue hit");}
   }
   finish(next);
   std::printf("\nremaining formulas %zu",next.size());
   for(int i:next)std::printf(" %d",i);
   std::puts("");std::fflush(stdout);
   if(next.empty())return 0;
   needed.swap(next);
 }
 return 1;
}
}
int main(int argc,char**argv){
 if(argc!=3)return 2;
 return catalogue::run(std::atoi(argv[1]),std::atoi(argv[2]));
}
