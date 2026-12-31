// Reuse the topology verifier of four.md. Only the initial labels change.
#ifdef NDEBUG
#error Assertions must remain enabled
#endif
#define main original_example_main
#include "four_verify.cpp"
#undef main

void init_quartic(int k){
 G.clear();R.clear();P.clear();
 for(int i=0;i<K;i++)G.push_back(power<U>(2,i));
 assert(G[61]==M-1 && power<U>(2,K)==1);
 U y=power<U>(2,k);
 U h=sub(1,mul(2,y)),j=add(15,mul(2,y)),c=add(11,mul(2,y));
 U r=sub(3,mul(2,y));
 target=mul(r,sub(mul(c,c),mul(mul(4,y),mul(h,h))));
 assert(target);
 labels={1,h,j,c};
 R.push_back(0);
 for(U z:labels)for(U m:G)R.push_back(mul(z,m));
 uniq(R);
 for(U x:R)for(U v:R)P.push_back(add(x,v));
 uniq(P);
 std::printf("k=%d T=%llu R=%zu P=%zu ",k,(unsigned long long)target,R.size(),P.size());
 std::fflush(stdout);
}
int main(int argc,char**argv){
 if(argc!=3)return 2;
 int k=std::atoi(argv[1]),n=std::atoi(argv[2]);
 assert((n==5&&k==11)||(n==4&&k==12));
 init_quartic(k);prepare();make_trip();int ok=0;
 if(n==5){for(auto&s:cases5)ok+=examine(s);}
 else {for(auto&s:cases4)ok+=examine(s);}
 std::printf("\nPassed %d classes.\n",ok);
 return ok?1:0;
}
