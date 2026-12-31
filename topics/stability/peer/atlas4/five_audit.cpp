// Cross-check the arithmetic and exercise all thirteen rows with witnesses.
// This file is optional. It does not repeat the full negative search.
#define main five_field_full_enumeration
#include "five_field.cpp"
#undef main

static U state=1234567;
U next_word(){
    state=state*6364136223846793005ULL+1442695040888963407ULL;
    return state^(state>>32);
}
F random_field(){
    U a=next_word()&all;
    return F{a,next_word()&all&~a}.canonical();
}
void emit(F a){std::printf(" %llu %llu",(unsigned long long)a.a,(unsigned long long)a.b);}
int main(){
    init(17);
    for(int i=0;i<100;i++){
        F a=random_field(),b=random_field(),c=random_field();
        if(a.empty())a=one;
        std::printf("arithmetic");
        emit(a);emit(b);emit(c);emit(a+b);emit(a*b);emit(inverse(a));emit(a*b+c);
        std::puts("");
    }
    for(int i=1;i<=13;i++){
        for(int rep=0;rep<3;rep++){
            F a=G[next_word()%G.size()], b=G[next_word()%G.size()], c=G[next_word()%G.size()];
            Config t=coefficients(i,a,b,c);
            std::printf("formula %d",i);
            emit(a);emit(b);emit(c);emit(t.c);emit(t.d);emit(t.e);std::puts("");
            F x=R[next_word()%R.size()], y=R[next_word()%R.size()];
            F z=R[next_word()%R.size()], w=R[next_word()%R.size()];
            target=t.c*(x+y)+t.d*z+t.e*w;
            if(!target.empty())assert(possible(t));
        }
    }
    std::puts("Positive tests passed.");
    return 0;
}
