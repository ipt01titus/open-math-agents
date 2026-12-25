#define LATE_OMITTED
#include "alert3.hpp"
// If the invader remains on a forgotten square, allow arbitrary
// unobserved white placements (under the pre-promotion material ledger).
using namespace Reserves;
int main(int argc,char**argv){
 if(argc!=2)return 2;
 init();int t=atoi(argv[1]);
 if(t<16||t>=32)return 2;
 Home b(start);
 for(M m:vector<M>{{1,18,N,N},{11,19,P,P},{2,20,B,B}}){
    if(!b.safe()||b.at(m.a)!=m.t||!(b.quiet(m.a)&bit(m.b)))return 1;
    b=b.go(m.a,m.b);
 }
 if(!b.safe()||b.at(t)>=0||t==21)return 1;
 core&=~bit(t);
 if(!(b.quiet(6)&bit(21)))return 1;
 auto a=b.go(6,21);
 if(!(a.quiet(3)&bit(11))||!a.go(3,11).safe())return 1;
 White z;z.quota=3;
 if(!z.phase(a,5)||core!=(half^bit(t)))return 1;
 cout<<t<<" Nf6, Qd7 on wait, PASS"<<endl;
}
