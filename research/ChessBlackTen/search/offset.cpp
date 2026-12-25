#define LATE_OMITTED
#include "alert3.hpp"
// If the invader remains on a forgotten square, allow arbitrary
// unobserved white placements (under the pre-promotion material ledger).
using namespace Reserves;
int main(int argc,char**argv){
 if(argc<3)return 2;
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

 // At this point no White piece is recorded in core. Its only possible
 // change is an entrance. A target sent to exact4.cpp must be listed
 // explicitly and must be checked on the actual board, not the reduced one.
 if(!z.safe(a))return 1;
 U pending=core&~a.pc[K];
 cout<<t<<" separate";
 for(int i=2;i<argc;++i){
   int u=atoi(argv[i]);
   if(u<0||u>=32||!(pending&bit(u)))return 2;
   pending^=bit(u);
   cout<<" "<<u;
 }
 cout<<endl;
 while(pending){
   int s=(pending&bit(20))?Known::hot(pending,bit(20)):Known::hot(pending,Known::priority(a));
   if(!(ext(s,a.o)&~core))continue;
   if(Extend::block(a,5,3,s))continue;
   cerr<<"target "<<s<<" @"<<(double)clock()/CLOCKS_PER_SEC<<endl;
   if(!z.inbound(a,s,[&](White x,int u,bool prom){
     if(prom||u!=s)return false;
     x.quota=3-!!(a.o&bit(u));
     return x.answer(a.remove(u),4);
   })){cerr<<"gap "<<s<<endl;return 1;}
 }
 if(core!=(half^bit(t)))return 1;
 cout<<t<<" Nf6, Qd7 on wait, PASS"<<endl;
}
