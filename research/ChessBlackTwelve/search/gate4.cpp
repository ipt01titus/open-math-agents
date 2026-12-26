#define LATE_OMITTED
#include "arrivef.hpp"
using namespace Arrive;
// On the first landing after Black's stage moves, recapture. Subsequent
// attacks on a changed core are all covered by phase. On the first
// unchanged move play the next fixed development step.
int main(int argc,char**argv){
 if(argc!=5)return 2;
 init();int stage=atoi(argv[1]),t=atoi(argv[2]),i=atoi(argv[3]),k=atoi(argv[4]);
 if(stage<2||stage>4||t<0||t>=32||i<0||i>=32||k< -1||k>Q)return 2;
 vector<M> plan{{1,18,N,N},{11,19,P,P},{2,20,B,B},{6,21,N,N},{3,11,Q,Q}};
 Home b(start);
 for(int j=0;j<stage;++j){
   auto m=plan[j];if(b.at(m.a)!=m.t||!b.safe()||!(b.quiet(m.a)&bit(m.b)))return 2;
   b=b.go(m.a,m.b);
 }
 if(!(b.from(t)&bit(i))||b.at(t)==K||b.at(t)<0)return 2;
 White z;z.quota=3;
 if(k>=0)z.s-=unit(Foe(t,k));
 b=b.go(i,t);
 for(int j=stage;j<5;++j){
   if(!z.safe(b))return 2;
   cerr<<"stage "<<j<<" @"<<clock()*1e-6<<endl;
   bool ok=z.phase(b,5);
   cout<<stage<<" "<<t<<" "<<i<<" "<<k<<" "<<j<<" "<<(ok?"PASS":"OPEN")<<endl;
   if(!ok)return 1;
   auto m=plan[j];
   if(b.at(m.a)!=m.t||!(b.quiet(m.a)&bit(m.b)))return 2;
   b=b.go(m.a,m.b);
 }
 // Final geometry is exactly that of direct.cpp with Ra8 followed by
 // the reversible a8-c8 shuttle. Check both again or use the known proof.
 for(int p=0;p<2;++p){
   if(!z.safe(b))return 2;
   bool ok=z.phase(b,5);
   cout<<stage<<" "<<t<<" "<<i<<" "<<k<<" "<<(5+p)<<" "<<(ok?"PASS":"OPEN")<<endl;
   if(!ok)return 1;
   if(!p){
     if(b.at(0)!=R||!(b.quiet(0)&bit(2))||!(b.go(0,2).quiet(2)&bit(0)))return 2;
     b=b.go(0,2);
   }
 }
 return core!=half;
}
