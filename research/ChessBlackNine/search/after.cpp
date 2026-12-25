#include "weight.hpp"
// All possible first landings after at least three Black moves.
int main(){
 init();
 Home b(start);
 int stage=0;
 for(M m:vector<M>{{1,18,N,N},{11,19,P,P},{2,20,B,B},{6,21,N,N},{3,11,Q,Q},{0,2,R,R}}){
   if(!b.safe()||b.at(m.a)!=m.t||!(b.quiet(m.a)&bit(m.b)))return 1;
   auto prior=b;
   b=b.go(m.a,m.b);
   if(!b.safe())return 1;
   if(++stage<3)continue;
   if(stage==6&&(!(b.quiet(2)&bit(0))||!(b.go(2,0)==prior)))return 1;
   int count[4]={};
   for(int t=0;t<32;t++){
     if(b.at(t)==K)continue;
     if(!inbound(b,{},t,[&](Foe){
        ++count[b.at(t)<0 ? 3 : Band::price(t)];
        return !!(ext(t,b.o)&~core);
     }))return 1;
     if(!Band::block(b,6,2,t)||core!=0xffffffff)return 1;
   }
   if(count[0]+count[1]+count[2]+count[3]!=(stage==3?90:84))return 1;
   cout<<"After Black turn "<<stage<<", quiet "<<count[3]<<", capture counts by cost 0/1/2: "
       <<count[0]<<"/"<<count[1]<<"/"<<count[2]<<", PASS"<<endl;
 }
}
