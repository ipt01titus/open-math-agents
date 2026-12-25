#include "ext.hpp"
// Fourth White turn, three quiet first targets. Develop the g8
// knight and account for the original White occupant.
int main(){
 init();
 Home b(start);
 for(M m:vector<M>{{1,18,N,N},{11,19,P,P},{2,20,B,B}}){
   if(!b.safe()||b.at(m.a)!=m.t||!(b.quiet(m.a)&bit(m.b)))return 1;
   b=b.go(m.a,m.b);
 }
 if(!b.safe()||b.at(6)!=N)return 1;
 for(int t:{16,26,28}){
   if(b.at(t)>=0)return 1;
   int count=0;
   if(!inbound(b,{},t,[&](Foe w){
     ++count;
     if(!(b.quiet(6,w.where())&bit(21)))return false;
     return Extend::afterMove(b.go(6,21),w,5,2);
   })||core!=0xffffffff)return 1;
   if(count!=(t==16?4:5))return 1;
   cout<<"Turn 4, "<<char('a'+t%8)<<char('8'-t/8)<<" Nf6, pairs "<<count<<", PASS"<<endl;
 }
}
