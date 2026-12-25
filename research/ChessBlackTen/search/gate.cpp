#define LATE_OMITTED
#include "alert3.hpp"
// Quiet first arrival on turn five. Take it immediately and prove every
// changed placement with 5/3. If White waits, ...Qd7 reaches the late
// capture proof at the identical black placement with a full reserve.
using namespace Reserves;
int main(int argc,char**argv){
 if(argc!=2)return 2;
 init();int t=atoi(argv[1]);
 if(t!=17&&t!=22)return 2;
 int i=t==17?10:15;
 Home b(start);
 for(M m:vector<M>{{1,18,N,N},{11,19,P,P},{2,20,B,B},{6,21,N,N}}){
    if(!b.safe()||b.at(m.a)!=m.t||!(b.quiet(m.a)&bit(m.b)))return 1;
    b=b.go(m.a,m.b);
 }
 if(!b.safe()||b.at(t)>=0||b.at(i)!=P||!(b.from(t)&bit(i)))return 1;
 int count=0;
 if(!inbound(b,{},t,[&](Foe w){++count;return w.k!=K;}))return 1;
 Home a=b.go(i,t);
 if(!(a.quiet(3)&bit(11))||!(b.go(3,11).go(i,t)==a.go(3,11)))return 1;
 White z;z.quota=3;
 if(count!=4||!z.phase(a,5)||core!=half)return 1;
 cout<<t<<" "<<i<<" "<<count<<" Qd7 on wait, PASS"<<endl;
}
