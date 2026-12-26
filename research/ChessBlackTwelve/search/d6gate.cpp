#define LATE_OMITTED
#include "arrivef.hpp"
using namespace Arrive;
// If d6 is the first capture before ...Qd7, Qxd6 can be played
// immediately. Once ...Nf6 has been played, this is literally the
// certified late Qxd6 position, so completing ...Qd7 is unnecessary.
// For the bishop case that late certificate needs a different shuttle;
// only the piece types certified in both phases are enabled here.
int main(int argc,char**argv){
 if(argc!=3)return 2;
 init();int stage=atoi(argv[1]),k=atoi(argv[2]);
 if(stage<2||stage>4||k<N||k>Q||k==B)return 2;
 vector<M> plan{{1,18,N,N},{11,19,P,P},{2,20,B,B},{6,21,N,N}};
 Home b(start);
 for(int j=0;j<stage;++j){auto m=plan[j];if(b.at(m.a)!=m.t||!b.safe()||!(b.quiet(m.a)&bit(m.b)))return 2;b=b.go(m.a,m.b);}
 if(b.at(19)!=P||b.at(3)!=Q||!(b.from(19)&bit(3)))return 2;
 b=b.go(3,19);
 White z;z.quota=3;z.s-=unit(Foe(19,k));
 for(int j=stage;j<4;++j){
   bool ok=z.phase(b,5);
   cout<<"stage "<<stage<<" "<<k<<" "<<j<<" "<<(ok?"PASS":"OPEN")<<endl;
   if(!ok)return 1;
   auto m=plan[j];
   if(b.at(m.a)!=m.t||!(b.quiet(m.a)&bit(m.b)))return 2;
   b=b.go(m.a,m.b);
 }
 if(!(b==setup(0).go(11,19))||!z.safe(b)||core!=half)return 2;
 cout<<"stage "<<stage<<" "<<k<<" final REF"<<endl;
 return 0;
}
