// After the standard setup and a first incursion by the White queen.
// Recapture the queen. All five further landings are unrestricted.
#include "queen.hpp"
using namespace Reserves;
int main(int argc,char**argv){
 if(argc!=3)return 2;
 init();
 int phase=atoi(argv[1]),group=atoi(argv[2]);
 if((phase!=0&&phase!=1)||group<1||group>11)return 2;
 Home b(start);
 for(auto [i,t]:vector<pair<int,int>>{{1,18},{11,19},{2,20},{6,21},{3,11}}){
   if(!b.safe()||b.at(i)<0||!(b.quiet(i)&bit(t)))return 1;
   b=b.go(i,t);
 }
 if(phase){
   if(!b.safe()||!(b.quiet(0)&bit(2)))return 1;
   b=b.go(0,2);
 }
 if(!b.safe())return 1;
 auto prove=[&](int t,int from){
   if(!(b.from(t)&bit(from))||b.at(t)==K)return false;
   bool possible=false;
   White{}.inbound(b,t,[&](const White&w,int,bool){possible|=w.a[0].k==Q;return true;});
   if(!possible)return false;
   White w=White{}.add(Foe(t,Q),true).drop(0);
   if(w.s!=supply-64||!w.hold(b.go(from,t),5)||core!=half)return false;
   auto name=[](int t){return string(1,'a'+t%8)+char('8'-t/8);};
   cout<<(phase?"c8":"a8")<<" Q"<<(b.at(t)<0?"":"x")<<name(t)<<" "
       <<name(from)<<"x"<<name(t)<<", all five more landings, PASS"<<endl;
   return true;
 };
 if(group==1)return !prove(20,13);
 if(group==2)return !(prove(19,10)&&prove(21,12)&&prove(15,7));
 if(group==3)return !(prove(14,5)&&prove(22,15));
 if(group==5)return !(prove(31,21)&&prove(23,14));
 if(group==6)return !(prove(27,21)&&prove(28,18));
 if(group==7)return !(prove(29,20)&&prove(26,19));
 if(group==8)return !prove(16,9);
 if(group==9)return !prove(24,18);
 if(group==10)return !prove(17,10);
 if(group==11)return phase?!prove(8,18):2;
 if(phase)return !prove(18,9);
 return !prove(8,0);
}
