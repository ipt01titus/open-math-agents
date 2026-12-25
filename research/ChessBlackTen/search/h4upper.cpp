#define LATE_OMITTED
#include "arrive.hpp"
using namespace Arrive;
// 4.h5 Nf6 and White immediately changes the upper half.
// Ignore the original h5 square. All changes to the given targets
// count as exterior arrivals. h4wait.cpp gives the exact target set.
int main(int argc,char**argv){
 init();Home b=setup(0).go(11,3);
 core&=~bit(31);White z;
 if(!z.safe(b))return 1;
 int fails=0;
 for(int j=1;j<argc;j++){
   int t=atoi(argv[j]);
   if(t<8||t>=31||b.at(t)==K)return 2;
   cerr<<"target "<<t<<" @"<<(double)clock()/CLOCKS_PER_SEC<<endl;
   bool ok=Extend::block(b,5,3,t)||z.inbound(b,t,[&](White x,int i,bool promotion){
      if(promotion||i!=t)return false;
      x.quota-=!!(bit(t)&b.o);
      return x.answer(b.remove(t),4);
   });
   if(!ok){++fails;cerr<<"failed "<<t<<endl;}
   if(core!=(half^bit(31)))return 1;
   cout<<"4.h5 Nf6, immediate target "<<t<<(ok?" PASS":" OPEN")<<endl;
 }
 return fails>0;
}
