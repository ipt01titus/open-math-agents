#include "arrive.hpp"
using namespace Arrive;
int main(int argc,char**argv){
 if(argc!=2)return 2;
 init();
 string target=argv[1];
 if(target=="e6")return !take(20,13,4);
 if(target=="f6")return !take(21,12,4);
 if(target!="b7")return 2;
 // Both rooks can move to b8 immediately, with identical result.
 Home b=setup(0),c=setup(1);
 int mask=types(b,9);
 if(mask!=((1<<Q)|(1<<R))||types(c,9)!=mask||b.at(9)!=P||c.at(9)!=P)return 1;
 b=b.remove(9);c=c.remove(9);
 if(!(b.quiet(0,bit(9))&bit(1))||!(c.quiet(2,bit(9))&bit(1)))return 1;
 b=b.go(0,1);c=c.go(2,1);
 if(!(b==c))return 1;
 for(int k:{Q,R}){
  auto w=White{}.add(Foe(9,k),true); w.quota=2;
  if(!w.hold(b,5)||core!=half)return 1;
  cout<<"First "<<"PNBRQK"[k]<<"xb7 Rb8, both phases, remaining 5/2, PASS"<<endl;
 }
}
