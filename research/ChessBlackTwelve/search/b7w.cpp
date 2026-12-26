#define LATE_OMITTED
#include "arrive3w.hpp"
using namespace Arrive;
int main(int argc,char**argv){
 if(argc!=2)return 2;
 init();int k=atoi(argv[1]);if(k!=Q&&k!=R)return 2;
 Home a=setup(0),b=setup(1);
 if(a.at(9)!=P||b.at(9)!=P)return 2;
 a=a.remove(9);b=b.remove(9);
 if(!(a.quiet(0,bit(9))&bit(1))||!(b.quiet(2,bit(9))&bit(1)))return 2;
 a=a.go(0,1);b=b.go(2,1);if(!(a==b))return 2;
 White z=White{}.add({9,k},true);z.quota=3;
 bool ok=z.hold(a,5);
 if(core!=half)abort();
 cout<<"b7 "<<k<<" Rb8 5/3 "<<(ok?"PASS":"OPEN")<<endl;
 return !ok;
}
