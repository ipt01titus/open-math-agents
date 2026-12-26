#define LATE_OMITTED
#include "arrive3w.hpp"
using namespace Arrive;
// An actual terminal local shell visited during exactf6 4 1 1.
// No assertion that this relaxed shell is a reachable full chess position.
int main(){
 init();
 Home b; U pcs[]{2672384,262144,32,136,0,8192};
 b.o=0;for(int i=0;i<6;i++)b.o|=(b.pc[i]=pcs[i]);
 White z;z.s=52;z=z.add({12,R},false);
 bool old=z.safe(b)||z.captures(b,[&](const Home&v,const White&w){return w.safe(v);})
          ||waits(b,z.o,[&](const Home&v){return z.safe(v);})||z.bishopEscape(b);
 if(old||!z.coverEscape(b)||!z.lives(b)||core!=half)return 1;
 cout<<"core "<<core<<", s "<<z.s<<", n "<<z.n<<", old-flags false, coverEscape PASS"<<endl;
}
