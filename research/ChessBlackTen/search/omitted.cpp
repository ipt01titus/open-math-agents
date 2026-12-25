// No earlier promotion. On the first quiet white arrival the occupied
// field becomes exterior. The rest of the upper half is Black's core.
// Return to the other rook phase, except on h5 where ...g6 goes first.
#define LATE_OMITTED
#include "arrive.hpp"
using namespace Arrive;
int main(int argc,char**argv){
 if(argc!=2)return 2;
 init();
 Home b=setup(0), c=setup(1);
 int t=atoi(argv[1]);
 {
   if(t<16||t>=32||b.at(t)>=0||c.at(t)>=0)return 2;
   core&=~bit(t);

 }
 if(t==31){
   if(!(b.quiet(14)&bit(22))||!(c.quiet(14)&bit(22)))return 1;
   b=b.go(14,22);c=c.go(14,22);
 }
 if(!(b.quiet(0)&bit(2))||!(c.quiet(2)&1)||!(b.go(0,2)==c)||!(c.go(2,0)==b))return 1;
 White z;
 for(auto& q:{b,c}){
   if(!z.phase(q,5))return 1;
   cout<<"Core "<<core<<", R"<<(q.at(0)==R?"a8":"c8")<<(t==31?", G6 remaining 5/3, PASS":", remaining 5/3, PASS")<<endl;
 }
 return 0;
}
