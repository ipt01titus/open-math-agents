// The last of the five landings may capture unconditionally.
#include "strong.hpp"
int main(){
 init();
 core=0xffffffff;
 Home b(start);
 for(auto [i,j]:vector<pair<int,int>>{{1,18},{11,19},{2,20},{6,21},{3,11}}){
   assert(b.safe() && b.at(i)>=0 && (b.quiet(i)&bit(j)));
   b=b.go(i,j); assert(b.safe());
 }
 Home c=b.go(0,2);
 assert((b.quiet(0)&bit(2))&&(c.quiet(2)&bit(0))&&c.go(2,0)==b);
 for(const Home &v : {b,c}){
   assert(one(v));
   U u=core&~v.pc[K];
   int count=0;
   while(u){
     int t=pop(u);
     if(!(ext(t,v.o)&~core))continue;
     if(!Strong::block(v,5,2,t))return 1;
     ++count;
   }
   cout<<"Rook "<<(v.o&1?"a8":"c8")<<", targets "<<count
       <<", five landings with at most two captures in the first four, PASS"<<endl;
 }
}
