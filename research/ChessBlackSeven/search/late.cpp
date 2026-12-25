// Late first entries with a8 or c8 rook. Test each independently.
#include "cover.hpp"
using namespace Reserves;
int main(int argc,char**argv){
 if(argc!=2)return 2;
 init();
 Home b(start);
 for(auto [i,t]:vector<pair<int,int>>{{1,18},{11,19},{2,20},{6,21},{3,11}}){
   if(!b.safe()||b.at(i)<0||!(b.quiet(i)&bit(t)))return 1;
   b=b.go(i,t);
 }
 string test=argv[1];
 if(test!="a8R"&&test!="c8R"&&test!="c8N")return 2;
 int firstKind=test=="c8N"?N:R;
 if(test[0]=='c'){
   if(!b.safe()||!(b.quiet(0)&bit(2)))return 1;
   b=b.go(0,2);
 }
 if(!b.safe()||b.at(20)!=B||!(b.from(20)&bit(13))||b.at(13)!=P)return 1;
 Home after=b.go(13,20);
 auto w=White{}.add(Foe(20,firstKind),true).drop(0);
 if(!w.hold(after,4)||core!=half)return 1;
 cout<<test<<" fxe6. All four remaining landings, PASS"<<endl;
}
