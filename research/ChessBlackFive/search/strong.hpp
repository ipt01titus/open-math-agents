#include "adv.hpp"
namespace Strong {
bool check(const Home&b,int d,int n){
 if(!one(b))return false;
 return Known::remember(b,30000+50*n+d,[&](){
  U targets=core&~b.pc[K],preferred=Known::priority(b);
  while(targets)if(!Adv::block(b,d,n,Known::hot(targets,preferred)))return false;
  return true;
 });
}
bool win(const Home&b,int d,int n){
 if(!b.safe())return false;
 if(Mix::win(b,d,n))return true;
 return Known::remember(b,30000+50*n+10+d,[&](){
   return check(b,d,n)&&Coverage::shuttle(b,0,[&](const Home&v){return check(v,d,n);});});
}
bool block(const Home&b,int d,int n,int t){
 if(Adv::block(b,d,n,t))return true;
 U cap=b.from(t);
 while(cap){
  int from=pop(cap);if(win(b.go(from,t),d-1,n-Mix::spend(b,t))){
   cerr<<"cap "<<from<<" to "<<t<<endl;return true;
  }
 }
 return false;
}
}
