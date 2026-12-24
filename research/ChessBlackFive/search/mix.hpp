#include "fixed.hpp"
namespace Mix {
using Known::remember;
int mode=0;
bool spend(const Home&b,int t){
 if(mode==0)return b.o&bit(t);
 if(mode==1)return t<24;
 if(mode==2)return t<24&&(b.o&bit(t));
 if(mode==3)return (b.o&bit(t))||t<24;
 return false;
}
bool win(const Home&b,int d,int n);
bool block(const Home&b,int d,int n,int t){
 if(!(ext(t,b.o)&~core))return true;
 if(spend(b,t)&&--n<0)return d==2?inbound(b,{},t,[&](Foe w){return b.remove(t).lives(w);}):Known::block(b,d-1,t);
 if(d==2)return Known::block(b,2,t);
 U cap=b.from(t);
 while(cap)if(win(b.go(pop(cap),t),d-1,n))return true;
 auto v=b.remove(t);
 if(Fixed::forget(Foe(t,0),[&](){return waits(v,0,[&](const Home&q){return win(q,d-1,n);});}))return true;
 if(d==3)return inbound(b,{},t,[&](Foe w){
  return waits(v,w.where(),[&](const Home&q){return Known::retained(q,w);});});
 return false;
}
bool check(const Home&b,int d,int n){
 if(!one(b))return false;
 if(d==1)return true;
 return remember(b,20000+n*50+d,[&](){
  U targets=core&~b.pc[K],preferred=Known::priority(b);
  while(targets)if(!block(b,d,n,Known::hot(targets,preferred)))return false;
  return true;
 });
}
bool win(const Home&b,int d,int n){
 if(!b.safe())return false;
 if(d<=1||n>=d-1)return Known::keep(b,d);
 return remember(b,20000+n*50+10+d,[&](){
  return check(b,d,n)&&Coverage::shuttle(b,0,[&](const Home&v){return check(v,d,n);});
 });
}
}
