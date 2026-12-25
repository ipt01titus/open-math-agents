#pragma once
// Local ledger after the exact opening. No promotions have occurred.
// Concrete continuations use only upper-half Black moves with no EP.
#include "arrive.hpp"
namespace Exact{
using Reserves::White;
long steps=0;
White white(const Board&p,int n){
 White z; z.quota=n; z.s=0;
 U o=p.side[1];
 while(o){
   int i=pop(o),k=0;
   while(!(bit(i)&p.pc[k]))k++;
   Foe a(i,k);
   if(i<32)z=z.add(a,false);
   else z.s+=Reserves::unit(a);
 }
 return z;
}
bool trial(const Board&p,int d,int n,int left);
bool search(const Board&p,int d,int n,int left){
 ++steps;
 if(!d)return !p.checked(0)||p.each<0>(0,[&](M r){return !p.moved(0,r).checked(0);});
 auto w=white(p,n);
 auto b=Home(p);
 if(w.n<=2&&w.answer(b,d,true))return true;
 if(w.n==3){
   for(int i=0;i<3;i++)if(w.forget(i,[&](const White&z){return z.answer(b,d,true);}))return true;
   if(w.captures(b,[&](const Home&c,const White&z){
     for(int i=0;i<2;++i)if(z.forget(i,[&](const White&u){return u.keep(c,d);}))return true;
     return false;
   }))return true;
 }
 if(!left)return false;
 for(int pass=0;pass<2;pass++)if(p.each<0>(0,[&](M m){
    if(pass!=!(p.side[1]&bit(m.b)))return false;
    if(m.b>=32)return false;
    auto q=p.moved(0,m);
    if(q.ep>=0||q.checked(0))return false;
    if(!(bit(m.b)&p.side[1])&&m.t!=K&&m.a!=2&&m.a!=6&&m.a!=14&&m.a!=3)return false;
    return trial(q,d,n,left-1);
 }))return true;
 return false;
}
bool trial(const Board&p,int d,int n,int left){
 for(int i=1;i>=0;i--){
  if(p.each<0>(1,[&](M m){
    if((m.b<32)!=i)return false;
    auto q=p.moved(1,m);
    if(q.checked(1))return false;
    int a=!!(p.side[0]&bit(m.b));
    if(a>n)return false;
    if(m.u!=m.t)return true;
    bool bad=!search(q,d-i,n-a,left);
    if(bad&&left>0&&steps<5000)cerr<<"fail "<<left<<" "<<m.a<<"->"<<m.b<<" "<<steps<<endl;
    return bad;
  }))return false;
 }
 return true;
}
}
