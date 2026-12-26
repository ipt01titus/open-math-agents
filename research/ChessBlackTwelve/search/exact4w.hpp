#pragma once
#include "arrive3w.hpp"
namespace Exact{
using namespace Reserves;
White white(const Board&p,int n){
 White z;z.quota=n;z.s=0;
 U o=p.side[1];
 while(o){
   int i=pop(o),k=0;
   while(!(bit(i)&p.pc[k]))++k;
   Foe a(i,k);
   if(i<32)z=z.add(a,false);else z.s+=Reserves::unit(a);
 }
 return z;
}
using Full=array<U,12>;
Full key(const Board&p,int d,int n,int left){
 Full a{p.side[0],p.side[1]};copy(p.pc,p.pc+6,a.begin()+2);
 a[8]=p.ep+1;a[9]=p.rights;a[10]=d;a[11]=5*left+n;
 return a;
}
struct FH{size_t operator()(const Full&a)const{
 U h=0x9e3779b97f4a7c15ull;for(U u:a)h=(h^u)*0xbf58476d1ce4e5b9ull;return h^(h>>32);
}};
struct Item{Full k;bool v;};
vector<Item> memo(1<<18);
long steps=0;
bool trial(const Board&p,int d,int n,int left);
bool search(const Board&p,int d,int n,int left){
 ++steps;
 if(!d)return !p.checked(0)||p.each<0>(0,[&](M r){return !p.moved(0,r).checked(0);});
 auto k0=key(p,d,n,left);auto& hit=memo[FH{}(k0)&(memo.size()-1)];
 if(hit.k==k0)return hit.v;
 bool ok=[&](){
   auto w=white(p,n);auto b=Home(p);
   if(w.answer(b,d,true))return true;
   if(!left)return false;
   for(int pass=0;pass<2;pass++)if(p.each<0>(0,[&](M m){
     if(pass!=!(p.side[1]&bit(m.b))||m.b>=32)return false;
     auto q=p.moved(0,m);
     if(q.ep>=0||q.checked(0))return false;
     if(!(bit(m.b)&p.side[1])&&m.t!=K&&m.a!=2&&m.a!=6&&m.a!=14&&m.a!=3&&m.a!=11&&m.a!=19)return false;
     return trial(q,d,n,left-1);
   }))return true;
   return false;
 }();
 if(core!=half)abort();hit={k0,ok};return ok;
}
bool trial(const Board&p,int d,int n,int left){
 if((p.side[0]&~half)||p.ep>=0||d<1||d>5||n<0||n>4)abort();
 for(int i=1;i>=0;i--){
  if(p.each<0>(1,[&](M m){
    if((m.b<32)!=i)return false;
    auto q=p.moved(1,m);
    if(q.checked(1))return false;
    int a=!!(p.side[0]&bit(m.b));
    if(a>n)return false;
    if(m.u!=m.t)return true;
    return !search(q,d-i,n-a,left);
  }))return false;
 }
 return true;
}
}
