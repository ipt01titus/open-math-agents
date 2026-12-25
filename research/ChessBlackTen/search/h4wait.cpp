#include "verifyt.hpp"
using namespace Arrive;
// 4.h5 Nf6 with no further landing on move five. If h5 is
// vacated, ...Qd7 reaches the empty late setup with a spare landing.
// If the intruder remains, ...Qd7 reaches the h5gate.cpp setup.
// Concretely verify this branch's own 6.Nxe6 and 6.Rxe6 exceptions.
vector<M> plan{{1,18,N,N},{11,19,P,P},{2,20,B,B},{6,21,N,N},{3,11,Q,Q}};
long first,exits,waitsCount,second[32],pairs[6];
Board play(const Board&p,M m){
 if(!p.each<0>(0,[&](M x){return x.a==m.a&&x.b==m.b&&x.t==m.t&&x.u==m.u;}))abort();
 auto q=p.moved(0,m);
 if(q.checked(0)||q.ep>=0)abort();
 return q;
}
void scan(const Board&p,int j=0){
 p.each<0>(1,[&](M m){
  if(j<3&&m.b<32)return false;
  auto q=p.moved(1,m);
  if(q.checked(1))return false;
  if(j<3)scan(play(q,plan.at(j)),j+1);
  else if(m.b==31){
   if(m.u==K)abort();
   ++first;
   auto v=play(q,plan.at(3));
   v.each<0>(1,[&](M z){
    auto r=v.moved(1,z);
    if(r.checked(1))return false;
    if(z.b<32){++second[z.b];return false;}
    auto u=play(r,plan.at(4));
    if(z.a==31){++exits;return false;}
    ++waitsCount;
    if(m.u!=B&&m.u!=Q)return false;
    u.each<0>(1,[&](M x){
      if(x.b!=20||(x.u!=N&&x.u!=R))return false;
      auto a=u.moved(1,x);
      if(a.checked(1))return false;
      ++pairs[m.u];
      auto h=play(a,{11,20,Q,Q});
      if(!Exact::trial(h,4,2,1))exit(1);
      return false;
    });
    return false;
   });
  }
  return false;
 });
}
int main(){
 init();scan(start);
 if(first!=3283||core!=half)return 1;
 cout<<"4.h5 Nf6 first "<<first<<", exits "<<exits<<", waits "<<waitsCount<<", exceptions "<<pairs[B]<<"+"<<pairs[Q]<<" Qxe6, PASS"<<endl;
 for(int i=0;i<32;i++)if(second[i])cout<<i<<" "<<second[i]<<endl;
}
