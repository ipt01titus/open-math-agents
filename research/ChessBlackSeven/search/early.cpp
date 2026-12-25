#include "cover.hpp"
using namespace Reserves;
vector<M> plan{{1,18,N,N},{11,19,P,P},{2,20,B,B},{6,21,N,N}};
int goal;long firsts=0,seconds=0,transfers=0;
Board play(const Board&p,M m){
 if(!p.each<0>(0,[&](M r){
   return m.a==r.a&&m.b==r.b&&m.t==r.t&&m.u==r.u;
 }))abort();
 Board q=p.moved(0,m);
 if(q.checked(0)||q.ep>=0)abort();
 return q;
}
White remaining(){return White{}.add(Foe(20,R),true).drop(0);}
bool localSecond(const Board&p,M m){
 auto w=remaining().add(Foe(m.b,m.u),true);
 assert(w.o==(p.side[1]&half));
 static unordered_map<Key,bool,H> proofs;
 Key k{Home(p),core,w.key(3,false)};
 auto it=proofs.find(k);
 if(it==proofs.end())it=proofs.emplace(k,w.answer(Home(p),3)).first;
 return it->second;
}
bool local(const Board&p,int d){
 White w;
 w.s=0;
 U u=p.side[1];
 while(u){
  int t=pop(u),k=0;
  while(!(bit(t)&p.pc[k]))k++;
  if(t<32)w=w.add(Foe(t,k),false);
  else w.s+=unit(Foe(t,k));
 }
 return w.answer(Home(p),d);
}
// If the uniform transfer fails on h4-h5, try ...g6, check
// one more White move explicitly and hand over to the local proof.
long fallback=0;
bool direct(const Board&p,M m){
 if(m.a!=39||m.b!=31||m.t!=P)return false;
 auto r=play(p,{14,22,P,P});
 ++fallback;
 return !r.each<0>(1,[&](M x){
   auto q=r.moved(1,x);
   if(q.checked(1))return false;
   return !local(q,x.b<32?2:3);
 });
}
bool after(const Board&p,int j){
 if(p.side[1]&half)abort();
 if(j==6-goal){
  ++transfers;
  return remaining().hold(Home(p),4);
 }
 return !p.each<0>(1,[&](M m){
  auto q=p.moved(1,m);
  if(q.checked(1))return false;
  if(m.b<32){
    ++seconds;
    if(localSecond(q,m)||direct(q,m))return false;
    cerr<<"second "<<m.uci()<<endl;
    return true;
  }
  return !after(play(q,j==0?M{3,11,Q,Q}:M{6,21,N,N}),j+1);
 });
}
bool early(const Board&p,int turn){
 return !p.each<0>(1,[&](M m){
  auto q=p.moved(1,m);
  if(q.checked(1))return false;
  if(turn<goal){
   if(m.b<32)return false;
   return !early(play(q,plan.at(turn-1)),turn+1);
  }
  if(m.b!=20||m.t!=R)return false;
  if(!(p.side[0]&bit(m.b)))abort();
  ++firsts;
  return !after(play(q,{13,20,P,P}),0);
 });
}
int main(int argc,char**argv){
 if(argc!=2)return 2;
 init();goal=atoi(argv[1]);
 if(goal!=4&&goal!=5)return 2;
 if(!early(start,1)||core!=half||firsts!=(goal==4?2:119))return 1;
 cout<<goal<<" Rxe6 fxe6. First "<<firsts<<", second "<<seconds<<", transfers "<<transfers<<", fallback "<<fallback<<", PASS"<<endl;
}
