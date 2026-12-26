#include "phase16.hpp"
using namespace B7Event;
const vector<M> plan{{1,18,N,N},{11,19,P,P},{2,20,B,B},{6,21,N,N}};
long firsts[6]{};
struct Group { Home b; White w; long count=0; };
map<array<int,4>,Group> groups;
White value(const Board&p,int n){
 White z;z.quota=n;z.s=0;U o=p.side[1];
 while(o){
  int i=pop(o),k=0;while(!(bit(i)&p.pc[k]))++k;
  if(i<32)z=z.add(Foe(i,k),false);else z.s+=unit(Foe(i,k));
 }
 return z;
}
Board reply(const Board&p,M m){
 if(!p.each<0>(0,[&](M x){return x.a==m.a&&x.b==m.b&&x.t==m.t&&x.u==m.u;}))abort();
 auto b=p.moved(0,m);if(b.checked(0)||b.ep>=0)abort();return b;
}
int kind,turn,moveTo;
M black;
void walk(const Board&p,int j=0){
 p.each<0>(1,[&](M m){
  if(j<turn-1&&m.b<32)return false;
  if(j==turn-1&&(m.b!=9||m.t!=kind))return false;
  auto q=p.moved(1,m);if(q.checked(1))return false;
  if(j<turn-1){walk(reply(q,plan[j]),j+1);return false;}
  if(!(p.side[0]&bit(m.b))||m.u!=m.t)abort();++firsts[kind];
  q=reply(q,black);
  auto w=value(q,3);if(w.n!=1||w.a[0].t!=9||w.a[0].k!=kind)abort();
  q.each<0>(1,[&](M x){
   auto v=q.moved(1,x);
   if(v.checked(1)||x.u!=x.t)return false;
   int n=3-!!(q.side[0]&bit(x.b)),d=5-(x.b<32);
   if(n<0||x.b<32&&x.t==P&&x.b<8)abort();
   auto z=value(v,n);
   int op=x.b<32?(x.a==9?1:2):x.a==9?3:0;
   array<int,4> k{op,op==1||op==2?x.b:op==3?x.a:-1,op==0?-1:x.t,n};
   Home h(v);
   auto &g=groups[k];
   if(!g.count){g.b=h;g.w=z;}else if(!(g.b==h)||g.w.o!=z.o||g.w.s!=z.s||g.w.n!=z.n||g.w.quota!=z.quota)abort();
   ++g.count;return false;
  });
  return false;
 });
}
int main(int argc,char**argv){
 if(argc!=5)return 2;
 init();turn=atoi(argv[1]);kind=atoi(argv[2]);moveTo=atoi(argv[3]);
 Watch::effort=atoll(argv[4]);
 if(turn!=5||kind!=R&&kind!=Q)return 2;
 black=moveTo==11?M{3,11,Q,Q}:M{0,moveTo,R,R};
 walk(start);
 cout<<"first "<<turn<<" "<<kind<<" "<<moveTo<<" "<<firsts[kind]<<endl;
 int n=0,passed=0;long cnt=0,good=0;
 for(auto&[key,g]:groups){
  auto[op,t,k,c]=key;
  int d=5-(op==1||op==2);
  bool ok=Watch::generic(g.b,g.w,d);
  cout<<"group "<<op<<" "<<t<<" "<<k<<" "<<c<<" "<<g.count<<" "<<(ok?"PASS":"OPEN")<<" cuts "<<Watch::cuts<<" @"<<clock()*1e-6<<endl;
  ++n;passed+=ok;cnt+=g.count;if(ok)good+=g.count;
 }
 cout<<"result "<<firsts[kind]<<" "<<n<<" "<<passed<<" "<<cnt<<" "<<good<<endl;
 return n!=passed;
}
