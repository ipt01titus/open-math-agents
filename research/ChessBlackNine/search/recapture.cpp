#include "inventory.hpp"
// Exact follow-up after a capture of the first White invader on turn 3.
// If the invader moved inside Black's half on turn 3, it has spent TWO
// landings. The restarts below use the surviving material on the board.
namespace Regain{
using Reserves::White;
int source,goal,kind;
long paths=0,steps=0;
vector<M> plan{{1,18,N,N},{11,19,P,P}};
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
 if(!left)return false;
 return p.each<0>(0,[&](M m){
    if(m.b>=32)return false;
    auto q=p.moved(0,m);
    if(q.ep>=0||q.checked(0))return false;
    if(!(bit(m.b)&p.side[1])&&m.t!=K&&m.a!=2&&m.a!=6&&m.a!=14&&m.a!=3)return false;
    return trial(q,d,n,left-1);
 });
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
    return !search(q,d-i,n-a,left);
  }))return false;
 }
 return true;
}
void scan(const Board&p,int j=0){
 p.each<0>(1,[&](M m){
   auto q=p.moved(1,m);
   if(q.checked(1))return false;
   if(j==0&&m.b<32)abort();
   if(j==1){
     if(source==-1?m.b<32:(m.b!=source||m.u!=kind))return false;
     if(p.side[0]&bit(m.b))abort();
   }
   if(j==2){
     if(m.b!=goal||m.u!=kind||(source>=0&&m.a!=source))return false;
     ++paths;
   }
   if(j>=3&&m.b<32){
     if(!search(q,(source<0?4:3),2-(goal==13)-!!(p.side[0]&bit(m.b)),kind==B?2:1)){
       cerr<<"gap "<<j<<" "<<m.b<<" "<<m.u<<" "<<steps<<endl;exit(1);
     }
     return false;
   }
   M z=plan.at(j);
   if(!q.each<0>(0,[&](M x){return x.a==z.a&&x.b==z.b&&x.t==z.t&&x.u==z.u;}))abort();
   q=q.moved(0,z);
   if(q.checked(0)||q.ep>=0)abort();
   if(j<4)scan(q,j+1);
   else if(!white(q,2-(goal==13)).hold(Home(q),source<0?5:4)){
     cerr<<"wait failure"<<endl;exit(1);
   }
   return false;
 });
}
int run(string label){
 init();
 if(label=="Qf7"||label=="Bf7"||label=="Qh5f7"){
   kind=label[0]=='B'?B:Q;source=label.size()==3?-1:31;goal=13;
   plan.insert(plan.end(),{{4,13,K,K},{13,4,K,K},{2,20,B,B}});
 }else if(label=="Ne5d7"){
   source=28;kind=N;goal=11;
   plan.insert(plan.end(),{{2,11,B,B},{6,21,N,N},{11,20,B,B}});
 }else if(label=="Ne5g6"||label=="Pg5g6"){
   source=label[0]=='P'?30:28;kind=label[0]=='P'?P:N;goal=22;
   plan.insert(plan.end(),{{15,22,P,P},{2,20,B,B},{6,21,N,N}});
 }else return 2;
 scan(start);
 if(!paths||core!=0xffffffff)return 1;
 cout<<label<<" "<<paths<<" "<<steps<<" PASS"<<endl;
 return 0;
}
}
int main(int argc,char**argv){if(argc!=2)return 2;return Regain::run(argv[1]);}
