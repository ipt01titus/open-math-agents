#include "strip.hpp"
using namespace Strip;
vector<M> plan{{1,18,N,N},{11,19,P,P},{2,20,B,B}};
long count1[32]={},count2[32]={};
void test(Board p,int j=0,int t=-1){
 p.each<0>(1,[&](M m){
  if(j<3&&m.b<32)return false;
  if(j==3&&m.b!=14&&m.b!=19)return false;
  if(j==4&&(m.b!=13||m.t!=Q))return false;
  auto q=p.moved(1,m);if(q.checked(1))return false;
  if(j==4){count2[t]++;return false;}
  if(j==3)count1[m.b]++;
  M x=j==3?(m.b==14?M{5,14,B,B}:M{3,19,Q,Q}):plan[j];
  if(!q.each<0>(0,[&](M y){return x.a==y.a&&x.b==y.b&&x.t==y.t&&x.u==y.u;}))abort();
  auto r=q.moved(0,x);
  if(r.checked(0)||r.ep>=0)abort();
  test(r,j+1,m.b);return false;
 });
}
bool jumpout(const Home&b,vector<pair<int,int>> steps,int original,int j=0){
 if(!b.safe())return false;
 if(j==(int)steps.size())return Strip::hold(b,5,1);
 auto [i,t]=steps.at(j);
 if(!(b.o&bit(i))||!(b.quiet(i)&bit(t)))return false;
 if(!jumpout(b.go(i,t),steps,original,j+1))return false;
 U u=core&~b.pc[K];
 bool ok=true;
 while(u){
   int t=pop(u);
   if(Strip::block(b,5,1,t))continue;
   if(!inbound(b,{},t,[&](Foe x){
     bool cap=bit(t)&b.o;
     if(j==0&&(original==14||original==19)&&t==13&&x.k==Q)return true;
     if(!Strip::respond(b.remove(t),x,{},4,1-cap)){
       cerr<<"gap "<<j<<" "<<t<<" "<<x.k<<" "<<clock()*1./CLOCKS_PER_SEC<<endl;ok=false;
     }
     return true;
   }))abort();
 }
 return ok;
}

int main(){
 init();core=0xffffffff;
 test(start);
 if(count1[14]!=233||count1[19]!=308||count2[14]||count2[19])return 1;
 cout<<"Fourth turn captures on g7 and d6, immediate Qxf7 continuations 0, PASS"<<endl;
 Home b(start);
 for(M m:plan){
   if(!b.safe() || b.at(m.a)!=m.t || !(b.quiet(m.a)&bit(m.b)))return 1;
   b=b.go(m.a,m.b);
 }
 if(!b.safe() || b.at(6)!=N || !(b.quiet(6)&bit(21)))return 1;
 for(int stage:{3,4}){
   if(stage==4)b=b.go(6,21);
   if(!b.safe())return 1;
   U u=core&~b.pc[K]&b.o;
   while(u){
     int t=pop(u);
     if(!(ext(t,b.o)&~core))continue;
     if(t==20 || (stage==3&&(t==9||t==13||t==18)))continue;
     if(t==14 || (stage==3&&(t==12||t==19))){
       int i=t==14?5:3;
       if(!(b.from(t)&bit(i))||(king[t]&~core))return 1;
       vector<pair<int,int>> steps;
       if(stage==3)steps.push_back({6,21});
       if(t!=19)steps.push_back({t==12?12:3,11});
       if(!jumpout(b.go(i,t),steps,stage==3?t:-1))return 1;
     }else if(!Strip::block(b,6,2,t))return 1;
     cout<<"Turn "<<stage+1<<", capture on "<<char('a'+t%8)<<char('8'-t/8)<<", PASS"<<endl;
   }
 }
}
