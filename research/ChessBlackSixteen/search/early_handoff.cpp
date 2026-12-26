#include "phase16.hpp"
using namespace B7Event;
int main(int argc,char**argv){
 if(argc!=4)return 2;
 init();int first=atoi(argv[1]),mode=atoi(argv[2]);Watch::effort=atoll(argv[3]);
 if(first!=Q&&first!=R||mode<0||mode>2)return 2;
 State s=root(first);
 s.b=s.b.go(11,3); // fifth White turn: Black queen still on d8
 if(mode==0){
   if(!take_or_move(s,1,9))abort(); // a White wait with original first attacker b7
 }else if(mode==1){
   s.w=s.w.drop(0,true);
   if(!take_or_move(s,1,17))abort(); // first attacker retreated
 }else{
   bool seen=false;State u;
   all_events(s,[&](int a,int j,int t,int k,bool prom,const State& v){
     if(a==1&&j==0&&t==1&&k==first&&!prom){u=v;seen=true;}
   });
   if(!seen)abort();
   s=u;
   if(!take_or_move(s,3,1))abort();
 }
 if(s.w.n!=0||!s.w.safe(s.b))abort();
 // For modes 0 and 1, an unchanged core can be handed to the
 // previous complete waiting tables by Qd8-d7.
 if(mode<2){State v=s;if(!take_or_move(v,3,11))abort();}
 cout<<"handoff "<<first<<" "<<mode<<" "<<s.d<<" "<<s.w.quota<<" "<<s.w.s<<endl;
 int n=0,gap=0;all_events(s,[&](int a,int j,int t,int k,bool p,const State& v){
   if(p)abort();
   if(a==0&&mode<2){cout<<"wait REF"<<endl;return;}
   auto old=Watch::cuts;bool ok=Watch::generic(v.b,v.w,v.d);
   cout<<"next "<<a<<" "<<j<<" "<<t<<" "<<k<<" "<<v.d<<" "<<v.w.quota<<" "<<(ok?"PASS":"OPEN")<<" "<<Watch::cuts-old<<endl;
   ++n;gap+=!ok;
 });
 cout<<"phase "<<n<<" "<<gap<<" cuts "<<Watch::cuts<<" @"<<clock()*1e-6<<endl;
 return gap!=0;
}
