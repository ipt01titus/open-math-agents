#include "phase16.hpp"
using namespace B7Event;
int main(int argc,char**argv){
 if(argc!=3)return 2;
 init();int m=atoi(argv[1]);Watch::effort=atoll(argv[2]);
 if(m<0||m>4)return 2;
 State s=root(R);
 if(!take_or_move(s,4,3))abort(); // Kd8 while the attacker is still on b7
 auto ev=[&](int op,int j,int t,int k){
   State v=s;bool seen=false;
   all_events(s,[&](int a,int b,int c,int d,bool p,const State& u){
     if(!p&&a==op&&b==j&&c==t&&d==k){v=u;seen=true;}
   });
   if(!seen)abort();s=v;
 };
 switch(m){
 case 0:ev(1,0,1,R);if(!take_or_move(s,18,1))abort();break;
 case 1:if(!take_or_move(s,1,9))abort();break;
 case 2:ev(3,0,9,R);if(!take_or_move(s,1,17))abort();break;
 case 3:ev(2,-1,18,N);if(!take_or_move(s,11,18))abort();break;
 case 4:ev(2,-1,20,N);if(!take_or_move(s,13,20))abort();break;
 }
 bool ref=m==1||m==2;
 if(ref){State v=s;if(!take_or_move(v,3,4))abort();}
 cout<<"kingphase "<<m<<" "<<s.d<<" "<<s.w.quota<<" "<<s.w.s<<endl;
 int n=0,gap=0;all_events(s,[&](int a,int j,int t,int k,bool prom,const State& v){
   if(prom)abort();if(ref&&a==0){cout<<"wait REF"<<endl;return;}
   long before=Watch::cuts;bool ok=Watch::generic(v.b,v.w,v.d);
   cout<<"next "<<a<<" "<<j<<" "<<t<<" "<<k<<" "<<v.d<<" "<<v.w.quota<<" "<<(ok?"PASS":"OPEN")<<" "<<Watch::cuts-before<<endl;
   ++n;gap+=!ok;
 });
 cout<<"phase "<<n<<" "<<gap<<" cuts "<<Watch::cuts<<" @"<<clock()*1e-6<<endl;
 return gap!=0;
}
