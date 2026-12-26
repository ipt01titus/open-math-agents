#include "phase19.hpp"
using namespace B7Event;
int main(int argc,char**argv){
 if(argc<3||argc%2!=1)return 2;init();int dep=atoi(argv[1]);Watch::effort=atoll(argv[2]);
 State s=event(R,1,1,R);if(!take_or_move(s,11,2))abort();
 // Optional root of the Rxc8 refinement; mode 2 lets White wait
 // once with unchanged core before the actual Kxc8 capture.
 int mode=getenv("MODE")?atoi(getenv("MODE")):0;
 if(mode==1||mode==2){
   State v;bool hit=false;
   all_events(s,[&](int a,int j,int t,int k,bool prom,const State&x){if(a==1&&j==0&&t==2&&k==R&&!prom){v=x;hit=true;}});
   if(!hit)abort();s=v;if(!take_or_move(s,4,11))abort();
   if(mode==2&&!take_or_move(s,11,2))abort();
 }else if(mode>=3&&mode<=6){
   int type=mode==3||mode==5?B:Q;
   State v;bool hit=false;
   all_events(s,[&](int a,int j,int t,int k,bool prom,const State&x){if(a==2&&t==18&&k==type&&!prom){v=x;hit=true;}});
   if(!hit)abort();s=v;if(mode<=4?!take_or_move(s,4,3):!take_or_move(s,21,11))abort();
 }
 int id,op,j,t,k,n,e;
 while(cin>>id>>op>>j>>t>>k>>n>>e){
  State v;bool hit=false;
  all_events(s,[&](int a,int b,int target,int kind,bool prom,const State&x){if(a==op&&b==j&&target==t&&kind==k&&!prom){v=x;hit=true;}});
  if(!hit)abort();
  Watch::Outside known;
  for(int z=0;z<n;++z){int i,f;cin>>i>>f;known=known.add(Foe(i,f));}
  for(int z=0;z<e;++z){int i;cin>>i;for(int f:{N,B,R,Q})known=known.forbid(f,i);}
  if(!Watch::valid(v.w,known))abort();bool ok=false;int f=-1,to=-1;auto c0=Watch::cuts;Watch::mem.clear();
  if(argc==3){ok=Watch::reply(v.b,v.w,known,v.d,dep,false);if(ok){f=Watch::rootFrom;to=Watch::rootTo;}}
  else for(int i=3;i<argc;i+=2){f=atoi(argv[i]);to=atoi(argv[i+1]);State z=v;
    if(f<0||f>=32||to<0||to>=32||z.b.at(f)<0)continue;
    int j=0;while(j<z.w.n&&z.w.a[j].t!=to)++j;
    if(j<z.w.n){if(z.w.a[j].k==K||!(z.b.from(to,z.w.o)&bit(f)))continue;z.w=z.w.drop(j);}
    else if(!(z.b.quiet(f,z.w.o)&bit(to)))continue;
    if(Watch::phase(z.b.go(f,to),z.w,known,z.d,dep-1)){ok=true;break;}
  }
  cout<<"direct "<<id<<" "<<op<<" "<<j<<" "<<t<<" "<<k<<" "<<v.d<<" "<<v.w.quota<<" "<<(ok?"PASS":"OPEN")<<" "<<(ok?f:-1)<<" "<<(ok?to:-1)<<" cuts "<<Watch::cuts-c0<<" @"<<clock()*1e-6<<endl;
 }
}
