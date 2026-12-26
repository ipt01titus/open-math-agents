#include "phase17.hpp"
using namespace B7Event;
int main(int argc,char**argv){
 if(argc<3||argc%2!=1)return 2;init();int dep=atoi(argv[1]);Watch::effort=atoll(argv[2]);
 State s=event(R,1,1,R);if(!take_or_move(s,11,2)||!take_or_move(s,4,3))abort();
 int id,t,k,n,e;
 while(cin>>id>>t>>k>>n>>e){
  State v;bool hit=false;
  all_events(s,[&](int a,int j,int target,int kind,bool prom,const State&x){if(a==2&&target==t&&kind==k&&!prom){v=x;hit=true;}});
  if(!hit)abort();
  Watch::Outside known;
  for(int j=0;j<n;++j){int i,f;cin>>i>>f;known=known.add(Foe(i,f));}
  for(int j=0;j<e;++j){int i;cin>>i;for(int f:{N,B,R,Q})known=known.forbid(f,i);}
  if(!Watch::valid(v.w,known))abort();bool ok=false;int f=-1,to=-1;auto c0=Watch::cuts;
  if(argc==3){ok=Watch::reply(v.b,v.w,known,v.d,dep,false);if(ok){f=Watch::rootFrom;to=Watch::rootTo;}}
  else for(int i=3;i<argc;i+=2){f=atoi(argv[i]);to=atoi(argv[i+1]);State z=v;
    if(f<0||f>=32||to<0||to>=32||z.b.at(f)<0)continue;
    int j=0;while(j<z.w.n&&z.w.a[j].t!=to)++j;
    if(j<z.w.n){if(z.w.a[j].k==K||!(z.b.from(to,z.w.o)&bit(f)))continue;z.w=z.w.drop(j);}
    else if(!(z.b.quiet(f,z.w.o)&bit(to)))continue;
    if(Watch::phase(z.b.go(f,to),z.w,known,z.d,dep-1)){ok=true;break;}
  }
  cout<<"partition "<<id<<" "<<t<<" "<<k<<" "<<v.d<<" "<<v.w.quota<<" "<<(ok?"PASS":"OPEN")<<" "<<(ok?f:-1)<<" "<<(ok?to:-1)<<" cuts "<<Watch::cuts-c0<<" @"<<clock()*1e-6<<endl;
 }
}
