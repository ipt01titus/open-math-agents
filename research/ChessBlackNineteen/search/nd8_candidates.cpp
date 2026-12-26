#include "phase19.hpp"
using namespace B7Event;
int main(int argc,char**argv){
 // q, event code, source, black from/to, effort, watch depth
 if(argc!=11)return 2;init();int q=atoi(argv[1]),op=atoi(argv[2]),j=atoi(argv[3]),t=atoi(argv[4]),k=atoi(argv[5]),src=atoi(argv[6]),f=atoi(argv[7]),to=atoi(argv[8]);Watch::effort=atoll(argv[9]);int dep=atoi(argv[10]);
 State s=event(R,1,1,R);if(!take_or_move(s,18,3))abort();
 Watch::Outside obs=Watch::Outside{}.add({49,P}).add({41,R}).add({32,B}).add({q,Q});
 for(int c:{N,R,B,Q})obs=obs.forbid(c,33);
 bool seen=false; State v;all_events(s,[&](int a,int h,int u,int x,bool promo,const State&w){if(!promo&&a==op&&h==j&&u==t&&x==k){seen=true;v=w;}});
 if(!seen)return 2;
 if(op==0){obs=obs.clear_deny();}else if(op==2){for(int i=0;i<obs.n;i++)if(obs.a[i].t==src){obs=obs.remove(i);break;}for(int c:{N,R,B,Q})obs=obs.forbid(c,src);}
 // all candidate captures and internal quiet moves, source/dest fixed
 bool legal=false,ok=false;
 auto respond=[&](const Home&b,const White&w){
  int from=fst(v.b.o&~b.o),dest=fst(b.o&~v.b.o);
  if(dest>=64){U changed=0;for(int z=0;z<6;z++)changed|=b.pc[z]^v.b.pc[z];dest=fst(changed&b.o);}
  if(from!=f||dest!=to)return false;
  legal=Watch::safe(b,w,obs);
  if(legal){cout<<"candidate "<<f<<" "<<to<<" legal "<<legal<<endl;ok=Watch::phase(b,w,obs,v.d,dep);}
  return true;
 };
 v.w.captures(v.b,respond);
 if(!legal)waits(v.b,v.w.o,[&](const Home&b){return respond(b,v.w);});
 cout<<"result "<<q<<" "<<op<<" "<<j<<" "<<t<<" "<<k<<" "<<src<<" "<<f<<" "<<to<<" "<<(ok?"PASS":legal?"OPEN":"NOTSAFE")<<" cuts "<<Watch::cuts<<" @"<<clock()*1e-6<<endl;
 return !ok;
}
