#define PARTITION22_LIBRARY
#include "../../ChessBlackTwentyTwo/search/partition22.cpp"
// Finite, exhaustive observation refinement at a Black decision.
// For a material-limited unknown class, try every allowed lower square
// for one actual piece, plus the case that NO such piece remains.
// This is an overapproximation, never a claim of reachability.
long long splitCalls=0,splitLimit=1000,leaves=0;
int maxRefine=1;
int splitclass(const White&z,const Watch::Outside&v){
 int s=z.s-v.stock();
 for(int k:{4,1,2,3,0}){
   int u=k==4?64:k==1?4:k==2?16:k==3?32:1;
   if(Watch::count(s,u))return k;
 }return -1;
}
int kindof(int k){return k==0?N:k==1?R:k==4?Q:B;}
U possibilities(const Watch::Outside&v,int k){
 U u=~core&~v.occupied()&~v.deny[k];
 if(k==2||k==3){U z=u;while(z){int t=pop(z);if(color(t)!=k-2)u&=~bit(t);}}
 return u;
}
bool basic23(const Home&b,const White&z,const Watch::Outside&v,int d,int extra){
 if(!d)return Watch::lives(b,z,v);
 if(Watch::reply(b,z,v,d,2,true))return true;
 if(extra>=0){capped=false;phaseCalls=0;return pairReply(b,z,v,d,extra);}
 return false;
}
bool refine(const Home&b,const White&z,const Watch::Outside&v,int d,int extra,int depth){
 if(++splitCalls>splitLimit)return false;
 if(basic23(b,z,v,d,extra)){++leaves;return true;}
 if(!depth)return false;
 int k=splitclass(z,v);if(k<0)return false;U opts=possibilities(v,k);
 // There may be fewer pieces than the upper stock bound. Handle zero
 // remaining pieces of this class without asserting they must exist.
 auto none=v;none.deny[k]|=~core;
 if(!refine(b,z,none,d,extra,depth-1))return false;
 while(opts){int t=pop(opts);
  auto q=v.add({t,kindof(k)});
  if(!refine(b,z,q,d,extra,depth-1)){
    cout<<"split-open "<<k<<" "<<t<<" d "<<d<<" q "<<z.quota<<" depth "<<depth<<endl;return false;
  }
 }
 return true;
}
State tradeRoot(int mode){
 State s=event(R,1,1,R);
 if(!take_or_move(s,11,3))abort();
 if(mode==0&&!take_or_move(s,3,1))abort();
 if(mode==2&&!take_or_move(s,20,11))abort();
 return s;
}
int main(int argc,char**argv){
 if(argc!=9)return 2;init();int mode=atoi(argv[1]),r=atoi(argv[2]),q=atoi(argv[3]),target=atoi(argv[4]),kind=atoi(argv[5]);Watch::effort=atoll(argv[6]);int tier=atoi(argv[7]),depth=atoi(argv[8]);phaseLimit=3000;
 State s=tradeRoot(mode);Watch::Outside obs;
 obs=obs.add({49,P}).add({32,B});if(r>=0)obs=obs.add({r,R});if(q>=0)obs=obs.add({q,Q});
 if(!Watch::valid(s.w,obs))return 3;
 // Prove the generic next reply after ANY unchanged-core lower move
 // in the trade phase. No assumptions about the relocated pieces.
 if(mode==0&&target<0){State end=s;
  if(!take_or_move(end,1,3))return 3;
  long long e=Watch::effort;Watch::effort=max(e,20000000LL);
  bool ok=Watch::limited([&](){return end.w.keep(end.b,end.d);});Watch::effort=e;
  cout<<"handoff "<<(ok?"PASS":"OPEN")<<" cuts "<<Watch::cuts<<endl;
  if(!ok)return 1;
 }
 if(!Watch::safe(s.b,s.w,obs)){cout<<"unsafe-phase\n";return 1;}
 int total=0,bad=0,srcs=0;
 all_events(s,[&](int a,int j,int t,int k,bool prom,const State&node){
   if(!a||target>=0&&(t!=target||k!=kind))return;
   ++total;
   if(prom){++bad;return;}
   if(node.d>0&&Watch::generic(node.b,node.w,node.d))return;
   auto cs=cases_for(s,obs,a,j,t,k,node);
   for(auto &c:cs){
    ++srcs;splitCalls=leaves=0;capped=false;phaseCalls=0;
    bool ok=refine(node.b,node.w,c.obs,node.d,tier,depth);
    cout<<"event "<<a<<" "<<j<<" "<<t<<" "<<k<<" source "<<c.source<<" "<<(ok?"PASS":"OPEN")<<" refinements "<<splitCalls<<" leaves "<<leaves<<" cuts "<<Watch::cuts<<" @ "<<clock()*1e-6<<endl;
    if(!ok){++bad;break;}
   }
 },false);
 cout<<"result "<<mode<<" "<<r<<" "<<q<<" "<<target<<" "<<kind<<" "<<(bad?"OPEN":"PASS")<<" events "<<total<<" bad "<<bad<<" sources "<<srcs<<endl;
 return !!bad;
}
