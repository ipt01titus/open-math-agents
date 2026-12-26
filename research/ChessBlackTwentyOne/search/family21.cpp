#define main previous_main
#include "../../ChessBlackTwenty/search/adaptive_pair20.cpp"
#undef main

// Coinduction over QUEEN SQUARES as well as over two Black phases.
// Each node has fixed observed Ba4, Rb3, Pb2, and one observed queen.
// All charged moves, departures and nonqueen observed changes must
// have independent (non-family) certificates. Only unchanged waits
// and queen-only lower moves may use a family edge. A failed
// alternative rolls back its entire provisional family component.
State rootState;
Home phases[2];
int fromSq,toSq;
set<pair<int,int>> visiting,failed;
vector<pair<int,int>> trail;
long long phaseBudget=80;
Watch::Outside obs_at(int q) {
 return Watch::Outside{}.add({49,P}).add({41,R}).add({32,B}).add({q,Q});
}
bool prove(int ph,int q);
void rollback(size_t n) {
 while(trail.size()>n){visiting.erase(trail.back());trail.pop_back();}
}
bool outside_exit(int ph,int q) {
 const auto v=obs_at(q);const auto& b=phases[ph];
 if(visiting.count({1-ph,q}))return true;
 // Independent escape or the fixed reversible shuttle.
 if(Watch::reply(b,rootState.w,v,rootState.d,watchDepth,true)) {
   cout<<"independent-wait "<<ph<<" "<<q<<endl;return true;
 }
 return prove(1-ph,q);
}
bool prove(int ph,int q) {
 auto k=make_pair(ph,q);
 if(visiting.count(k))return true;
 if(failed.count(k)||capped||phaseBudget<=0)return false;
 --phaseBudget;
 auto v=obs_at(q);
 auto& b=phases[ph];auto z=rootState.w;int d=rootState.d;
 if(!Watch::safe(b,z,v)){failed.insert(k);return false;}
 // Reversible move is between core squares and globally pseudo-legal.
 int f=ph?toSq:fromSq,t=ph?fromSq:toSq;
 if(!(b.quiet(f,z.o)&bit(t))||!(b.go(f,t)==phases[1-ph]))return false;
 size_t n=trail.size();
 visiting.insert(k);trail.push_back(k);
 cout<<"family-phase "<<ph<<" "<<q<<endl;
 bool ok=true;int charged=0,other=0,queen=0;
 State s{b,z,d,v};
 all_events(s,[&](int a,int j,int u,int k,bool prom,const State&node){
   if(!ok||a==0)return;
   ++charged;
   if(prom){
     if(!node.d)ok=Watch::lives(node.b,node.w,v);
     else ok=node.w.captures(node.b,[&](const Home&c,const White&w){
       U old=core;core&=~w.o;
       bool y=Watch::limited([&](){return Extend::hold(c,node.d,node.w.quota);});
       core=old;return y;
     });return;
   }
   if(node.d>0&&Watch::generic(node.b,node.w,node.d))return;
   for(auto &c:cases_for(s,v,a,j,u,k,node))if(!child(node.b,node.w,c.obs,node.d,d,initialTier)){
     cout<<"local-open "<<ph<<" "<<q<<" "<<a<<" "<<j<<" "<<u<<" "<<k<<" "<<c.source<<endl;ok=false;break;
   }
 },false);
 // Changed nonqueen observations exit the family; exact observed queen
 // currently has no lower captures of Black men because all are in core.
 if(ok)for(int i=0;i<v.n&&ok;i++){
   if(v.a[i].k==Q)continue;
   U opts=Watch::lower_waits(v.a[i],Watch::observed(b,z,v));
   while(opts){
     int t=pop(opts);++other;
     if(!child(b,z,v.move(i,t).clear_deny(),d,d,initialTier)){
       cout<<"other-open "<<ph<<" "<<q<<" "<<v.a[i].t<<" "<<t<<endl;ok=false;break;
     }
   }
 }
 if(ok){
   // Try the return phase first for unchanged waits (avoids a new search
   // just to prove the immediate reversal of a previously checked node).
   ok=visiting.count({1-ph,q})||prove(1-ph,q);
   if(!ok)ok=Watch::reply(b,z,v,d,watchDepth,true);
   if(!ok)cout<<"same-open "<<ph<<" "<<q<<endl;
 }
 if(ok){
   U opts=Watch::lower_waits(Foe(q,Q),Watch::observed(b,z,v));
   while(opts){
     int t=pop(opts);++queen;
     if(!outside_exit(ph,t)){cout<<"queen-open "<<ph<<" "<<q<<" "<<t<<endl;ok=false;break;}
   }
 }
 if(!ok){rollback(n);failed.insert(k);}
 cout<<"family-local "<<ph<<" "<<q<<" "<<(ok?"PASS":"OPEN")<<" events "<<charged<<" other "<<other<<" queen "<<queen
   <<" phases "<<visiting.size()<<" calls "<<phaseCalls<<" @ "<<clock()*1e-6<<endl;
 return ok;
}
int main(int argc,char**argv){
 if(argc!=9)return 2;
 init();int q=atoi(argv[1]),f0=atoi(argv[2]),t0=atoi(argv[3]);fromSq=atoi(argv[4]);toSq=atoi(argv[5]);Watch::effort=atoll(argv[6]);initialTier=atoi(argv[7]);phaseLimit=atoll(argv[8]);
 rootState=event(R,1,1,R);if(!take_or_move(rootState,18,3))abort();
 if(f0>=0){
   if(!take_or_move(rootState,f0,t0))return 3;
 }
 auto &s=rootState;phases[0]=s.b;
 if(!(s.b.quiet(fromSq,s.w.o)&bit(toSq))||s.b.at(fromSq)==P)return 3;
 phases[1]=s.b.go(fromSq,toSq);
 if(!(phases[1].quiet(toSq,s.w.o)&bit(fromSq))||!(phases[1].go(toSq,fromSq)==s.b))return 3;
 cout<<"family-root "<<q<<" "<<f0<<" "<<t0<<" shuttle "<<fromSq<<" "<<toSq<<endl;
 bool ok=prove(0,q);
 cout<<"result "<<(ok?"PASS":"OPEN")<<" family "<<visiting.size()<<" calls "<<phaseCalls<<" cap "<<capped<<" cuts "<<Watch::cuts<<" @ "<<clock()*1e-6<<endl;
 if(ok)for(auto [p,t]:visiting)cout<<"member "<<p<<" "<<t<<endl;
 return !ok;
}
