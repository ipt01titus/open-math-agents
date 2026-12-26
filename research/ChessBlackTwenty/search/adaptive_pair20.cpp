#include "phase19.hpp"
using namespace B7Event;

// Pair search is an AND/OR proof search with *explicit* two-phase
// coinduction for unchanged White exterior observations. All changed
// observations have independent continuations; recursively invoked
// pairs either decrease d, or spend a finite extra nesting allowance.
struct C{int source;Watch::Outside obs;};
Watch::Outside empty_at(Watch::Outside v,int k){for(int f:{N,B,R,Q})v=v.forbid(f,k);return v;}
int watchDepth=2,initialTier=0;
long long phaseCalls=0,phaseLimit=4000,pairCalls=0,certifiedPairs=0;
bool capped=false;
unordered_map<Watch::Key,bool,Watch::Hash> localCache,pairCache;
bool pairReply(const Home&b,const White&z,const Watch::Outside&v,int d,int extra);
vector<C> cases_for(const State&s,const Watch::Outside&known,int a,int j,int u,int k,const State&node){
 vector<C> cases;
 if(a==1)cases.push_back({-2,known});
 else if(a==3){
   Foe fo=s.w.a[j];U ex=fo.reach(Watch::observed(s.b,s.w,known))&~core&~known.occupied();
   while(ex){int p=pop(ex);cases.push_back({p,unit(fo)?known.add({p,k}):known.clear_deny()});}
 }else if(a==2){
   U occ=Watch::observed(s.b,s.w,known),out=~core&~known.occupied();
   U as=k==P?(s.b.o&bit(u)?pawn[0][u]:bit(u+8)):atk(k,u,occ);
   int stock=s.w.s-known.stock(),unit0=s.w.s-node.w.s;
   if(Watch::count(stock,unit0)){
     U src=as&out&known.allowed(k,u);
     while(src){int p=pop(src);if(k==P&&p>=56)continue;cases.push_back({p,empty_at(known,p)});}
   }
   for(int i=0;i<known.n;i++)if(Watch::observed_entry(known.a[i],u,k,occ,s.b))cases.push_back({known.a[i].t,empty_at(known.remove(i),known.a[i].t)});
 }
 return cases;
}

bool child(const Home&b,const White&z,const Watch::Outside&v,int d,int parent,int extra){
 if(capped)return false;
 if(!d)return Watch::lives(b,z,v);
 if(Watch::reply(b,z,v,d,watchDepth,true))return true;
 if(d<parent)return pairReply(b,z,v,d,extra);
 if(extra>0)return pairReply(b,z,v,d,extra-1);
 return false;
}
bool local(const Home&b,const White&z,const Watch::Outside&v,int d,int extra){
 if(capped||!Watch::safe(b,z,v))return false;
 auto key=Watch::key(b,z,d,v,extra+10);
 if(auto it=localCache.find(key);it!=localCache.end())return it->second;
 if(++phaseCalls>phaseLimit){capped=true;return false;}
 bool ok=true;
 State s{b,z,d,v};
 int events=0,changed=0;
 all_events(s,[&](int a,int j,int u,int k,bool prom,const State&node){
   if(!ok||a==0)return;
   ++events;
   if(prom){
     if(!node.d){ok=Watch::lives(node.b,node.w,v);return;}
     ok=node.w.captures(node.b,[&](const Home&c,const White&w){
       U old=core;core&=~w.o;
       bool y=Watch::limited([&](){return Extend::hold(c,node.d,node.w.quota);});
       core=old;return y;
     });return;
   }
   if(node.d>0&&Watch::generic(node.b,node.w,node.d))return;
   for(auto &c:cases_for(s,v,a,j,u,k,node))if(!child(node.b,node.w,c.obs,node.d,d,extra)){
     ok=false;break;
   }
 },false);
 if(ok){
   for(int i=0;i<v.n&&ok;i++){
     U opts=Watch::lower_waits(v.a[i],Watch::observed(b,z,v));
     while(opts){int t=pop(opts);++changed;
       if(!child(b,z,v.move(i,t).clear_deny(),d,d,extra)){ok=false;break;}
     }
   }
 }
 if(!capped)localCache.emplace(key,ok);
 return ok;
}
int witnessFrom=-1,witnessTo=-1,witnessShuttleFrom=-1,witnessShuttleTo=-1;
// Find a reversible pair from an already legal Black reply.
bool partner(const Home&b,const White&z,const Watch::Outside&v,int d,int extra){
 if(!local(b,z,v,d,extra))return false;
 U men=b.o&~b.pc[P];
 while(men){int f=pop(men);U qs=b.quiet(f,z.o);
   while(qs){
     int t=pop(qs);Home c=b.go(f,t);
     if(!(c.quiet(t,z.o)&bit(f))||!(c.go(t,f)==b))continue;
     if(local(c,z,v,d,extra)){
       witnessShuttleFrom=f;witnessShuttleTo=t;return true;
     }
   }
 }
 return false;
}
bool finishPhase(const Home&b,const White&z,const Watch::Outside&v,int d,int extra){
 if(!local(b,z,v,d,extra))return false;
 if(Watch::reply(b,z,v,d,watchDepth,true)){
   cout<<"finish independent-reply d "<<d<<" n "<<z.n<<endl;return true;
 }
 if(z.captures(b,[&](const Home&c,const White&w){
   if(partner(c,w,v,d,extra)||finishPhase(c,w,v,d,extra)){
     cout<<"finish one-way-capture "<<fst(b.o&~c.o)<<" "<<fst(c.o&~b.o)<<endl;return true;
   }return false;
 }))return true;
 return partner(b,z,v,d,extra);
}
bool pairReply(const Home&b,const White&z,const Watch::Outside&v,int d,int extra){
 // Both halves of ordinal (d,extra) descend under recursive attempts.
 if(capped||d<=0||z.n+d>6)return false;
 ++pairCalls;
 auto key=Watch::key(b,z,d,v,extra+20);
 if(auto it=pairCache.find(key);it!=pairCache.end())return it->second;
 auto vv=v.clear_deny();
 bool ok=false;
 auto accept=[&](const Home&c,const White&w){
   if(capped)return false;
   if(!partner(c,w,vv,d,extra))return false;
   ++certifiedPairs;
   witnessFrom=fst(b.o&~c.o);witnessTo=fst(c.o&~b.o);
   cout<<"certified-subpair d "<<d<<" q "<<w.quota<<" n "<<w.n<<" extra "<<extra<<" answer "<<witnessFrom<<" "<<witnessTo<<" shuttle "<<witnessShuttleFrom<<" "<<witnessShuttleTo<<" phasecalls "<<phaseCalls<<endl;
   return true;
 };
 // The new b7 subpair strategy, verified again locally rather
 // than treating a previous PASS string as evidence.
 if(d==3&&z.n==2&&z.a[0].t==1&&z.a[0].k==R&&b.at(21)==N){
   if(z.a[1].t==24&&z.a[1].k==B&&(b.quiet(21,z.o)&bit(27))){
     Home a=b.go(21,27);
     if(a.at(7)==R&&(a.quiet(7,z.o)&bit(6))){
       Home c=a.go(7,6);
       if((c.quiet(6,z.o)&bit(7))&&(c.go(6,7)==a)&&local(a,z,vv,d,extra)&&local(c,z,vv,d,extra))ok=true;
     }
   }else if(z.a[1].t==27&&z.a[1].k==N&&(b.from(27,z.o)&bit(21))){
     Home a=b.go(21,27);White w=z.drop(1);
     if((a.quiet(27,w.o)&bit(21))){
       Home c=a.go(27,21);
       if((c.quiet(21,w.o)&bit(27))&&(c.go(21,27)==a)&&local(a,w,vv,d,extra)&&local(c,w,vv,d,extra))ok=true;
     }
   }
   if(ok){++certifiedPairs;cout<<"b7-subpair d "<<d<<" "<<z.a[1].t<<" PASS phasecalls "<<phaseCalls<<endl;}
 }
 if(!ok&&!capped)ok=z.captures(b,accept);

 if(!ok&&!capped)ok=waits(b,z.o,[&](const Home&c){return accept(c,z);});
 if(!ok&&!capped&&core==half&&!(z.o&0xff000000ULL)){
   U p=b.pc[P]&0xff00;
   while(p){int f=pop(p);if(!((b.o|z.o)&(bit(f+8)|bit(f+16)))&&accept(b.go(f,f+16),z)){ok=true;break;}}
 }
 if(!capped)pairCache.emplace(key,ok);
 return ok;
}

// Driver: start from the suspected Ba5 pair, optionally at one of
// the two formerly failing White continuations. For complete root pair
// specify op=-1 to test both full phases, otherwise a specific event.
int main(int argc,char**argv){
 // q, Ba5 arrival source, phase number (0=Nd5,1=Nf6),
 // White op,j,target,kind, generic effort, nesting allowance, phase cap
 if(argc!=11)return 2;init();int q=atoi(argv[1]),src=atoi(argv[2]),ph=atoi(argv[3]),op=atoi(argv[4]),j0=atoi(argv[5]),t0=atoi(argv[6]),k0=atoi(argv[7]);
 Watch::effort=atoll(argv[8]);initialTier=atoi(argv[9]);phaseLimit=atoll(argv[10]);
 State s=event(R,1,1,R);if(!take_or_move(s,18,3))abort();
 Watch::Outside obs=Watch::Outside{}.add({49,P}).add({41,R}).add({32,B}).add({q,Q});
 if(op==-4||op==-5||op==-6||op==-7||op==-8){
   bool yes=false;
   cout<<"rootwait "<<q<<" mode "<<op<<" d "<<s.d<<" stock "<<s.w.s<<endl;
   if(op==-7){
     // Black can trade for the observed lower queen and conservatively
     // discard the exterior capturer. Forget all observed pawns, so
     // their possible lower captures of an omitted black man never
     // need to be modeled as relocation of a known figure.
     int target=q;int ix=0;while(ix<obs.n&&obs.a[ix].t!=target)ix++;
     if(ix==obs.n)return 3;
     U from=s.b.from(target,s.w.o|obs.occupied())&~s.b.pc[K];
     if(j0>=0)from&=bit(j0);
     while(from){int f=pop(from);Home b=s.b.remove(f);White w=s.w;w.s-=unit(obs.a[ix]);
       auto v=obs.remove(ix);
       for(int i=v.n-1;i>=0;i--)if(v.a[i].k==P)v=v.remove(i);
       if(finishPhase(b,w,v.clear_deny(),s.d,initialTier)){
         yes=true;cout<<"exterior-capture "<<f<<" "<<target<<" PASS"<<endl;break;
       }
     }
   }else if(op==-8){
     if(!(s.b.quiet(j0,s.w.o)&bit(t0)))return 3;
     yes=finishPhase(s.b.go(j0,t0),s.w,obs,s.d,initialTier);
     cout<<"one-way-root "<<j0<<" "<<t0<<" "<<(yes?"PASS":"OPEN")<<endl;
   }else if(op==-4){
     // Black answer Nd5, then try all reversibly connected partners.
     if(!(s.b.quiet(21,s.w.o)&bit(27)))return 3;
     Home b=s.b.go(21,27);
     yes=partner(b,s.w,obs,s.d,initialTier);
     cout<<"waitpair "<<(yes?"PASS":"OPEN")<<" shuttle "<<witnessShuttleFrom<<" "<<witnessShuttleTo<<endl;
   }else if(op==-6){
     yes=partner(s.b,s.w,obs,s.d,initialTier);
     cout<<"whole-root-pair "<<(yes?"PASS":"OPEN")<<" shuttle "<<witnessShuttleFrom<<" "<<witnessShuttleTo<<endl;
   }else{
     yes=true;int total=0,bad=0;
     for(int i=0;i<obs.n;i++){
       Foe f=obs.a[i]; U opts=Watch::lower_waits(f,Watch::observed(s.b,s.w,obs));
       while(opts){
         int t=pop(opts);auto v=obs.move(i,t).clear_deny();
         bool ok=child(s.b,s.w,v,s.d,s.d+1,initialTier);
         ++total;bad+=!ok;
         cout<<"root-changed "<<f.t<<" "<<f.k<<" "<<t<<" "<<(ok?"PASS":"OPEN")<<" phasecalls "<<phaseCalls<<" @"<<clock()*1e-6<<endl;
       }
     }
     yes=!bad;
     cout<<"root-changed-total "<<total<<" open "<<bad<<endl;
   }
   cout<<"result "<<(yes?"PASS":"OPEN")<<" phasecalls "<<phaseCalls<<" paircalls "<<pairCalls<<" certified "<<certifiedPairs<<" capped "<<capped<<" cuts "<<Watch::cuts<<" @"<<clock()*1e-6<<endl;
   return !yes;
 }
 bool found=false;State v;
 all_events(s,[&](int a,int j,int t,int k,bool p,const State&n){if(a==2&&t==24&&k==B&&!p){v=n;found=true;}});
 if(!found||!(atk(B,24,Watch::observed(s.b,s.w,obs))&~core&~obs.occupied()&bit(src)))return 3;
 s=v;s.known=obs;
 if(ph==0||op==-1||op==-3){
   if(!(s.b.quiet(21,s.w.o)&bit(27)))return 3;
   s.b=s.b.go(21,27);
 }
 bool yes=false;
 cout<<"start "<<q<<" "<<src<<" "<<ph<<" "<<op<<" "<<j0<<" "<<t0<<" "<<k0<<endl;
 if(op==-3){
   yes=partner(s.b,s.w,obs,s.d,initialTier);
   cout<<"outer-pair "<<(yes?"PASS":"OPEN")<<" shuttle "<<witnessShuttleFrom<<" "<<witnessShuttleTo<<endl;
 }else if(op==-2){
   yes=pairReply(s.b,s.w,obs,s.d,initialTier);
 }else if(op==-1){
   State second=s;second.b=s.b.go(27,21);
   if(!(s.b.quiet(27,s.w.o)&bit(21))||!(second.b.quiet(21,second.w.o)&bit(27))||!(second.b.go(21,27)==s.b))return 3;
   bool a=local(s.b,s.w,obs,s.d,initialTier);
   bool b=local(second.b,second.w,obs,second.d,initialTier);
   yes=a&&b;cout<<"phases "<<a<<" "<<b<<endl;
 }else{
   found=false;State n;
   all_events(s,[&](int a,int j,int t,int k,bool p,const State&z){if(a==op&&j==j0&&t==t0&&k==k0&&!p){n=z;found=true;}});
   if(!found)return 3;
   auto cs=cases_for(s,obs,op,j0,t0,k0,n);yes=true;
   for(auto &c:cs)if(!child(n.b,n.w,c.obs,n.d,s.d,initialTier)){yes=false;break;}
 }
 cout<<"result "<<(yes?"PASS":"OPEN")<<" phasecalls "<<phaseCalls<<" paircalls "<<pairCalls<<" certified "<<certifiedPairs<<" capped "<<capped<<" cuts "<<Watch::cuts<<" @"<<clock()*1e-6<<endl;
 return !yes;
}
