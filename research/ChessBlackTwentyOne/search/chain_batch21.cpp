#define CHAIN_LIBRARY
#include "chain21.cpp"

// Acyclic chain: for every uncharged exterior move, choose Qc8
// at stage 0 and Qxb8 at stage 1. Stage 2 has generic indefinite
// safety. Non-wait events have independent continuation proofs.
// Alternative independent replies to stage-0 waits are allowed.
unordered_map<Watch::Key,bool,Watch::Hash> phase1Cache;
long long phase1Calls=0,phase1Hits=0;
bool phase1_ok(const Watch::Outside&v){
 auto k=Watch::key(second.b,second.w,second.d,v,80);
 if(auto it=phase1Cache.find(k);it!=phase1Cache.end()){++phase1Hits;return it->second;}
 ++phase1Calls;
 bool ok=Watch::safe(second.b,second.w,v)&&events_only(second,v,initialTier);
 if(!capped)phase1Cache.emplace(k,ok);
 cout<<"stage1 "<<(ok?"PASS":"OPEN")<<" observed";
 for(int i=0;i<v.n;i++)cout<<" "<<v.a[i].t<<":"<<v.a[i].k;
 cout<<" @ "<<clock()*1e-6<<endl;
 return ok;
}
bool root(const Watch::Outside&v){
 if(!Watch::safe(first.b,first.w,v)||!events_only(first,v,initialTier))return false;
 // After an unknown lower rearrangement no known exterior occupancy
 // changes. All negative information is relaxed before the next stage.
 if(!phase1_ok(v.clear_deny())&&!child(first.b,first.w,v.clear_deny(),first.d,first.d,initialTier))return false;
 for(int i=0;i<v.n;i++){
   U opts=Watch::lower_waits(v.a[i],Watch::observed(first.b,first.w,v));
   while(opts){
     int t=pop(opts);auto vv=v.move(i,t).clear_deny();
     bool ok;
     if(v.a[i].k==Q)ok=phase1_ok(vv)||child(first.b,first.w,vv,first.d,first.d,initialTier);
     else {
#ifdef CHAIN_PHASE1_FIRST
       ok=phase1_ok(vv)||child(first.b,first.w,vv,first.d,first.d,initialTier);
#else
       ok=child(first.b,first.w,vv,first.d,first.d,initialTier)||phase1_ok(vv);
#endif
     }
     cout<<"stage0-wait "<<v.a[i].t<<" "<<t<<" "<<(ok?"PASS":"OPEN")<<" @ "<<clock()*1e-6<<endl;
     if(!ok)return false;
   }
 }
 return true;
}

#ifndef CHAIN_BATCH_LIBRARY
int main(int argc,char**argv){
 if(argc!=3)return 2;init();Watch::effort=atoll(argv[1]);initialTier=atoi(argv[2]);phaseLimit=10000;
 if(!prepare())return 3;
 // Never assume the generic terminal continuation; replay it once.
 bool safe=Watch::limited([&](){return trade.w.keep(trade.b,trade.d);});
 cout<<"trade "<<(safe?"PASS":"OPEN")<<endl;if(!safe)return 1;
 int q;
 while(cin>>q){
   if(q!=-1&&(q<32||q>63||q==32||q==41||q==49))return 3;
   capped=false;phaseCalls=0;
   Watch::Outside v=Watch::Outside{}.add({49,P}).add({41,R}).add({32,B});
   if(q>=0)v=v.add({q,Q});
   cout<<"root "<<q<<endl;
   bool ok=root(v);
   cout<<"result "<<q<<" "<<(ok?"PASS":"OPEN")<<" calls "<<phaseCalls<<" phase1 "<<phase1Calls<<" hits "<<phase1Hits<<" cap "<<capped<<" cuts "<<Watch::cuts<<" @ "<<clock()*1e-6<<endl;
 }
}
#endif
