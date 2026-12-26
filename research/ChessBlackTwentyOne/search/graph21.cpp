#define BOUNDED_LIBRARY
#include "bounded21.cpp"
#include <unordered_set>

// Unbounded-wait coinductive search with finite-budget screening.
// Positive back edges are provisional until the entire root closes.
// Bounded proof failure/cutoff is used only to skip a candidate.
namespace G {
using Key=Watch::Key;using Hash=Watch::Hash;
unordered_set<Key,Hash> assumed,failed;
vector<Key> trail;long long calls=0,maxCalls=8000,edges=0,cycles=0;
long long activeCap=120;
bool stopped=false;
int active=0,rootF=-1,rootT=-1;
bool phase(const Home&,const White&,const Watch::Outside&,int);
bool reply(const Home&,const White&,const Watch::Outside&,int);
void rewind(size_t k){while(trail.size()>k){assumed.erase(trail.back());trail.pop_back();}}
bool phase(const Home&b,const White&z,const Watch::Outside&v,int d){
 if(stopped)return false;
 auto key=Watch::key(b,z,d,v,0);
 if(assumed.count(key)){++cycles;return true;}
 if(failed.count(key)||!Watch::safe(b,z,v)||active>=activeCap)return false;
 if(++calls>maxCalls){stopped=true;return false;}
 if(!Bounded::phase(b,z,v,d,0)){
   failed.insert(key);return false;
 }
 // A complete independent conservative generic certificate ends this branch.
 if(d<=3&&Watch::cached(Watch::key(b,z,d,Watch::Outside{},-3),
          [&](){return Watch::limited([&](){return z.keep(b,d);});}))return true;
 size_t n=trail.size();
 assumed.insert(key);trail.push_back(key);++active;
 bool ok=true;State s{b,z,d,v};
 all_events(s,[&](int a,int j,int u,int k,bool prom,const State&node){
   if(!ok||a==0)return;
   if(prom){
     if(!node.d)ok=Watch::lives(node.b,node.w,v);
     else ok=node.w.captures(node.b,[&](const Home&c,const White&k){
       U old=core;core&=~k.o;
       bool y=Watch::limited([&](){return Extend::hold(c,node.d,node.w.quota);});
       core=old;return y;
     });return;
   }
   if(node.d>0&&node.d<d&&Watch::generic(node.b,node.w,node.d))return;
   for(auto &c:cases_for(s,v,a,j,u,k,node))if(!G::reply(node.b,node.w,c.obs,node.d)){
     ok=false;break;
   }
 },false);
 if(ok){
   ok=G::reply(b,z,v.clear_deny(),d);
   for(int i=0;i<v.n&&ok;i++){
     U opts=Watch::lower_waits(v.a[i],Watch::observed(b,z,v));
     while(opts)if(!G::reply(b,z,v.move(i,pop(opts)).clear_deny(),d)){ok=false;break;}
   }
 }
 --active;
 if(!ok){rewind(n);if(!stopped)failed.insert(key);}
 if(active<=1||calls%500==0)cout<<"graph-phase "<<active<<" "<<d<<" "<<(ok?"PASS":"OPEN")<<" nodes "<<trail.size()<<" calls "<<calls<<" edges "<<edges<<" cycles "<<cycles<<endl;
 return ok;
}
bool reply(const Home&b,const White&z,const Watch::Outside&v,int d){
 if(stopped)return false;
 if(!d)return Watch::lives(b,z,v);
 ++edges;
 struct C{Home b;White w;int f,t,score;};vector<C> cand;
 auto add=[&](const Home&c,const White&w){
   if(!Watch::safe(c,w,v))return false;
   int f=fst(b.o&~c.o),t=fst(c.o&~b.o);
   if(t>=64){U changed=0;for(int z=0;z<6;z++)changed|=b.pc[z]^c.pc[z];t=fst(changed&c.o);}
   int score=100*(z.n-w.n)+10*(f==10&&t==18)+9*((f==7&&t==6)||(f==6&&t==7))+8*(f==21&&t==27);
   cand.push_back({c,w,f,t,score});return false;
 };
 z.captures(b,add);waits(b,z.o,[&](const Home&c){return add(c,z);});
 if(core==half&&!(z.o&0xff000000ULL)){
   U p=b.pc[P]&0xff00;
   while(p){int f=pop(p);if(!((b.o|z.o)&(bit(f+8)|bit(f+16))))add(b.go(f,f+16),z);}
 }
 for(auto &c:cand)if(assumed.count(Watch::key(c.b,c.w,d,v,0))){++cycles;return true;}
 if((d<=3||!z.n)&&Watch::generic(b,z,d))return true;
 for(int i=0;i<v.n;i++){
   Foe f=v.a[i]; U from=b.from(f.t,z.o|v.occupied())&~b.pc[K];
   while(from){Home c=b.remove(pop(from));White w=z;w.s-=unit(f);
     if(Watch::limited([&](){return w.keep(c,d);}))return true;
   }
 }
 stable_sort(cand.begin(),cand.end(),[](auto&a,auto&b){return a.score>b.score;});
 for(auto &c:cand){
   if(stopped)return false;
   if(G::phase(c.b,c.w,v,d))return true;
 }
 return false;
}
}
int main(int argc,char**argv){
 if(argc!=8)return 2;init();int q=atoi(argv[1]),f=atoi(argv[2]),t=atoi(argv[3]);
 Watch::effort=atoll(argv[4]);G::maxCalls=atoll(argv[5]);Bounded::limit=atoll(argv[6]);G::activeCap=atoi(argv[7]);
 State s=event(R,1,1,R);if(!take_or_move(s,18,3))abort();
 Watch::Outside v=Watch::Outside{}.add({49,P}).add({41,R}).add({32,B}).add({q,Q});
 if(!take_or_move(s,f,t))return 3;
 cout<<"graph-root "<<q<<" "<<f<<" "<<t<<endl;
 bool ok=G::phase(s.b,s.w,v,s.d);
 cout<<"result "<<(ok?"PASS":"OPEN")<<" graph "<<G::trail.size()<<" calls "<<G::calls<<" edges "<<G::edges<<" cycles "<<G::cycles<<" bounded "<<Bounded::nodes<<" stopped "<<G::stopped<<" cuts "<<Watch::cuts<<" @ "<<clock()*1e-6<<endl;
 return !ok;
}
