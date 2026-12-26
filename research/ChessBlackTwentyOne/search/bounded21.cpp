#define main previous_main
#include "../../ChessBlackTwenty/search/adaptive_pair20.cpp"
#undef main

// Stronger than testing samples: cover ALL unknown exterior positions
// represented by the material-bounded abstraction, for a FINITE number
// of remaining lower landings. No uncharged coinductive assumptions.
namespace Bounded {
long long nodes=0,limit=4000000;
unordered_map<Watch::Key,bool,Watch::Hash> mem;
bool stopped=false;
int rf=-1,rt=-1;
bool reply(const Home&,const White&,const Watch::Outside&,int,int);
bool phase(const Home&b,const White&z,const Watch::Outside&v,int d,int w){
 if(stopped||!Watch::safe(b,z,v))return false;
 if(++nodes>limit){stopped=true;return false;}
 auto key=Watch::key(b,z,d,v,100+w);
 if(auto it=mem.find(key);it!=mem.end())return it->second;
 State s{b,z,d,v};bool ok=true;
 all_events(s,[&](int a,int j,int u,int k,bool prom,const State&node){
   if(!ok||a==0||(a==3&&w==0))return;
   int wn=w-(a==3);
   if(prom){
     if(!node.d)ok=Watch::lives(node.b,node.w,v);
     else ok=node.w.captures(node.b,[&](const Home&c,const White&k){
       U old=core;core&=~k.o;
       bool y=Watch::limited([&](){return Extend::hold(c,node.d,node.w.quota);});
       core=old;return y;
     });return;
   }
   if(node.d<=2&&node.d>0&&Watch::generic(node.b,node.w,node.d))return;
   for(auto &c:cases_for(s,v,a,j,u,k,node))if(!Bounded::reply(node.b,node.w,c.obs,node.d,wn)){
     ok=false;break;
   }
 },false);
 if(ok&&w>0){
   ok=Bounded::reply(b,z,v.clear_deny(),d,w-1);
   for(int i=0;i<v.n&&ok;i++){
     U opts=Watch::lower_waits(v.a[i],Watch::observed(b,z,v));
     while(opts)if(!Bounded::reply(b,z,v.move(i,pop(opts)).clear_deny(),d,w-1)){ok=false;break;}
   }
 }
 if(!stopped){if(mem.size()>400000)mem.clear();mem.emplace(key,ok);}
 return ok;
}
bool reply(const Home&b,const White&z,const Watch::Outside&v,int d,int w){
 if(stopped)return false;
 if(!d)return Watch::lives(b,z,v);
 if(++nodes>limit){stopped=true;return false;}
 auto key=Watch::key(b,z,d,v,200+w);
 if(auto it=mem.find(key);it!=mem.end())return it->second;
 if(d<=3&&Watch::generic(b,z,d)){mem.emplace(key,true);return true;}
 struct A{Home b;White z;int f,t,score;};vector<A> candidates;
 auto add=[&](const Home&h,const White&x){
   if(!Watch::safe(h,x,v))return false;
   int f=fst(b.o&~h.o),t=fst(h.o&~b.o);
   if(t>=64){U c=0;for(int z=0;z<6;z++)c|=b.pc[z]^h.pc[z];t=fst(c&h.o);}
   int score=100*(z.n-x.n)+10*(f==10&&t==18)+9*(f==21&&t==27)+8*(f==7&&t==6);
   candidates.push_back({h,x,f,t,score});return false;
 };
 // Independently certified complete generic trade is allowed; do
 // not track an omitted piece while retaining observed lower pawn moves.
 for(int i=0;i<v.n;i++){
   Foe f=v.a[i]; U from=b.from(f.t,z.o|v.occupied())&~b.pc[K];
   while(from){int j=pop(from);Home c=b.remove(j);White x=z;x.s-=unit(f);
     if(Watch::limited([&](){return x.keep(c,d); })){
       rf=j;rt=f.t;mem.emplace(key,true);return true;
     }
   }
 }
 z.captures(b,add);waits(b,z.o,[&](const Home&h){return add(h,z);});
 if(core==half&&!(z.o&0xff000000ULL)){
   U p=b.pc[P]&0xff00;
   while(p){int f=pop(p);if(!((b.o|z.o)&(bit(f+8)|bit(f+16))))add(b.go(f,f+16),z);}
 }
 stable_sort(candidates.begin(),candidates.end(),[](auto&a,auto&b){return a.score>b.score;});
 bool ok=false;
 for(auto &a:candidates){
   if(stopped)break;
   if(Bounded::phase(a.b,a.z,v,d,w)){ok=true;rf=a.f;rt=a.t;break;}
 }
 if(!stopped){if(mem.size()>400000)mem.clear();mem.emplace(key,ok);}
 return ok;
}
}

#ifndef BOUNDED_LIBRARY
int main(int argc,char**argv){
 // observed q square (OR original q with src,dst changed),
 // remaining lower budget AFTER immediate White wait,
 // effort, bounded node cap, optional forced initial Black response.
 if(argc!=9)return 2;init();
 int q=atoi(argv[1]),src=atoi(argv[2]),dst=atoi(argv[3]),w=atoi(argv[4]);
 Watch::effort=atoll(argv[5]);Bounded::limit=atoll(argv[6]);int f=atoi(argv[7]),t=atoi(argv[8]);
 State s=event(R,1,1,R);if(!take_or_move(s,18,3))abort();
 Watch::Outside v=Watch::Outside{}.add({49,P}).add({41,R}).add({32,B}).add({q,Q});
 if(src>=0){
   int i=0;while(i<v.n&&v.a[i].t!=src)i++;
   if(i==v.n||!(Watch::lower_waits(v.a[i],Watch::observed(s.b,s.w,v))&bit(dst)))return 3;
   v=v.move(i,dst);
 }
 cout<<"start "<<q<<" "<<src<<" "<<dst<<" "<<w<<" "<<f<<" "<<t<<endl;
 bool ok=false;
 if(f==-2){ok=Bounded::phase(s.b,s.w,v,s.d,w);Bounded::rf=-2;Bounded::rt=-2;}
 else if(f<0)ok=Bounded::reply(s.b,s.w,v,s.d,w);
 else {
   if(!take_or_move(s,f,t))return 3;
   ok=Bounded::phase(s.b,s.w,v,s.d,w);Bounded::rf=f;Bounded::rt=t;
 }
 cout<<"result "<<q<<" "<<src<<" "<<dst<<" "<<w<<" "<<(ok?"PASS":"OPEN")<<" reply "<<Bounded::rf<<" "<<Bounded::rt<<" nodes "<<Bounded::nodes<<" stopped "<<Bounded::stopped<<" cuts "<<Watch::cuts<<" @ "<<clock()*1e-6<<endl;
 return !ok;
}
#endif
