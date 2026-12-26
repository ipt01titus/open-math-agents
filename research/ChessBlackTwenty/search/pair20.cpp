#include "phase19.hpp"
using namespace B7Event;
struct C{int source;Watch::Outside obs;};
Watch::Outside empty_at(Watch::Outside v,int k){for(int f:{N,B,R,Q})v=v.forbid(f,k);return v;}
// Diagnose every non-wait event AFTER a proposed black answer to
// Ba5/Nd5, preserving observations and splitting exact arrival sources.
// A PASS in this driver does not certify the skipped infinite wait case.
bool nonwait(State s,const Watch::Outside&known,int dep,int phaseNo) {
 cout<<"phase "<<phaseNo<<endl;
 int total=0,bad=0;
 all_events(s,[&](int a,int j,int u,int k,bool prom,const State&node){
   if(a==0)return;
   if(prom){cout<<"promotion "<<a<<" "<<j<<" "<<u<<" "<<k<<endl;bad++;total++;return;}
   ++total;
   if(Watch::generic(node.b,node.w,node.d)){
     cout<<"next "<<a<<" "<<j<<" "<<u<<" "<<k<<" PASS generic"<<endl;return;
   }
   vector<C> cases;
   if(a==1)cases.push_back({-2,known});
   else if(a==3){
     Foe fo=s.w.a[j];U ex=fo.reach(Watch::observed(s.b,s.w,known))&~core&~known.occupied();
     while(ex){int p=pop(ex);cases.push_back({p,unit(fo)?known.add({p,k}):known.clear_deny()});}
   }else{
     U occ=Watch::observed(s.b,s.w,known),out=~core&~known.occupied();
     U as=k==P?(s.b.o&bit(u)?pawn[0][u]:bit(u+8)):atk(k,u,occ);
     int stock=s.w.s-known.stock(),unit0=s.w.s-node.w.s;
     if(Watch::count(stock,unit0)){
       U src=as&out&known.allowed(k,u);
       while(src){int p=pop(src);if(k==P&&p>=56)continue;cases.push_back({p,empty_at(known,p)});}
     }
     for(int i=0;i<known.n;i++)if(Watch::observed_entry(known.a[i],u,k,occ,s.b))cases.push_back({known.a[i].t,empty_at(known.remove(i),known.a[i].t)});
   }
   int gaps=0;
   for(auto &c:cases){
     long prev=Watch::cuts;bool ok=Watch::reply(node.b,node.w,c.obs,node.d,dep,false);
     gaps+=!ok;
     cout<<"source "<<a<<" "<<j<<" "<<u<<" "<<k<<" "<<c.source<<" "<<(ok?"PASS":"OPEN")<<" "<<(ok?Watch::rootFrom:-1)<<" "<<(ok?Watch::rootTo:-1)<<" cuts "<<Watch::cuts-prev<<" @"<<clock()*1e-6<<endl;
   }
   cout<<"next "<<a<<" "<<j<<" "<<u<<" "<<k<<" "<<(gaps?"OPEN":"PASS")<<" "<<cases.size()<<" "<<gaps<<endl;bad+=gaps!=0;
 },false);
 cout<<"nonwait "<<total<<" open "<<bad<<" @"<<clock()*1e-6<<endl;
 return !bad;
}

bool changed_waits(State s,const Watch::Outside&known,int dep,int phaseNo) {
 int total=0,bad=0;
 for(int i=0;i<known.n;i++){
   Foe f=known.a[i]; U opts=Watch::lower_waits(f,Watch::observed(s.b,s.w,known));
   while(opts){
     int dst=pop(opts);auto q=known.move(i,dst).clear_deny();
     auto prev=Watch::cuts;
     bool ok=Watch::reply(s.b,s.w,q,s.d,dep,true);
     ++total;bad+=!ok;
     cout<<"changed "<<phaseNo<<" "<<f.t<<" "<<f.k<<" "<<dst<<" "<<(ok?"PASS":"OPEN")<<" "<<(ok?Watch::rootFrom:-1)<<" "<<(ok?Watch::rootTo:-1)<<" cuts "<<Watch::cuts-prev<<" @"<<clock()*1e-6<<endl;
   }
 }
 cout<<"changed-total "<<phaseNo<<" "<<total<<" open "<<bad<<endl;
 return !bad;
}
int main(int argc,char**argv){
 // q,event destination,kind,source,black answer from/to, effort,depth,
 // two more integers: reversible shuttle move from/to
 if(argc!=11)return 2;init();int q=atoi(argv[1]),t0=atoi(argv[2]),k0=atoi(argv[3]),src0=atoi(argv[4]),f=atoi(argv[5]),t=atoi(argv[6]);Watch::effort=atoll(argv[7]);int dep=atoi(argv[8]);
 State s=event(R,1,1,R);if(!take_or_move(s,18,3))abort();
 Watch::Outside known=Watch::Outside{}.add({49,P}).add({41,R}).add({32,B}).add({q,Q});
 known=empty_at(known,33);
 bool seen=false; State v;
 all_events(s,[&](int a,int j,int u,int x,bool p,const State&z){if(!p&&a==2&&u==t0&&x==k0){seen=true;v=z;}});
 if(!seen)return 2;
 bool found=false;for(int i=0;i<known.n;i++)if(known.a[i].t==src0){
   if(!Watch::observed_entry(known.a[i],t0,k0,Watch::observed(s.b,s.w,known),s.b))return 3;
   known=known.remove(i);found=true;break;
 }
 if(!found&&!(atk(k0,t0,Watch::observed(s.b,s.w,known))&~core&~known.occupied()&known.allowed(k0,t0)&bit(src0)))return 3;
 known=empty_at(known,src0);
 auto accept=[&](const Home&b,const White&w){
   if(!(v.b.o&~b.o&bit(f))||!(b.o&~v.b.o&bit(t)))return false;
   if(!Watch::safe(b,w,known))return false;
   s={b,w,v.d,known};return true;
 };
 if(!v.w.captures(v.b,accept)&&!waits(v.b,v.w.o,[&](const Home&b){return accept(b,v.w);})){
   cout<<"NOTSAFE "<<f<<" "<<t<<endl;return 3;
 }
 cout<<"start "<<q<<" "<<t0<<" "<<k0<<" "<<src0<<" "<<f<<" "<<t<<" d "<<s.d<<" stock "<<s.w.s<<endl;

 // Every future unobserved White move may refill a denied square.
 // Therefore both shuttle phases must hold with ALL denials relaxed.
 known=known.clear_deny();
 s.known=known;
 int u=atoi(argv[9]),w=atoi(argv[10]);
 if(s.b.at(u)<0||s.b.at(u)==P||!(s.b.quiet(u,s.w.o)&bit(w))){
   cout<<"SHUTTLE_ILLEGAL"<<endl;return 3;
 }
 State second=s;second.b=s.b.go(u,w);
 if(!(second.b.quiet(w,s.w.o)&bit(u))||!(second.b.go(w,u)==s.b)){
   cout<<"NOT_REVERSIBLE"<<endl;return 3;
 }
 if(!Watch::safe(s.b,s.w,known)||!Watch::safe(second.b,second.w,known)){
   cout<<"UNSAFE_SHUTTLE"<<endl;return 3;
 }
 bool a=nonwait(s,known,dep,0);
 bool b=nonwait(second,known,dep,1);
 bool c=changed_waits(s,known,dep,0);
 bool d=changed_waits(second,known,dep,1);
 bool ok=a&&b&&c&&d;
 cout<<"pair "<<(ok?"PASS":"OPEN")<<" nonwait "<<a<<" "<<b<<" changed "<<c<<" "<<d<<" @"<<clock()*1e-6<<endl;
 return !ok;
}
