#include "phase19.hpp"
using namespace B7Event;
struct C{int source;Watch::Outside obs;};
Watch::Outside empty_at(Watch::Outside v,int k){for(int f:{N,B,R,Q})v=v.forbid(f,k);return v;}
// Diagnose every non-wait event AFTER a proposed black answer to
// Ba5/Nd5, preserving observations and splitting exact arrival sources.
// A PASS in this driver does not certify the skipped infinite wait case.
int main(int argc,char**argv){
 // q, White event destination, kind, source, black from/to, effort, depth
 if(argc!=9)return 2;init();int q=atoi(argv[1]),t0=atoi(argv[2]),k0=atoi(argv[3]),src0=atoi(argv[4]),f=atoi(argv[5]),t=atoi(argv[6]);Watch::effort=atoll(argv[7]);int dep=atoi(argv[8]);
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
 return bad!=0;
}
