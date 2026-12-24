// Sufficient conditions for survival under arbitrary enemy occupancy outside
// a subset of the four ranks nearest the defender. See README.md for induction.
namespace Shell{
BB ghostP=0, ghostN=0,ghostB=0,ghostR=0,ghostL=0;
using U=BB;
int fst(U b){return __builtin_ctzll(b);}
// Only used after assignment at the full-position search boundary.
thread_local U core=0xffffffff;
U ext(int i,U o){return jump[i]|bishop(i,o)|rook(i,o);}
bool approach(int t,U occ){return (ext(t,occ)&~core)||(jump[t]&ghostN)||(bishop(t,occ)&ghostB)||(rook(t,occ)&ghostR);}
U atk(int t,int i,U o){
 switch(t){
  case P:return pawn[0][i];case N:return jump[i];case K:return king[i]; 
  default:return (t==B?0:rook(i,o))|(t==R?0:bishop(i,o)); 
 }
}
// One enemy piece of known square and type. Default denotes absence.
struct Foe{
 int t,k;
 Foe(int square=-1,int kind=0):t(square),k(kind){}
 U where()const{return t==-1?0:bit(t);}
 U reach(U occ)const{return t==-1?0:k==P?pawn[1][t]:atk(k,t,occ);}
};
struct Home{
 Home()=default;
 U pc[6];
 U o;
 Home(const Board&p){
  o=p.side[0];for(int i=0;i<6;i++)pc[i]=p.pc[i]&o;
 }
 int at(int x)const{
  for(int i=0;i<6;i++)if(pc[i]&bit(x))return i;
  return -1;
 }
 // Every path from the king to a potential external attacker must
 // be blocked internally. Separately test any recorded intruders.
 bool safe(Foe a={},Foe b={})const{
  int k=fst(pc[K]);U occ=o|a.where()|b.where();
  return !(pawn[0][k]&ghostP)&&!(bishop(k,occ)&ghostB)&&!(rook(k,occ)&ghostR)&&!(jump[k]&ghostN)&&!(ext(k,occ)&~core)&&!((a.reach(occ)|b.reach(occ))&bit(k));
 }
 // Quiet choices and captures use only paths in the current core.
 U quiet(int i,U extra=0)const{
  int t=at(i);
  return (t==P?bit(i+8):atk(t,i,o|~core|extra|ghostP|ghostN|ghostL))&~(o|extra|ghostP|ghostN|ghostL)&core;
 }
 U from(int t,U extra=0)const{
  U obs=o|~core|extra|ghostP|ghostN|ghostL;
  return (pc[N]&jump[t])|(pc[P]&pawn[1][t])|(pc[K]&king[t])|((pc[B]|pc[Q])&bishop(t,obs))|((pc[R]|pc[Q])&rook(t,obs));
 }
 Home remove(int t)const{
  Home b=*this;for(auto& u:b.pc)u&=~bit(t);b.o&=~bit(t);return b;
 }
 Home go(int i,int t)const{
  Home b=remove(t);b.pc[at(i)]^=bit(i)|bit(t);b.o^=bit(i)|bit(t);return b;
 }
 bool take(Foe a,Foe b={})const{
  if(a.t<0||a.k==K)return false;
  U choices=from(a.t,b.where());
  while(choices)if(go(pop(choices),a.t).safe(b))return true;
  return false;
 }
 // At the last attacked position it suffices to be out of check or
 // to exhibit any legal evasion, including one capturing a recorded piece.
 bool lives(Foe a,Foe b={})const{
  if(safe(a,b)||take(a,b)||take(b,a))return true;
  U men=o;
  while(men){int i=pop(men);U exits=quiet(i,a.where()|b.where());
    while(exits)if(go(i,pop(exits)).safe(a,b))return true;}
  return false;
 }
 bool operator==(const Home&b)const{return !memcmp(this,&b,sizeof(*this));}
};
// All possible new arrivals from outside. A pawn double step ends on
// rank five and cannot enter. An attacking king cannot enter a guarded cell.
template<class Fn>
bool inbound(Home const&b,Foe w,int t,Fn f){
 U occ=b.o|w.where();bool cap=b.o&bit(t);
 if(jump[t]&(~core|ghostN)&&!f(Foe(t,N)))return false;
 if(t<8&&(!cap?(bit(t+8)&~core):(pawn[0][t]&~core)))for(int j=N;j<=Q;j++)if(!f(Foe(t,j)))return false;
 bool r=rook(t,occ)&(~core|ghostR), l=bishop(t,occ)&(~core|ghostB);
 if((r||l)&&!f(Foe(t,Q)))return false;
 if(l&&!f(Foe(t,B)))return false;
 if(r&&!f(Foe(t,R)))return false;
 if(t>=8&&(!cap?(bit(t+8)&(~core|ghostP)):(pawn[0][t]&(~core|ghostP)))&&!f(Foe(t,P)))return false;
 if((king[t]&~core)&&!b.from(t,w.where())&&!f(Foe(t,K)))return false;
 return true;
}
// Last attacking move, with an optional earlier known intruder.
// Check a second arrival, an internal relocation, and departure in turn.
bool one(Home const& b,Foe w={}){
 if(!b.safe(w))return false;
 U u=core&~b.pc[K]&~w.where()&ext(fst(b.pc[K]),b.o|w.where());
 while(u){
  int t=pop(u);if(!(approach(t,b.o|w.where())))continue;
  if(b.remove(t).take(Foe(t,N),w))continue;
  if(!inbound(b,w,t,[&](Foe x){return b.remove(t).lives(w,x);}))return false;
 }
 if(w.t<0)return true;
 U options=w.reach(b.o)&core;
 if(w.k==P)options=(options&b.o)|(bit(w.t-8)&~b.o&core);
 while(options){
  int t=pop(options);
  if((w.k==K)&&b.from(t))continue;
  if(w.k==P&&t<8){for(int k=N;k<=Q;k++)if(!b.remove(t).lives(Foe(t,k)))return false;}
  else if(!b.remove(t).lives(Foe(t,w.k)))return false;
 }
 if(!b.safe())return false;
 return true;
}
struct Key {Home b;U z;int d;bool operator==(const Key&q)const{return b==q.b&&z==q.z&&d==q.d;}};
struct H{
 size_t operator()(const Key& k)const{
 size_t h=k.z^k.d;for(U u:k.b.pc)h=(h^u)*0x9e3779b97f4a7c15ull;return h^(h>>32);
 }
};
struct Slot{
 Key key;int value;
};
struct LCache {
 int count=0;
 vector<Slot> a;
 LCache():a(1<<20){}
 size_t size()const{return count;}
};
thread_local LCache memo;
bool solve(const Home&b,int d);
template<class Fn>
bool waits(const Home&b,U extra,Fn f){
 U men=b.o;while(men){
  int i=pop(men);U options=b.quiet(i,extra);
  while(options){int t=pop(options);if(f(b.go(i,t)))return true;}
 }
 return false;
}
// Either recapture, track this invader for one last turn, or shrink
// the core to exclude its square. Each option must lead to a safe shell.
bool entry(const Home&b,int d,int t){
 if(!(approach(t,b.o)))return true;
 U u=b.from(t);while(u){int x=pop(u);auto c=b.go(x,t);if(solve(c,d-1))return true;}
 auto c=b.remove(t);
 if(d==2&&inbound(b,{},t,[&](Foe a){return waits(c,bit(t),[&](const Home& v){return one(v,a);});}))return true;
 U old=core;core&=~bit(t);bool ok=waits(c,0,[&](const Home& v){return solve(v,d-1);});core=old;
 return ok;
}
// Every attack entering the core has a destination in u. A move staying
// outside is covered at the end by one uniform quiet defender response.
bool expand(const Home&b,int d){
 if(!b.safe())return false;
 if(d==1)return one(b);
 U u=core&~b.pc[K];
 U priority=u&0x3c00;
 while(priority){int t=pop(priority);if(!entry(b,d,t))return false;}
 u&=~0x3c00;
 while(u){int t=pop(u);if(!entry(b,d,t))return false;}
 return waits(b,0,[&](const Home& v){return solve(v,d-1);});
}
bool solve(const Home&b,int d){
 if(!b.safe())return false;
 Key k{b,core,d};auto &slot=memo.a[H{}(k)&(memo.a.size()-1)];
 if(slot.key==k)return slot.value;
 bool ok=expand(b,d);
 ++memo.count;slot={k,ok};
 return ok;
}
}
