// Partial search for two *own* captures after first EARLY entry.
// Defender is always represented by White. An entry followed by an
// immediate own capture needs just one further own capture.
// Unresolved positions and the entire stable formation stay open.
#include "rules.hpp"
#ifdef NDEBUG
#error Enable assertions
#endif
constexpr BB zone=0x7effff;
// Local certificate for one remaining own capture. Other pieces outside
// the designated region are arbitrary. A non-pawn shuffle is reversible.
struct Local {
 array<BB,6> pc; BB occ,area;
 bool safe() const {
   int k=__builtin_ctzll(pc[K]);
   return !((rook(k,occ)|bishop(k,occ)|jump[k])&~area);
 }
 Local move(int a,int b)const{
   Local c=*this;
   for(int i=0;i<6;i++) c.pc[i]=(pc[i]&~(bit(a)|bit(b)))|((pc[i]&bit(a))?bit(b):0);
   c.occ=(occ&~bit(a))|bit(b);
   return c;
 }
 bool valid()const{
   if(!safe())return false;
   BB u=area&~pc[K];
   while(u){
     int t=pop(u);
     // Overapproximates arrivals from outside even by promotion, pawn,
     // or king. The enemy king cannot legally enter a guarded square.
     if(!((rook(t,occ)|bishop(t,occ)|jump[t])&~area))continue;
     BB obs=occ|~area;
     BB from=(pc[N]&jump[t])|(pc[K]&king[t])|(pc[P]&pawn[1][t])|
         ((pc[B]|pc[Q])&bishop(t,obs))|((pc[R]|pc[Q])&rook(t,obs));
     bool done=false;
     while(from){int a=pop(from);if(move(a,t).safe()){done=true;break;}}
     if(!done)return false;
   }
   return true;
 }
 bool solved()const{
   if(!valid())return false;
   BB own=occ&~pc[P],obs=occ|~area;
   while(own){
     int a=pop(own); BB v=0;
     if(bit(a)&pc[N])v=jump[a];
     if(bit(a)&pc[K])v=king[a];
     if(bit(a)&(pc[R]|pc[Q]))v|=rook(a,obs);
     if(bit(a)&(pc[B]|pc[Q]))v|=bishop(a,obs);
     v&=~obs;
     while(v){int t=pop(v);if(move(a,t).valid())return true;}
   }
   return false;
 }
};
map<pair<array<BB,6>,BB>,bool> cache;
bool local(const Board&p){
 if(p.ep>=0||p.side[0]&~0xffffff)return false;
 Local b; b.occ=p.side[0];
 for(int i=0;i<6;i++)b.pc[i]=p.pc[i]&b.occ;
 for(BB area : {BB(0x7effff),BB(0xffffff),BB(0xfeffff),BB(0x7fffff)}){
   area &= ~p.side[1];
   if(b.occ&~area)continue;
   b.area=area;
   auto [it,add]=cache.try_emplace({b.pc,area},false);
   if(add)it->second=b.solved();
   if(it->second)return true;
 }
 return false;
}
bool hit(const Board&p,M m){return (p.side[1]&bit(m.b))||(m.t==P&&m.b==p.ep);}
bool immediate(const Board&p){
 return p.each<0>(0,[&](M m){return hit(p,m)&&!p.moved(0,m).checked(0);});
}
int budget;
bool finish(const Board&p,int depth){
 if(local(p))return true;
 if(depth<=0||--budget<0)return false;
 return !p.each<0>(1,[&](M m){
  auto q=p.moved(1,m);if(q.checked(1))return false;
  if(immediate(q))return false;
  for(int d=0;d<depth;d++){
    if(q.each<0>(0,[&](M z){
       if(!(bit(z.b)&0xffffff))return false;
       auto r=q.moved(0,z);if(r.checked(0))return false;
       return finish(r,d);
    }))return false;
    if(depth==1)break;
  }
  return true;
 });
}
using Line=vector<string>;
Line plan={"b1c3","d2d3","c1e3","d1c1","g1f3"};
Line path;
using ID=tuple<int,int,bool>;
map<ID,Line> example;
map<ID,long long> miss;
long long visits,edges,stable,entry,depths[6],unresolved;
set<tuple<array<BB,8>,int,int>> seen;
void walk(const Board&p,int k);
void reply(const Board&p,int k){
 bool ok=p.each<0>(0,[&](M z){
   if(z.uci()!=plan.at(k))return false;
   auto r=p.moved(0,z);
   assert(!r.checked(0)&&!hit(p,z));
   path.push_back(z.uci());
   walk(r,k+1);
   path.pop_back();
   return true;
 });
 assert(ok);
}
void walk(const Board&p,int k){
 assert(p.ep<0&&!(p.side[1]&zone)&&!(p.side[0]&~zone));
 if(k==5){stable++;return;}
 if(!seen.insert({{p.side[0],p.side[1],p.pc[0],p.pc[1],p.pc[2],p.pc[3],p.pc[4],p.pc[5]},p.rights,k}).second)return;
 ++visits;
 p.each<0>(1,[&](M m){
  auto q=p.moved(1,m);if(q.checked(1))return false;
  ++edges;
  path.push_back(m.uci());
  if(!(bit(m.b)&zone)){reply(q,k);}
  else{
   ++entry;
   bool ok=false;
   for(int d=0;d<=5;d++){
    budget=d>=4?12000:20000;
    if(q.each<0>(0,[&](M z){
      if(!hit(q,z))return false;
      auto r=q.moved(0,z);
      return !r.checked(0)&&finish(r,d);
    })){ok=true;depths[d]++;break;}
   }
   if(!ok){ID id(k,m.b,immediate(q));miss[id]++;example[id]=path;unresolved++;}
  }
  path.pop_back();return false;
 });
}
int main(){
 init();
 for(int d=0;d<2;d++){
  seen.clear();miss.clear();example.clear();visits=edges=entry=stable=unresolved=0;
  fill(depths,depths+6,0);
  if(d==0)reply(start,0);else walk(start,0);
  cout<<(d?"Black":"White")<<" states "<<visits<<" edges "<<edges<<" stable "<<stable<<" early "<<entry;
  cout<<" closed "<<entry-unresolved<<" depths";
  for(auto a:depths)cout<<" "<<a;
  cout<<" unresolved "<<unresolved<<endl;
  for(auto [id,num]:miss){
    auto [k,t,cap]=id;
    cout<<"  "<<k<<" "<<char('a'+t%8)<<char('1'+t/8)<<" "<<(cap?"capture":"no-capture")<<" "<<num;
    for(auto u:example[id])cout<<" "<<u;
    cout<<endl;
  }
 }
}
