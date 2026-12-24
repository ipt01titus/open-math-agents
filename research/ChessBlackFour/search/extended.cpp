// Normalized by reversing the ranks and exchanging the colors.
// 1 is the attacker (real White), 0 the defender (real Black).
#include "rules.hpp"
#include "local.hpp"
using namespace Shell;
using namespace std;
struct Cache{Board p;int d;};
Cache* table;
mutex protect[16384],print;
U logcap=22;
thread_local U calls[64],nodes[64],skips[64],halts[64],backs[64];
thread_local U hits,inserts;
bool attack(Board const&p,int d);
int part,root;
// In real coordinates Nc6, d6, Be6, Qd7, Nf6, Rc8, a6, h6 and a rook shuttle.
// These moves affect ordering only. Check origin, destination,
// intermediate squares d7 (Be6) and b8 (Rc8), and king safety before using them.
vector<M> plan{{1,18,N,N},{11,19,P,P},{2,20,B,B},{3,11,Q,Q},{6,21,N,N},{0,2,R,R},{8,16,P,P},{15,23,P,P},{7,6,R,R},{6,7,R,R}};
// Existential node. At d = 0 test that the previous attack was not mate.
bool defend(Board const&p,int d){
 bool legal=false;
 auto try1=[&](M m){
  auto q=p.moved(0,m);if(q.checked(0))return false;
  legal=true;if(d==0)return true;
  if(attack(q,d))return true;
  ++backs[d];return false;
 };
 if(d==0)return p.each<0>(0,try1)||!p.checked(0);
 if(p.side[1]&0xffffff){
  if(p.each<1>(0,[&](M m){return (p.side[1]&0xffffff&bit(m.b))&&try1(m);} ))return true;
 }
 for(M m:plan){
  if((bit(m.a)&p.side[0]&p.pc[m.t])&&!(bit(m.b)&p.all())&&(m.t!=B||!(bit(11)&p.all()))&&(m.b!=2||!(bit(1)&p.all())))
   if(try1(m))return true;
 }
 if(p.each<1>(0,[&](M m){return (p.side[1]&bit(m.b))&&try1(m);}))return true;
 if(p.each<0>(0,try1))return true;
 return !legal&&!p.checked(0);
}
U idx(Board const&p){
 U h=p.side[0]^p.rights;h=h*0x9e3779b97f4a7c15ull+(p.side[1]^U(p.ep));for(auto v:p.pc)h=h*0x9e3779b97f4a7c15ull+v;h=(h^(h>>32))*0x9e3779b97f4a7c15ull;return h>>(64-logcap);
}
thread_local unordered_map<Key,bool,H> maypass;
bool pass(Home const&b,int d){
 if(!b.safe())return false;
 if(d==1)return true;
 Key k{b,core,d};auto it=maypass.find(k);if(it!=maypass.end())return it->second;
 bool ok=waits(b,0,[&](Home const&v){return solve(v,d-1);});
 if(maypass.size()<200000)maypass.emplace(k,ok);
 return ok;
}
thread_local unordered_map<Key,U,H> block;
U testGroup(Home const&b,int d) {
 if(!b.safe())return ~U(0);
 Key k{b,core,d};
 auto it=block.find(k);if(it!=block.end())return it->second;
 if(d==5&&(core!=0xffffffffULL||b.o!=0x3cffb4ULL))return ~U(0);
 
 U allow=~U(0);
 if(d==2 && solve(b,d)) allow=0;
 else if(d==3 && solve(b,d)) allow=0;
 else if(pass(b,d)){
  allow=core;
  if((d==2&&__builtin_popcountll(core)>=29) || (d==3&&__builtin_popcountll(core)>=31) || (d==4&&core==0xffffffffULL&&b.o==0x3cffb4ULL)){
   U u=core&~b.pc[K];
   while(u){int x=pop(u);if(entry(b,d,x))allow&=~bit(x);}
  }
 }
 if(block.size()<100000)block.emplace(k,allow);
 return allow;
}
void dump(){
 cerr<<"time "<<clock()/1000000.<<" mem "<<memo.size()<<" pass "<<maypass.size()<<" hits "<<hits<<" inserts "<<inserts<<endl;
 for(int i=1;i<20;i++)if(calls[i])cerr<<i<<" "<<calls[i]<<" "<<nodes[i]<<" "<<skips[i]<<" "<<halts[i]<<" "<<backs[i]<<endl;
}
// Universal node. Count remaining attacking turns, including this one.
bool attack(Board const&p,int d){
 ++calls[d];
 Cache*k=nullptr;
 if(d>=3){
  U index=idx(p);
  k=&table[index];
  lock_guard<mutex> l(protect[index%16384]);
  if(k->d>=d&&!memcmp(&k->p,&p,sizeof(Board))){++hits;return true;}
 }
 ++nodes[d];
 U inside=~U(0);
#ifndef PLAIN
 // A full local certificate ends this node. A pass-only certificate
 // still requires every attack landing within the core to be searched.
 if(d>=2&&d<=5&&p.ep<0&&!(p.side[0]&~0xffffffffULL)&&!(p.side[1]&0xffff)){
  core=0xffffffff;
  if(!(p.side[0]&~core)){
   core&=~p.side[1];
   auto b=Home(p);
   {
     inside=testGroup(b,d);
     if((inside&~b.pc[K])==0){++halts[d];return true;}
     if(inside!=~U(0))++skips[d];
   }
  }
 }

 // Last-turn checks are direct, discovered, or special moves.
 if(d==1){
  int i=fst(p.side[0]&p.pc[K]);U o=p.all(),e=p.side[1],b=bishop(i,o),r=rook(i,o);
  U reveal=((alignB[i]&e&(p.pc[Q]|p.pc[B]))?b:0)|((alignR[i]&e&(p.pc[Q]|p.pc[R]))?r:0);
  U direct[]={pawn[0][i],jump[i],b,r,b|r,~U(0)};
  return !p.checks(direct,reveal,[&](M m){
    auto q=p.moved(1,m);return !q.checked(1)&&q.checked(0)&&!defend(q,0);
  });
 }
#else
 if(d==1)return !p.each<0>(1,[&](M m){
  auto q=p.moved(1,m);return !q.checked(1)&&q.checked(0)&&!defend(q,0);
 });
#endif
 // Examine attacks into the innermost three ranks first if other moves remain.
 U near=inside&0xffffff;
 auto refute=[&](U target){
  if(!target)return false;
  return p.each<0>(1,[&](M m){
    if(!(target&bit(m.b)))return false;
    auto q=p.moved(1,m);return !q.checked(1)&&!defend(q,d-1);
  });
 };
 bool ok=!refute(near)&&!refute(inside&~near);
 if(ok&&k){
  lock_guard<mutex> l(protect[(k-table)%16384]);
  if(d>=k->d){*k={p,d};++inserts;}
 }
 return ok;
}
int main(int argc,char**argv){
 if(argc<2||argc>4){
  cerr<<"usage: ./extended DEPTH [CACHE_BITS [WORKERS]]"<<endl;
  return 2;
 }
 init();
 if(argc>2)logcap=atoi(argv[2]);
 root=atoi(argv[1]);part=argc>3?atoi(argv[3]):1;
 if(root<3||root>19||logcap<1||logcap>26||part<1||part>20)return 2;
 table=new Cache[1ULL<<logcap]();
 vector<M> openings;start.each<0>(1,[&](M m){openings.push_back(m);return false;});
 if(openings.size()!=20)abort();
 // Process e-pawn and d-pawn moves first. Fix the legal 1...Nc6 reply.
 swap(openings[0],openings[9]);swap(openings[1],openings[8]);swap(openings[2],openings[6]);swap(openings[3],openings[7]);
 struct Job{string opening,second;Board b;};
 vector<Job> jobs;
 for(M m:openings){
  auto q=start.moved(1,m);if(q.checked(1))abort();
  bool found=q.each<0>(0,[&](M r){
   if(r.uci()!="b1c3")return false;
   auto h=q.moved(0,r);if(h.checked(0))return false;
   h.each<0>(1,[&](M w){
    auto f=h.moved(1,w);
    if(!f.checked(1))jobs.push_back({m.uci(),w.uci(),f});
    return false;
   });
   return true;
  });
  if(!found)abort();
 }
 if(root<3)abort();
 cerr<<"start "<<time(nullptr)<<" "<<jobs.size()<<endl;
 atomic<int> next(0),solved(0);vector<thread> workers;
 for(int k=0;k<part;k++)workers.emplace_back([&,k]{
  while(true){
   int i=next.fetch_add(1);if(i>=jobs.size())break;
   auto &j=jobs[i];bool ok=defend(j.b,root-2);
   if(ok)++solved;
   lock_guard<mutex> l(print);
   cerr<<time(nullptr)<<" "<<k<<" "<<j.opening<<" "<<j.second<<" "<<ok<<" "<<calls[1]<<" "<<memo.size()<<endl;
  }
  lock_guard<mutex> l(print);cerr<<"worker "<<k<<endl;dump();
 });
 for(auto &t:workers)t.join();
 cout<<"verified "<<solved<<" / "<<jobs.size()<<endl;
 return solved==jobs.size()?0:1;
}
