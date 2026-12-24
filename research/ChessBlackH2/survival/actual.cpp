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
// In real coordinates Nc6, d6, Be6, Qc8, Nf6 and a rook shuttle.
// These moves affect ordering only. Check origin, destination, sole
// intermediate square d7 (Be6), and king safety before using them.
vector<M> plan{{1,18,N,N},{11,19,P,P},{2,20,B,B},{3,2,Q,Q},{6,21,N,N},{7,6,R,R},{6,7,R,R}};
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
  if((bit(m.a)&p.side[0]&p.pc[m.t])&&!(bit(m.b)&p.all())&&(m.t!=B||!(bit(11)&p.all())))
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
void dump(){
 cerr<<"time "<<clock()/1000000.<<" mem "<<memo.size()<<" pass "<<maypass.size()<<" hits "<<hits<<" inserts "<<inserts<<endl;
 for(int i=1;i<20;i++)if(calls[i])cerr<<i<<" "<<calls[i]<<" "<<nodes[i]<<" "<<skips[i]<<" "<<halts[i]<<" "<<backs[i]<<endl;
}
// Universal node. Count remaining attacking turns, including this one.
bool attack(Board const&p,int d){
 ++calls[d];
 Cache*k=nullptr;
 if(d>=2){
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
 if(d<=4&&p.ep<0&&!(p.side[0]&~0xffffffffULL)&&!(p.side[1]&0xffff)){
  core=0xffffffff;
  if(!(p.side[0]&~core)){
   core&=~p.side[1];
   auto b=Home(p);
   if(d<=3&&solve(b,d)){++halts[d];return true;}
   if(pass(b,d)){++skips[d];inside=core;}
  }
 }

 // Last-turn checks are direct, discovered, or special moves.
 if(d==1){
  int i=fst(p.side[0]&p.pc[K]);U o=p.all(),e=p.side[1],b=bishop(i,o),r=rook(i,o);
  U reveal=((alignB[i]&e&(p.pc[Q]|p.pc[B]))?b:0)|((alignR[i]&e&(p.pc[Q]|p.pc[R]))?r:0);
  U direct[]={pawn[0][i],jump[i],b,r,b|r,~U(0)};
  return !p.each<0>(1,[&](M m){
    if(!(inside&bit(m.b)))return false;
    if(m.t==m.u&&!(direct[m.u]&bit(m.b))&&!(reveal&bit(m.a))&&m.b!=p.ep)return false;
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
  cerr<<"usage: ./actual DEPTH [CACHE_BITS [WORKERS]]"<<endl;
  return 2;
 }
 init();
 if(argc>2)logcap=atoi(argv[2]);
 root=atoi(argv[1]);part=argc>3?atoi(argv[3]):1;
 if(root<2||root>19||logcap<1||logcap>26||part<1||part>20)return 2;
 table=new Cache[1ULL<<logcap]();
 vector<M> jobs;start.each<0>(1,[&](M m){jobs.push_back(m);return false;});
 if(jobs.size()!=20||root<2||part<=0)abort();
 // Process central pawn moves first.
 swap(jobs[0],jobs[8]);swap(jobs[1],jobs[9]);swap(jobs[2],jobs[6]);swap(jobs[3],jobs[7]);
 atomic<int> next(0),solved(0);vector<thread> workers;
 for(int k=0;k<part;k++)workers.emplace_back([&,k]{
  while(true){
   int i=next.fetch_add(1);if(i>=jobs.size())break;
   M m=jobs[i];auto q=start.moved(1,m);bool ok=!q.checked(1)&&defend(q,root-1);
   if(ok)++solved;
   lock_guard<mutex> l(print);
   cerr<<time(nullptr)<<" "<<k<<" "<<m.uci()<<" "<<ok<<" "<<calls[1]<<" "<<memo.size()<<endl;
  }
  lock_guard<mutex> l(print);cerr<<"worker "<<k<<endl;dump();
 });
 for(auto &t:workers)t.join();
 cout<<"verified "<<solved<<" / 20"<<endl;
 return solved==20?0:1;
}
