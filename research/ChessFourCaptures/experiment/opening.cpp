// First entries for both defenders, represented by White. Run test.sh,
// which also verifies the separately enumerated early f2 entries.
// An empty line of planned moves means a mandatory certificate handoff.
// Each visited attack state records all piece masks, castling rights,
// remaining captures and the current line. The ep field is always clear
// on entry to walk. Failure to close any branch rejects the proof.
#include "rules.hpp"
#include "b2.hpp"
#include "end.h"
#include "twice.h"
#ifdef NDEBUG
#error Enable assertions
#endif
using Line=vector<string>;
constexpr BB zone=0x7effff;
int sq(string s){return s[0]-'a'+8*(s[1]-'1');}
string name(int i){string s="a1";s[0]+=i%8;s[1]+=i/8;return s;}
string layout(const Board&p){
 assert(!(p.side[0]&~zone)&&!(p.side[1]&zone));
 string s(24,'.');for(int i=0;i<6;i++){BB u=p.side[0]&p.pc[i];while(u)s[pop(u)]="PNBRQK"[i];}return s;
}
Line mainPlan={"b1c3","d2d3","c1e3","d1c1","g1f3"};
Line path;
using ID=tuple<int,string,int>;
map<ID,Line> policy,example;
map<ID,long long> miss;
map<ID,set<string>> kinds;
set<pair<int,string>> roots;
set<ID> used;
long long visits,edges,own,last,hand;
set<tuple<array<BB,8>,int,int,Line>> seen;
void walk(const Board&p,int n,Line plan);
bool reply(const Board&p,int n,Line plan,bool cap){
 assert(!plan.empty());
 int a=sq(plan.front()),t=sq(plan.front().substr(2));
 return p.each<0>(0,[&](M m){
  if(m.a!=a||m.b!=t||m.t!=m.u)return false;
  Board q=p.moved(0,m);if(q.checked(0))return false;
  assert(bool(p.side[1]&bit(m.b))==cap);
  path.push_back(m.uci());
  if(n>cap)walk(q,n-cap,Line(plan.begin()+1,plan.end()));else own++;
  path.pop_back();
  return true;
 });
}
bool immediate(const Board&p,bool cap){
 return p.each<0>(0,[&](M m){return (!cap||(p.side[1]&bit(m.b))||(m.t==P&&m.b==p.ep))&&!p.moved(0,m).checked(0);});
}
#include "pin.hpp"
int color=0;
long long earlyF=0,b2Calls=0,pinned=0;
void walk(const Board&p,int n,Line plan){
 assert(p.ep<0&&1<=n&&n<=4&&path.size()<36);
 auto b=layout(p);
 if(plan.empty()){roots.emplace(n,b);hand++;return;}
 if(!seen.insert({{p.side[0],p.side[1],p.pc[0],p.pc[1],p.pc[2],p.pc[3],p.pc[4],p.pc[5]},p.rights,n,plan}).second)return;
 visits++;
 p.each<0>(1,[&](M m){
  auto q=p.moved(1,m);if(q.checked(1))return false;
  edges++;
  int t=m.b;bool cap=p.side[0]&bit(t);int rem=n-cap;
  path.push_back(m.uci());
  if(!rem){assert(!q.checked(0)||immediate(q,false));last++;}
  else if(rem==1&&immediate(q,true)){own++;}
  else if(!(bit(t)&zone)){assert(!cap);assert(reply(q,rem,plan,false));}
  else{
   ID id(n,b,t);
   auto f=policy.find(id);bool ok=false;
   if(f!=policy.end()){
    used.insert(id);
    ok=reply(q,rem,f->second,true);
   }
   // The short f2 branch is independently replayed by early_f2.cpp.
   if(!ok&&n==4&&b=="R.BQKBNRPPP.PPPP..NP...."&&t==13){
    assert(color==1&&rem==3&&path.size()==5);
    ++earlyF;ok=true;
   }
   if(!ok&&n==4&&b=="R..QKBNRPPP.PPPP..NPB..."&&rem==3){
    if(t==9){B2::handle(q);++b2Calls;ok=true;}
    if(t==20){pin(q);++pinned;ok=true;}
   }
   // This entry was made from outside the enemy-free zone on this ply.
   if(!ok&&rem==1)ok=Tail::finish(q,2);
   if(!ok&&rem==2)ok=Tail::two(q,2);
   if(!ok){miss[id]++;example[id]=path;kinds[id].insert(string(1,"pnbrqk"[m.t]));}
  }
  path.pop_back();
  return false;
 });
}
int main(int argc,char**argv){
 init();assert(argc==3);
 string s,b,t;int n;BB region;
 ifstream certified(argv[2]);assert(certified.good());
 while(certified>>n>>hex>>region>>dec>>s) Tail::permitted.emplace(n,region,s);
 assert(certified.eof()&&!Tail::permitted.empty());
 ifstream in(argv[1]);assert(in.good());
 while(in>>n>>b>>t){
  getline(in,s);istringstream input(s);Line line;
  while(input>>s){line.push_back(s);}
  assert(!line.empty());assert(policy.emplace(ID(n,b,sq(t)),line).second);
 }
 assert(in.eof());
 for(int d=0;d<2;d++){
  color=d;
  seen.clear();visits=edges=own=last=hand=0;
  if(d==0)assert(reply(start,4,mainPlan,false));else walk(start,4,mainPlan);
  cout<<(d?"Black":"White")<<" states "<<visits<<" edges "<<edges<<" own "<<own<<" last "<<last<<" hand "<<hand<<endl;
 }
 for(auto [id,num]:miss){auto [n,b,t]=id;cout<<n<<" "<<b<<" "<<name(t)<<" "<<num<<" ";for(auto s:kinds[id])cout<<s;for(auto u:example[id])cout<<" "<<u;cout<<endl;}
 assert(miss.empty()&&earlyF==9&&b2Calls==115&&pinned==2);
 for(auto [n,b]:roots)assert(Tail::permitted.count({n,zone,b}));
 for(auto [n,b,m]:B2::roots)assert(Tail::permitted.count({n,m,b}));
 for(const auto& st:Tail::needs)assert(Tail::permitted.count(st));
 cout<<"f2 replays required "<<earlyF<<", b2 branches "<<b2Calls<<", pinned e3 branches "<<pinned<<"."<<endl;
 cout<<"b2 states "<<B2::visits<<", opponent moves "<<B2::edges<<", roots "<<B2::roots.size()<<endl;
 cout<<"Opening rules used "<<used.size()<<", primary roots "<<roots.size()
     <<", tactical roots "<<Tail::needs.size()<<", missing replies "<<miss.size()<<endl;
}
