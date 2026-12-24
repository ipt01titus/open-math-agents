#include "fast.hpp"
string sq(int i){string s="a8";s[0]+=i%8;s[1]-=i/8;return s;}
struct Comp { bool operator()(const Home&a,const Home&b)const{return memcmp(a.pc,b.pc,sizeof(a.pc))<0;} };
// Test every possible destination and type of the next outside
// arrival. This includes all non-checks, with no pruning by king rays.
bool lastEntry(const Home&b,Foe w={}){
 if(!b.safe(w))return false;
 U targets=core&~b.pc[K]&~w.where();
 while(targets){
  int t=pop(targets);
  if(!inbound(b,w,t,[&](Foe x){return b.remove(t).lives(w,x);}))return false;
 }
 return true;
}
// With no intruder left, waiting is answered by reversible shuttling.
// Each end is checked separately. Do not rely on castling rights.
map<Home,bool,Comp> proven;
bool finalStage(const Home&b){
 auto it=proven.find(b);
 if(it!=proven.end())return it->second;
 return proven[b]=lastEntry(b)&&Coverage::shuttle(b,0,[](const Home&c){return lastEntry(c);});
}
struct State { Home b; U take=0; bool good[32][6]={}; };
map<Home,int,Comp> id;
deque<State> g;

long nodes=0;
// Candidate states with one invader, White to move. A second entry
// only needs to survive the immediate mate test. If the invader
// leaves, a quiet Black reply must reach a position with hold(1).
void add(Home b){
 if(!b.safe()||id.count(b))return;
 int idx=g.size();id[b]=idx;g.push_back({b}); auto&v=g.back();
 U u=core&~b.pc[K];
 while(u){
  int t=pop(u);
  U cap=b.from(t);
  while(cap)if(finalStage(b.go(pop(cap),t))){v.take|=bit(t);break;}
 }
 if(!waits(b,0,[](const Home&c){return finalStage(c);}))return;
 U holes=core&~b.o;
 while(holes){
  int t=pop(holes);
  for(int k=t<8?1:0;k<=K;k++){
    Foe x(t,k);
    if(k==K&&b.from(t))continue;
    if(lastEntry(b,x)){v.good[t][k]=true;nodes++;}
  }
 }
}
// Black after the first arrival, an internal relocation or a wait.
// A capture leaves us needing only the next entry. If the target is
// guarded it cannot be entered by a king. Otherwise a quiet Black
// move must restore membership in the relation.
bool reply(const State&v,int t,int k){
 if(v.take&bit(t))return k!=K;
 return waits(v.b.remove(t),bit(t),[&](const Home&c){
  auto it=id.find(c);return it!=id.end()&&g[it->second].good[t][k];
 });
}
// Verify closure for every move by the invader and every wait
// outside. Each square in take has a uniform recapture, independent
// of the kind of non-king occupying that square. The test in add
// already excludes a stationary king on an attacked square.
bool preserve(const State&v,int t,int k){
 if(!reply(v,t,k))return false;
 Foe x(t,k);auto &b=v.b;
 U z=x.reach(b.o)&core&~b.pc[K];
 if(k==P)z=(z&b.o)|(bit(t-8)&~b.o&core);
 z&=~v.take;
 while(z){
  int u=pop(z);
  if(k==K&&b.from(u))continue;
  if(k==P&&u<8){for(int j=N;j<=Q;j++)if(!reply(v,u,j))return false;}
  else if(!reply(v,u,k))return false;
 }
 return true;
}
void solve(){
 cout<<g.size()<<" "<<nodes<<endl;
 for(;;){
  int gone=0;
  for(auto&v:g)for(int t=0;t<32;t++)for(int k=0;k<6;k++)
   if(v.good[t][k]&&!preserve(v,t,k)){v.good[t][k]=false;gone++;}
  nodes-=gone;cout<<"left "<<nodes<<endl;
  if(!gone)break;
 }
}
// Overgenerate candidate layouts. Reachability of the candidates is
// irrelevant. Edges between them are checked as actual moves.
void family(Home b,int i){
 static vector<vector<int>> opts={{1,16,18},{6,21,23,12},{11,19},{12,20},{14,22},{2,20,11,29},{5,12,14,26},{3,1,2,11,12,10},{7,6},{0,1,2,3}};
 if(i==(int)opts.size()){add(b);return;}
 family(b,i+1);
 auto&x=opts[i];
 for(int t:x)if(!(bit(t)&b.o))family(b.go(x[0],t),i+1);
}
int score(const Home&b){
 if(!id.count(b))return 999;
 auto&v=g[id[b]];
 U u=core&~b.pc[K];
 int fail=0;
 while(u){
  int t=pop(u);
  inbound(b,{},t,[&](Foe x){
   if(!reply(v,t,x.k))fail++;
   return true;});
 }
 return fail;
}
long counts[8],extra[8];
int kind(const Board&p,int i){for(int k=0;k<6;k++)if(p.pc[k]&bit(i))return k;abort();}
bool defended(const Board&p,int depth);
bool valid(const Board&p){
 Home b(p);if(p.side[0]&~core)return false;
 U w=p.side[1]&core;
 if(!w)return finalStage(b);
 if(w&(w-1))abort();
 auto it=id.find(b);if(it==id.end())return false;
 int t=fst(w);return g[it->second].good[t][kind(p,t)];
}
// Explicit small opening tree. At depth zero the only successful
// leaves are entries in one of the two indefinitely closed tables.
bool next(const Board&p,int depth){
 if(valid(p))return true;
 if(!depth)return false;
 return !p.each<0>(1,[&](M m){
  Board q=p.moved(1,m);if(q.checked(1))return false;
  if((bit(m.a)&~core)&&(bit(m.b)&core))return q.checked(0)&&!q.each<0>(0,[&](M a){return !q.moved(0,a).checked(0);});
  return !defended(q,depth-1);
 });
}
bool defended(const Board&p,int depth){
 for(int i=0;i<=depth;i++)if(p.each<0>(0,[&](M a){
    if(bit(a.b)&~core|| (a.t==P&&abs(a.a-a.b)==16))return false;
    Board q=p.moved(0,a);
    return !q.checked(0)&&next(q,i);
 }))return true;
 return false;
}
const vector<pair<int,int>> plan={{6,21},{12,20},{1,18},{11,19}};
long long leaves=0;
// Before the first crossing all White units are outside. Reaching
// the two positions of the queen shuttle gives an indefinite policy.
void early(const Board&p,int d){
 Home b(p);auto i=id.find(b);
 if(d==4){
  ++leaves;
  if(!b.safe()||score(b)||!(b.quiet(3)&bit(11)))abort();
  auto c=b.go(3,11);
  if(!c.safe()||score(c)||!(c.quiet(11)&bit(3))||!(c.go(11,3)==b))abort();
  return;
 }
 p.each<0>(1,[&](M m){
  auto q=p.moved(1,m);if(q.checked(1))return false;
  if(bit(m.b)&core){
    counts[d]++;
    if(i!=id.end()&&reply(g[i->second],m.b,m.u))return false;
    extra[d]++;
    if(!defended(q,d==1?2:1)){cerr<<"No answer "<<sq(m.b)<<endl;abort();}
  }else{
    auto [s,t]=plan[d];if(q.checked(0)||b.at(s)<0||!(b.quiet(s)&bit(t)))abort();
    int k=b.at(s);auto r=q.moved(0,M{s,t,k,k});if(r.checked(0))abort();early(r,d+1);
  }
  return false;
 });
}
int main(){
 init();
 family(Home(start),0);
 solve();
 if(core!=0xffffffffULL)abort();
 early(start,0);
 for(int i=0;i<4;i++)cout<<"Turn "<<i+1<<" first "<<counts[i]<<" extended "<<extra[i]<<endl;
 cout<<"No crossing after four White moves "<<leaves<<endl;
 if(core!=0xffffffffULL)abort();
 cout<<"Two crossings, PASS"<<endl;
}
