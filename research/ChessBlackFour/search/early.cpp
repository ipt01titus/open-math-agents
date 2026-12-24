// Handle the first White landing after one to five Black moves.
// Use alongside fortress.cpp, which handles later first landings.
#include "coverage.hpp"
constexpr U half=0xffffffff;
vector<M> plan{{1,18,N,N},{11,19,P,P},{2,20,B,B},{3,11,Q,Q},{6,21,N,N},{0,2,R,R},{8,16,P,P},{15,23,P,P},{7,6,R,R},{6,7,R,R}};
U checks[6],multi[6],single[6],tries[6];
U group[7];
// If every White move stays outside, the same six moves are legal
// irrespective of the attacker placement. Check the entire path.
void groups(int stage){
 core=half;
 auto b=Home(start);
 for(int i=1;i<=6;++i){
  auto m=plan[i-1];
  assert(b.safe() && b.at(m.a)==m.t && m.t==m.u && (b.quiet(m.a)&bit(m.b)));
  b=b.go(m.a,m.b);
  assert(b.safe());
  if(i==stage){
   U targets=core&~b.pc[K];
   while(targets){int t=pop(targets);if(!Coverage::accept(b,4,t))group[i]|=bit(t);}
  }
 }
 assert(Coverage::ok(b,4));
}
// A positive local answer is valid for arbitrarily many further
// attacking moves, up through d further landings.
bool raw(const Board&p,int d){
 if((p.side[0]&~half)||p.ep>=0)return false;
 Home b(p);
 core=half&~p.side[1];
 if(Coverage::hold(b,d)){++checks[d];return true;}
 if(d==1){
  U enemies=half&p.side[1];
  while(enemies){int i=pop(enemies);
    int t=0;while(!(p.pc[t]&bit(i)))++t;
    core=(half&~p.side[1])|bit(i);
    if(Coverage::last(b,Foe(i,t))){++checks[0];return true;}
  }
 }
 return false;
}

unordered_map<Key,bool,H> quick;
bool qualifies(const Board&p,int d){
 if((p.side[0]&~half)||p.ep>=0)return false;
 Home b(p);
 core=half&~p.side[1];
 if(d==1)return raw(p,d);
 Key k{b,core,d};
 auto it=quick.find(k);
 if(it!=quick.end())return it->second;
 bool yes=(d!=3||Coverage::ok(b,2))&&raw(p,d);
 if(quick.size()<900000)quick.emplace(k,yes);
 return yes;
}
// Search n further White moves. Before that limit Black must
// either achieve a local certificate or survive the last landing.
int deep;
bool enter(const Board&p,int d,int n);

struct TEntry{Board p;int d,n,v;};
vector<TEntry> exact(1<<20);


struct Choice{M m;int score;Board q;};
unordered_map<Key,M,H> hints;
bool search(const Board&p,int d,int n){
 ++tries[d];
 if(d==0)return !p.checked(0)||p.each<0>(0,[&](M r){return !p.moved(0,r).checked(0);});
 Key key{Home(p),half&~p.side[1],d};
 auto it=hints.find(key);
 vector<Choice> rank;
 p.each<0>(0,[&](M r){
  if(!(bit(r.b)&half))return false;
  auto q=p.moved(0,r);
  if(q.checked(0))return false;
  int score=(bit(r.b)&p.side[1])?-1:100;
  for(int j=0;j<8;++j)if(plan[j].a==r.a&&plan[j].b==r.b)score=j;
  if(it!=hints.end()&&it->second.a==r.a&&it->second.b==r.b)score=-2;
  rank.push_back({r,score,q});return false;
 });
 stable_sort(rank.begin(),rank.end(),[](auto const&x,auto const&y){return x.score<y.score;});
 for(auto &[m,score,q]:rank)if(qualifies(q,d)){
   if(hints.size()<200000)hints[key]=m;
   ++single[d];return true;
 }
 if(!n)return false;
 for(auto &[m,score,q]:rank){if(enter(q,d,n)){
   if(hints.size()<200000)hints[key]=m;
   ++multi[d];return true;
 }}
 return false;
}
// Exact transpositions on the full board. n is a search allowance,
// so a successful short proof also serves with a larger allowance.
bool reply(const Board&p,int d,int n){
 if(!n||!d)return search(p,d,n);
 U h=p.side[0]^p.rights;h=h*0x9e3779b97f4a7c15ull+(p.side[1]^U(p.ep));for(auto v:p.pc)h=h*0x9e3779b97f4a7c15ull+v;h=(h^(h>>32))*0x9e3779b97f4a7c15ull;
 auto &e=exact[h>>44];
 if(d==e.d&&!memcmp(&p,&e.p,sizeof(Board))&&(e.v?e.n<=n:e.n>=n))return e.v;
 bool yes=search(p,d,n);
 e={p,d,n,yes};return yes;
}
bool enter(const Board&p,int d,int n){
 for(int k=0;k<2;k++){
  if(p.each<0>(1,[&](M m){
    bool land=bit(m.b)&half;
    bool chooseLanding=d==1 ? k==0 : k==1;
    if(land!=chooseLanding)return false;
    auto q=p.moved(1,m);
    if(q.checked(1))return false;
    return !reply(q,d-land,n-1);
  }))return false;
 }
 return true;
}

struct Route{
 M response;U need;
};
vector<Route> lines[32];
// Candidate replies to an arrival on t. Recapture it or delete
// its square. Require a local continuation after moves outside the
// resulting core. Remember exactly which other destinations still
// need full-board search. Discarding a candidate cannot prove a win.
void calc(int stage){
 Home b(start);
 for(int j=0;j<stage;++j)b=b.go(plan[j].a,plan[j].b);
 U targets=group[stage];
 while(targets){
  int t=pop(targets);
  auto after=b.remove(t);
  U cap=b.from(t),men=after.o;
  auto visit=[&](int from,int to){
   auto q=after.go(from,to);
   if(!q.safe())return;
   U u=core&~q.pc[K],need=0;
   while(u){
    int i=pop(u);if(!Coverage::accept(q,3,i))need|=bit(i);
    if(__builtin_popcountll(need)>11)return;
   }
   if(!waits(q,0,[&](Home v){return Coverage::hold(v,3);}))return;
   M m{from,to,b.at(from),b.at(from)};
   lines[t].push_back({m,need});
  };
  core=half;
  while(cap)visit(pop(cap),t);
  core^=bit(t);
  while(men){
   int from=pop(men);U quiet=after.quiet(from);
   while(quiet)visit(from,pop(quiet));
  }
  core=half;
  stable_sort(lines[t].begin(),lines[t].end(),[](Route a,Route b){return __builtin_popcountll(a.need)<__builtin_popcountll(b.need);});
 }
}
U demonstrated=0,explicitSearch=0,total=0,leaves=0,failed=0;
bool actual(const Board&p,int t){
 for(auto [m,mask]:lines[t]){
  bool legal=p.each<0>(0,[&](M r){
   return r.a==m.a&&r.b==m.b&&r.t==m.t&&r.u==m.u;
  });
  assert(legal);
  auto q=p.moved(0,m);if(q.checked(0))continue;
  bool fails=q.each<0>(1,[&](M r){
   if(!(mask&bit(r.b)))return false;
   auto f=q.moved(1,r);if(f.checked(1))return false;
   return !reply(f,2,deep);
  });
  if(!fails)return true;
 }
 return false;
}

// White makes exactly goal non-landings followed by one landing.
// The first non-landing is compulsory in ordinary chess.
void test(const Board&p,int stage,int goal){
 if(stage<goal){
  p.each<0>(1,[&](M m){
   if(bit(m.b)&half){assert(stage>0);return false;}
   auto q=p.moved(1,m);
   if(q.checked(1))return false;
   // The entire path was checked by groups. Opposing pieces are outside.
   auto r=q.moved(0,plan[stage]);
   assert(!r.checked(0) && r.ep<0 && !(r.side[1]&half));
   test(r,stage+1,goal);
   return false;
  });
  return;
 }
 ++leaves;
 p.each<0>(1,[&](M m){
  if(!(bit(m.b)&half))return false;
  auto q=p.moved(1,m);
  if(q.checked(1))return false;
  ++total;
  if(!(bit(m.b)&group[stage])){++demonstrated;return false;}
  if(actual(q,m.b))return false;
  ++explicitSearch;
  // Further allowance is used only if the previous attempt failed.
  for(int n=1;n<=deep+1;++n)if(reply(q,3,n))return false;
  if(!failed)cerr<<"unverified first landing "<<m.uci()<<endl;
  ++failed;
  return false;
 });
}
int main(int argc,char**argv){
 if(argc!=2)return 2;
 int stage=atoi(argv[1]);
 if(stage<1||stage>5)return 2;
 deep=stage==5?1:(stage==2||stage==3?4:2);
 init();
 groups(stage);
 calc(stage);
 test(start,0,stage);
 cout<<"First landing on White turn "<<stage+1<<endl;
 cout<<"Outside prefixes "<<leaves<<endl;
 cout<<"First landings "<<total<<endl;
 cout<<"Direct local proof "<<demonstrated<<endl;
 cout<<"Partial local proof "<<total-demonstrated-explicitSearch<<endl;
 cout<<"Full-board fallback "<<explicitSearch<<endl;
 cout<<"Unverified "<<failed<<endl;
 return (!leaves||!total||failed)?1:0;
}
