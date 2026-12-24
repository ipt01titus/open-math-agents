// Check first arrivals on White turns 3, 4 and 5, one build per turn.
// Use the exact parameters from replay.sh. Before any White arrival,
// turn 5 is the only one of these which sees Black's fourth move.
// The choice of move ordering after the first arrival is independent.
// All three builds use a budget of five with a two-capture allowance.
#if !defined(TURN) || TURN < 3 || TURN > 5
#error Define TURN as 3, 4 or 5.
#endif
#if TURN == 4
#include "mix.hpp"
#else
#include "adv.hpp"
Home stage5,stage6;
#endif
int root;U explicitCount;
// Single digit = unconditional remaining entries. Otherwise the units
// digit includes the possible fifth and tens minus one is the number
// of remaining captures allowed before forfeiting that single extra unit.
// The call is only made on a White landing. The last move is included.
int sub(int d,bool cap){
 if(d<10)return d-1;
 int n=d/10-1-cap,r=d%10-1;
 if(n<0)return r-1;
 if(n>=r-1)return r;
 return (n+1)*10+r;
}
bool covered(Home b,int d,int t){
#if TURN == 4
 if(d<10)return Known::block(b,d,t);
#else
 if(d<10)return Coverage::accept(b,d,t);
#endif
 return Mix::block(b,d%10,d/10-1,t);
}
bool hold(Home b,int d){
#if TURN == 4
 if(d<10)return Known::keep(b,d);
#else
 if(d<10)return Coverage::hold(b,d);
#endif
 return Mix::win(b,d%10,d/10-1);
}
constexpr U half=0xffffffff;
#if TURN == 5
vector<M> plan{{1,18,N,N},{11,19,P,P},{2,20,B,B},{6,21,N,N},{3,11,Q,Q},{0,2,R,R},{8,16,P,P},{15,23,P,P},{7,6,R,R},{6,7,R,R}};
#else
vector<M> plan{{1,18,N,N},{11,19,P,P},{2,20,B,B},{3,11,Q,Q},{6,21,N,N},{0,2,R,R},{8,16,P,P},{15,23,P,P},{7,6,R,R},{6,7,R,R}};
#endif
U checks[60],multi[60],single[60],tries[60];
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
#if TURN == 4
  if(i==stage){
#else
  if(i==5)stage5=b;if(i==6)stage6=b;if(i==stage){
#endif
   U targets=core&~b.pc[K];
#if TURN == 5
   while(targets){int t=pop(targets);if(!Adv::block(b,5,2,t))group[i]|=bit(t);}
#else
   while(targets){int t=pop(targets);if(!covered(b,root,t))group[i]|=bit(t);}
#endif
  }
 }
 assert(one(b));
}
// A positive local answer is valid for arbitrarily many further
// attacking moves, up through d further landings.
bool raw(const Board&p,int d){
 if((p.side[0]&~half)||p.ep>=0)return false;
 Home b(p);
 core=half&~p.side[1];
 if(hold(b,d)){++checks[d];return true;}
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
#if TURN == 4
#else
 if(d==3)return Coverage::hold(b,d);
 if(d==34){
  U f=half&p.side[1];
  if(b==stage5||b==stage6){
   if(!f)return hold(b,d);
   if(__builtin_popcountll(f)==1){
    core=half;
    int i=fst(f);int k=0;while(!(p.pc[k]&f))k++;
    return Adv::stay(b,Foe(i,k),4,2);
   }
  }
 }
#endif
 Key k{b,core,d};
 auto it=quick.find(k);
 if(it!=quick.end())return it->second;
#if TURN == 4
 bool yes=(d%10<3||(Coverage::ok(b,2)&&(d%10<4||Known::check(b,3))))&&raw(p,d);
#else
 bool yes=(d%10<3||(Coverage::ok(b,2)&&(d%10<4||Coverage::ok(b,3))))&&raw(p,d);
#endif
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
#if TURN == 4
 ++tries[d];if(tries[d]%500000==0)cerr<<tries[d]<<" d "<<d<<" full "<<explicitCount<<" cpu "<<clock()*1./CLOCKS_PER_SEC<<endl;
#else
 ++tries[d];if(tries[d]%250000==0)cerr<<tries[d]<<" d "<<d<<" full "<<explicitCount<<" cpu "<<clock()*1./CLOCKS_PER_SEC<<endl;
#endif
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
    return !reply(q,land?sub(d,p.side[0]&bit(m.b)):d,n-1);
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
  auto after=b.remove(t);int d=sub(root,b.o&bit(t));
  U cap=b.from(t),men=after.o;
  auto visit=[&](int from,int to){
   auto q=after.go(from,to);
   if(!q.safe())return;
#if TURN == 4
   U u=core&~q.pc[K],need=0;
#else
   if(!waits(q,0,[&](Home v){return Coverage::ok(v,3)&&hold(v,d);}))return;U u=core&~q.pc[K],need=0;
#endif
   while(u){
    int i=pop(u);if(!covered(q,d,i))need|=bit(i);
    if(__builtin_popcountll(need)>11)return;
   }
#if TURN == 4
   if(!waits(q,0,[&](Home v){return hold(v,d);}))return;
#else

#endif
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
bool actual(const Board&p,int t,int d){
 for(auto [m,mask]:lines[t]){
  bool legal=p.each<0>(0,[&](M r){
   return r.a==m.a&&r.b==m.b&&r.t==m.t&&r.u==m.u;
  });
  assert(legal);
  auto q=p.moved(0,m);if(q.checked(0))continue;
  bool fails=q.each<0>(1,[&](M r){
   if(!(mask&bit(r.b)))return false;
   auto f=q.moved(1,r);if(f.checked(1))return false;
   return !reply(f,sub(d,q.side[0]&bit(r.b)),deep);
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
#if TURN == 5
 ++leaves;if(!(leaves%20000)||(stage<=2&&leaves%5==1)||(stage==3&&leaves%500==1)||(stage==4&&leaves%20000==1))cerr<<"leaves "<<leaves<<" full "<<explicitSearch<<" cpu "<<clock()*1./CLOCKS_PER_SEC<<endl;
#else
 ++leaves;if(!(leaves%20000)||(stage<=2&&leaves%5==1)||(stage==3&&leaves%500==1)||(stage==4&&leaves%5000==1))cerr<<"leaves "<<leaves<<" full "<<explicitSearch<<" cpu "<<clock()*1./CLOCKS_PER_SEC<<endl;
#endif
 p.each<0>(1,[&](M m){
  if(!(bit(m.b)&half))return false;
  auto q=p.moved(1,m);
  if(q.checked(1))return false;
  ++total;
#if TURN == 4
  if(!(bit(m.b)&group[stage])){++demonstrated;return false;}
#else
  if(goal<3)cerr<<total<<" "<<m.uci()<<" "<<clock()*1./CLOCKS_PER_SEC<<endl; if(!(bit(m.b)&group[stage])){++demonstrated;return false;}
#endif
  int d=sub(root,p.side[0]&bit(m.b)); if(actual(q,m.b,d))return false;
  ++explicitSearch;++explicitCount;
  // Further allowance is used only if the previous attempt failed.
#if TURN == 3
  for(int n=stage==1?4:1;n<=deep+1;++n)if(reply(q,d,n))return false;
  cerr<<"unverified first landing "<<m.uci()<<endl;
  ++failed; if(failed>8)exit(1);
#elif TURN == 4
  for(int n=1;n<=deep+1;++n)if(reply(q,d,n))return false;
  if(!failed)cerr<<"unverified first landing "<<m.uci()<<endl;
  ++failed; if(failed>8)exit(1);
#else
  for(int n=1;n<=deep+(m.b==31?2:1);++n)if(reply(q,d,n))return false;
  cerr<<"unverified first landing "<<m.uci()<<endl;
  ++failed; if(failed>250)exit(1);
#endif
  return false;
 });
}
int main(int argc,char**argv){
 if(argc<3)return 2;root=15+10*atoi(argv[2]);
 int stage=atoi(argv[1]);
#if TURN == 5
 if(stage!=4||root!=35)return 2;
#else
 if(stage<1||stage>5)return 2;
#endif
 deep=stage==5?1:(stage==2||stage==3?4:2);
 init();
 if(argc>3)deep=atoi(argv[3]);groups(stage);cerr<<"groups "<<clock()*1./CLOCKS_PER_SEC<<endl;
 calc(stage);cerr<<"calc "<<clock()*1./CLOCKS_PER_SEC<<endl;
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

