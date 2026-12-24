// White's first entry is by a pawn on White turn 2, 3, 4 or 5.
// Use with ../optional/rankproof.cpp for the terminal class and all later pawn entries.
// Board coordinates reflect ranks. Black is side 0, White is side 1.
#include "../search/fast.hpp"
constexpr U half=0xffffffff;
vector<M> plan{{1,18,N,N},{11,19,P,P},{2,20,B,B},{3,11,Q,Q},{6,21,N,N},{0,2,R,R},{8,16,P,P},{15,23,P,P},{7,6,R,R},{6,7,R,R}};
// A positive local answer is valid for arbitrarily many further
// attacking moves, up through d further landings.
bool raw(const Board&p,int d){
 if((p.side[0]&~half)||p.ep>=0)return false;
 Home b(p);
 core=half&~p.side[1];
 if(Coverage::hold(b,d))return true;
 if(d==1){
  U enemies=half&p.side[1];
  while(enemies){int i=pop(enemies);
    int t=0;while(!(p.pc[t]&bit(i)))++t;
    core=(half&~p.side[1])|bit(i);
    if(Coverage::last(b,Foe(i,t)))return true;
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
 bool yes=(d<3||Coverage::ok(b,2))&&raw(p,d);
 if(quick.size()<900000)quick.emplace(k,yes);
 return yes;
}
// Search n further White moves. Before that limit Black must
// either achieve a local certificate or survive the last landing.
bool enter(const Board&p,int d,int n);

struct TEntry{Board p;int d,n,v;};
vector<TEntry> exact(1<<20);


struct Choice{M m;int score;Board q;};
unordered_map<Key,M,H> hints;
// Both heuristic tables may omit a solution but cannot certify one.
// Every suggested move is checked for legality and success in this position.
unordered_set<Key,H> lost;
bool search(const Board&p,int d,int n){
 if(d==0)return !p.checked(0)||p.each<0>(0,[&](M r){return !p.moved(0,r).checked(0);});
 Key key{Home(p),half&~p.side[1],d};
 if(!n&&d>=2&&lost.count(key))return false;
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
   return true;
 }
 if(!n){if(d>=2&&lost.size()<250000)lost.insert(key);return false;}
 for(auto &[m,score,q]:rank){if(enter(q,d,n)){
   if(hints.size()<200000)hints[key]=m;
   return true;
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


// Before the second landing, Black develops to a predetermined position.
// If White attacks e6 on turn 3 and a pawn has already entered, play
// 3...Nf6 4...Be6 5...Qd7. Otherwise play ...Be6 ...Qd7 ...Nf6.
Home target;
U prefixes=0,firsts=0,seconds=0,terminals=0,failures=0;
string path;
bool prescribed(const Board&p,M m,Board&q){
 if(!p.each<0>(0,[&](M r){
   return m.a==r.a&&m.b==r.b&&m.t==r.t&&m.u==r.u;
 }))return false;
 q=p.moved(0,m);
 return !q.checked(0)&&q.ep<0;
}
bool remaining(Board const&p,int stage){
 M a=plan[stage];
 if(stage==2&&p.attacked(20,1))a=plan[4];
 if(stage==3&&(p.side[0]&p.pc[N]&bit(21)))a=plan[2];
 if(stage==4&&(p.side[0]&p.pc[N]&bit(21)))a=plan[3];
 Board q;
 if(!prescribed(p,a,q))return false;
 if(stage==4){
   // Exactly one pawn on rank 5 in real coordinates. No other
   // intruder. The premise of ../optional/rankproof.cpp is satisfied.
   U enemies=half&q.side[1];
   ++terminals;
   return Home(q)==target&&__builtin_popcountll(enemies)==1&&
     (enemies&q.pc[P]&0xff000000ULL);
 }
 for(int z=0;z<2;z++){
  if(q.each<0>(1,[&](M m){
    bool land=bit(m.b)&half;
    if(land!=(z==0))return false;
    auto r=q.moved(1,m);
    if(r.checked(1))return false;
    path+=m.uci();
    bool ok;
    if(land){
     // The first pawn entry and this entry leave three more to defend.
     ++seconds;
     ok=false;
     for(int j=stage>=2?0:4;j<=4;j++)if(reply(r,3,j)){ok=true;break;}
    }else ok=remaining(r,stage+1);
    if(!ok&&land)cerr<<"Unproved second landing "<<path<<endl;
    path.resize(path.size()-4);
    return !ok;
  }))return false;
 }
 return true;
}
void test(const Board&p,int stage,int goal){
 if(stage<goal){
  p.each<0>(1,[&](M m){
   if(bit(m.b)&half){
    if(!stage)++failures;
    return false;
   }
   auto q=p.moved(1,m);
   if(q.checked(1))return false;
   Board r;
   if(!prescribed(q,plan[stage==3?4:stage],r)||(r.side[1]&half)){
    ++failures;return false;
   }
   path+=m.uci();
   test(r,stage+1,goal);
   path.resize(path.size()-4);
   return false;
  });
  return;
 }
 ++prefixes;
 p.each<0>(1,[&](M m){
  if(!(bit(m.b)&half)||m.t!=P)return false;
  auto q=p.moved(1,m);
  if(q.checked(1))return false;
  ++firsts;
  path+=m.uci();
  if(!remaining(q,stage)){
   cerr<<"Unproved first landing "<<path<<endl;
   ++failures;
  }
  path.resize(path.size()-4);
  return false;
 });
}
int main(int argc,char**argv){
 if(argc!=2)return 2;
 int turn=atoi(argv[1]);
 if(turn<2||turn>5)return 2;
 init();
 target=Home(start);
 for(int i=0;i<5;i++)target=target.go(plan[i].a,plan[i].b);
 test(start,0,turn-1);
 cout<<"First pawn landing on White turn "<<turn<<endl;
 cout<<"Nonlanding prefixes "<<prefixes<<endl;
 cout<<"First landings "<<firsts<<endl;
 cout<<"Second landings before the formation "<<seconds<<endl;
 cout<<"Reached the formation "<<terminals<<endl;
 cout<<"Unverified "<<failures<<endl;
 return (!prefixes||!firsts||!terminals||failures)?1:0;
}
