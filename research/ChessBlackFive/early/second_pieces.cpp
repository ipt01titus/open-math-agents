// First entry on White turn 2 by a non-pawn.
// Board coordinates reflect ranks. Black is side 0, White is side 1.
#include "../search/fixed.hpp"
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


// Concrete opening with d=3 exact fallback after a second landing.
// After a nonlanding we may stop with an empty half or a single tracked
// intruder. In either case the local proof must cover four more entries.
U firsts=0,seconds=0,terminals=0,failures=0;
string path;
bool prescribed(const Board&p,M m,Board&q){
 if(!p.each<0>(0,[&](M r){
   return m.a==r.a&&m.b==r.b&&m.t==r.t&&m.u==r.u;
 }))return false;
 q=p.moved(0,m);
 return !q.checked(0)&&q.ep<0;
}
Foe intruder(Board const&p){
 U w=half&p.side[1];
 if(!w)return {};
 if(__builtin_popcountll(w)!=1)abort();
 for(int t=0;t<6;t++)if(p.pc[t]&w)return Foe(fst(w),t);
 abort();
}
bool remaining(Board const&p,int stage){
 M a=plan[stage];
 Foe w=intruder(p);
 if(stage==5){
  if(w.t==27&&w.k==N)a={14,22,P,P};
  if(w.t==31&&w.k==Q)a={21,31,N,N};
  if(w.t==28&&w.k==N)a={18,28,N,N};
  if(w.t==30&&w.k==N)a={15,23,P,P};
 }
 if(stage==6){
   if(p.side[0]&p.pc[N]&bit(31))a={31,21,N,N};
   else if(p.side[0]&p.pc[N]&bit(28))a={28,18,N,N};
   else if(w.t==30)a={23,30,P,P};
   else a=plan[5];
 }
 if(stage==7)a={7,6,R,R};
 Board q;
 if(!prescribed(p,a,q))return false;
 if(stage>=4){
   core=half;
   Foe x=intruder(q);
   if(x.t<0?Known::keep(Home(q),4):Fixed::stay(Home(q),x,4)){
     ++terminals;
     return true;
   }
   if(stage==6&&(q.pc[P]&q.side[0]&bit(30))&&!(q.side[1]&half)){
     // ...hxg5 opens the h-file. Protect h8 explicitly for one ply,
     // then ...Rg8 achieves a shuttle-certified formation.
     Home b(q);
     if(!b.safe()||!(b.quiet(7)&bit(6))||b.at(7)!=R)return false;
     static bool proved=false;
     static Home templateHome;
     if(!proved){
       if(!Known::keep(b.go(7,6),4))return false;
       U targets=core&~b.pc[K]&~bit(7);
       while(targets)if(!Known::block(b,4,pop(targets)))return false;
       templateHome=b;
       proved=true;
     }
     if(!(b==templateHome))return false;
     if(q.each<0>(1,[&](M m){
       if(m.b!=7)return false;
       auto r=q.moved(1,m);
       if(r.checked(1))return false;
       ++seconds;
       for(int n=0;n<=4;n++)if(reply(r,3,n))return false;
       cerr<<"Unproved h8 incursion "<<path<<m.uci()<<endl;
       return true;
     }))return false;
     ++terminals;
     return true;
   }
   if(stage>=7)return false;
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
     ++seconds;
     ok=false;
     if(stage==2&&w.k==Q&&m.t==B&&m.b==20){
       Board v;
       if(prescribed(r,M{14,22,P,P},v))ok=enter(v,3,5);
     }
     if(!ok)for(int j=stage>=2?0:4;j<=4;j++)if(reply(r,3,j)){ok=true;break;}
    }else ok=remaining(r,stage+1);
    if(!ok&&land)cerr<<"Unproved second landing "<<path<<endl;
    path.resize(path.size()-4);
    return !ok;
  }))return false;
 }
 return true;
}
int main(int argc,char**argv){
 if(argc!=2)return 2;
 int batch=atoi(argv[1]);
 if(batch<1||batch>4)return 2;
 init();
 start.each<0>(1,[&](M m){
  auto q=start.moved(1,m);
  if(q.checked(1))return false;
  Board r;
  if((bit(m.b)&half)||!prescribed(q,plan[0],r)){
   ++failures;return false;
  }
  r.each<0>(1,[&](M n){
    if(!(bit(n.b)&half)||n.t==P)return false;
    auto f=r.moved(1,n);
    if(f.checked(1))return false;
    int group=n.t==B?1:n.t==Q?2:n.t==N?(n.b==30?4:3):0;
    if(!group)++failures;
    if(group!=batch)return false;
    ++firsts;
    path=m.uci()+n.uci();
    bool ok=remaining(f,1);
    if(!ok)++failures;
    cout<<path<<" "<<(ok?"PASS":"INCOMPLETE")<<endl;
    return false;
  });
  return false;
 });
 cout<<"Non-pawn batch "<<batch<<endl;
 cout<<"First landings "<<firsts<<endl;
 cout<<"Second landings before the local proof "<<seconds<<endl;
 cout<<"Local proofs with four more entries "<<terminals<<endl;
 cout<<"Unverified "<<failures<<endl;
 return (!firsts||!terminals||failures)?1:0;
}
