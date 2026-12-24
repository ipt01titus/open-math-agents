// Early first entries on White turns 3–5. See the accompanying notes
// for the local theorems used at each transfer to a four-entry proof.
// Board coordinates reflect ranks. Black is side 0, White is side 1.
#include "fixed.hpp"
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

// Pair lists used at the transfer to the earlier geometric theorems.
// These checks concern the actual occupant after the last nonlanding.
bool immediate(Foe w){
 const int t=w.t;
 if(w.k==R)return t>=24||t==16||t==17||t==22||t==23;
 if(w.k==B||w.k==Q)return t==16||t==17||t==23||(t>=25&&t<=30);
 if(w.k==N)return t==17||t==24||t==25||t==26||t==31;
 if(w.k==K)return t==25||t==30;
 return false;
}
bool delayed(Foe w){
 const int t=w.t;
 if(w.k==B||w.k==Q)return t==22||t==24||t==31;
 if(w.k==N)return t==16||t==22||t==27||t==29;
 return false;
}
enum Group {Skip,Immediate,Delayed,Development,Recapture,Ne5,Ng5,Nh6};
int goal,batch;
Group choose(int stage,M m,bool capture){
 if(capture)return m.b==19||m.b==15?Recapture:Skip;
 if(m.t==P)return Skip; // previously verified separately
 Foe w(m.b,m.t);
 if(immediate(w))return Immediate;
 if(delayed(w))return Delayed;
 if((stage==2&&(m.b==11||m.b==20))||(stage<=3&&m.b==21))return Development;
 if(m.t==N&&m.b==28)return Ne5;
 if(m.t==N&&m.b==30)return Ng5;
 if(m.t==N&&m.b==23)return Nh6;
 cerr<<"Unknown first noncapture "<<m.uci()<<endl;
 abort();
}
Home standard,expected;
vector<M> follow;
void setup(const Board&p,Foe w){
 int t=w.t;
 expected=standard;
 follow.clear();
 if(batch==Development){
   if(t==11)follow={{2,11,B,B},{11,20,B,B},plan[4],plan[3]};
   if(t==20)follow={plan[2],plan[4],plan[3]};
   if(t==21&&goal==2)follow={plan[4],plan[2],plan[3]};
   if(t==21&&goal==3)follow={plan[4],plan[3]};
 }else if(batch==Recapture){
   M cap=t==19?M{10,19,P,P}:M{7,15,R,R};
   expected=expected.go(cap.a,cap.b);
   follow.push_back(cap);
   if(goal==2)follow.push_back(plan[2]);
   if(goal<4)follow.push_back(plan[4]);
   follow.push_back(plan[3]);
 }else if(goal==4)follow={plan[3]};
 else if(goal==3)follow={plan[3],plan[4]};
 else if(p.attacked(20,1)&&!(w.t==31&&w.k==Q&&(p.pc[B]&p.side[1]&bit(34))))
   follow={plan[4],plan[2],plan[3]};
 else follow={plan[2],plan[3],plan[4]};
 if(follow.empty())abort();
}
// After ...hxg5 count every legal White h8 incursion on the full board.
// The other targets and the quiet reply ...Rg8 have a uniform proof.
bool afterHxg5(const Board&q){
 core=half;
 Home b(q);
 if(!b.safe()||!(b.quiet(7)&bit(6))||b.at(7)!=R||(q.side[1]&half))return false;
 static bool proved=false;
 static Home sample;
 if(!proved){
   if(!Known::keep(b.go(7,6),4))return false;
   U targets=core&~b.pc[K]&~bit(7);
   while(targets)if(!Known::block(b,4,pop(targets)))return false;
   sample=b;
   proved=true;
 }
 if(!(b==sample))return false;
 if(q.each<0>(1,[&](M m){
   if(m.b!=7)return false;
   auto r=q.moved(1,m);
   if(r.checked(1))return false;
   ++seconds;
   for(int n=0;n<=4;n++)if(reply(r,3,n))return false;
   return true;
 }))return false;
 ++terminals;
 return true;
}
bool remaining(const Board&p,int j);
bool explore(const Board&p,int j){
 int extra=j-int(follow.size());
 Foe w=intruder(p);
 M a{};
 if(extra<0)a=follow.at(j);
 else if(batch==Delayed){
   // Black to play with the standard rook on a8. White's last move
   // may give Black an e.p. right, which is not used in the theorem.
   if(extra!=0||!(Home(p)==standard)||(p.ep>=0&&p.ep/8!=5))return false;
   if(w.t>=0&&!delayed(w))return false;
   // Empty half: rankproof.cpp with no optional attacker, ...Rc8.
   // Otherwise rankproof.cpp or extra.cpp in the a8 phase.
   ++terminals;
   return true;
 }else if(extra==0){
   if(w.t<0)a=plan[5];
   else if(batch==Ne5&&w.t==28)a={18,28,N,N};
   else if(batch==Ng5&&w.t==30)a={15,23,P,P};
   else if(batch==Nh6&&w.t==23)a={14,23,P,P};
   else return false;
 }else if(extra==1&&batch==Ne5)a={28,18,N,N};
 else if(extra==1&&batch==Ng5)a=w.t==30?M{23,30,P,P}:plan[5];
 else if(extra==1&&batch==Nh6)a={7,6,R,R};
 else if(extra==2&&batch==Nh6)a={6,22,R,R};
 else return false;

 Board q;
 if(!prescribed(p,a,q))return false;
 if(extra>=-1){
   core=half;
   Foe x=intruder(q);
   if(extra==-1){
     if(!(Home(q)==expected))return false;
     // Optional sources in turnfive.cpp permit an empty half.
     // The recapture cases instead use extra.cpp, pairProof.
     if(x.t<0){++terminals;return true;}
     if(batch==Immediate&&immediate(x)){++terminals;return true;}
     if(batch==Immediate||batch==Recapture||batch==Development)return false;
   }
   if(batch==Ne5||batch==Ng5||batch==Nh6){
     if(x.t<0?Known::keep(Home(q),4):Fixed::stay(Home(q),x,4)){
       ++terminals;return true;
     }
     if(extra==1&&batch==Ng5&&(q.pc[P]&q.side[0]&bit(30)))return afterHxg5(q);
   }
 }
 for(int z=0;z<2;z++){
   if(q.each<0>(1,[&](M m){
     bool land=bit(m.b)&half;
     if(land!=(z==0))return false;
     auto r=q.moved(1,m);
     if(r.checked(1))return false;
     path+=m.uci();
     bool ok=false;
     if(land){
       ++seconds;
       int limit=(goal==2&&j==0&&w.t==31&&w.k==Q&&m.t==B&&m.b==20)?5:4;
       for(int n=0;n<=limit;n++)if(reply(r,3,n)){ok=true;break;}
     }else ok=remaining(r,j+1);
     if(!ok&&land)cerr<<"Unproved second landing "<<path<<endl;
     path.resize(path.size()-4);
     return !ok;
   }))return false;
 }
 return true;
}
// A transposition reached with exactly one White landing and Black
// to move can reuse any proof covering four more landings. It need
// not use the same search plan. Success only, with full equality.
vector<Board> done(1<<20);
U hits=0;
bool remaining(const Board&p,int j){
 U h=p.side[0]^p.rights;h=h*0x9e3779b97f4a7c15ull+(p.side[1]^U(p.ep));for(auto v:p.pc)h=h*0x9e3779b97f4a7c15ull+v;h=(h^(h>>32))*0x9e3779b97f4a7c15ull;
 auto &e=done[h>>44];
 if(!memcmp(&e,&p,sizeof(Board))){++hits;return true;}
 if(!explore(p,j))return false;
 e=p;
 return true;
}
void test(const Board&p,int stage){
 p.each<0>(1,[&](M m){
   auto q=p.moved(1,m);
   if(q.checked(1))return false;
   path+=m.uci();
   if(stage<goal){
     if(!(bit(m.b)&half)){
       Board r;
       if(!prescribed(q,plan[stage==3?4:stage],r))abort();
       test(r,stage+1);
     }
   }else if((bit(m.b)&half)&&choose(stage,m,p.side[0]&bit(m.b))==batch){
     ++firsts;
     setup(q,intruder(q));
     if(!remaining(q,0)){
       ++failures;
       cerr<<"Unproved first landing "<<path<<endl;
     }
   }
   path.resize(path.size()-4);
   return false;
 });
}
int main(int argc,char**argv){
 if(argc!=3)return 2;
 init();goal=atoi(argv[1])-1;batch=atoi(argv[2]);
 if(goal<2||goal>4||batch<1||batch>7)return 2;
 standard=Home(start);
 for(int i=0;i<5;i++)standard=standard.go(plan[i].a,plan[i].b);
 test(start,0);
 cout<<"Turn "<<goal+1<<" batch "<<batch<<" first "<<firsts
     <<" second "<<seconds<<" local "<<terminals<<" reuse "<<hits
     <<" unverified "<<failures<<endl;
 return (!firsts||!terminals||failures)?1:0;
}
