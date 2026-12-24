// Early first captures. Only an initial Rxe6 requires at most three
// White captures among the first four White landings.
// Include the directory containing reserves.hpp in the header search.
// Board coordinates reflect ranks. Black is side 0, White is side 1.
#include "reserves.hpp"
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
// Count every exterior White piece from the full position. With
// a nonpawn first landing and d>0, no promotion has yet been possible.
bool lateLocal(const Board&p,int d){
 if((p.side[0]&~half)||p.ep>=0||d<1||d>3)return false;
 core=half;
 Reserves::White w;
 U u=p.side[1];
 w.s=0;
 while(u){
   int t=pop(u),k=0;
   while(!(bit(t)&p.pc[k]))k++;
   if(t<32)w=w.add(Foe(t,k),false);
   else w.s+=Reserves::unit(Foe(t,k));
 }
 if(w.n>2)return false;
 return w.keep(Home(p),d);
}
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
 if(n==1)for(auto &[m,score,q]:rank)if(lateLocal(q,d))return true;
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


int goal,target;
Foe first;
int filter;
vector<M> follow;
bool played(const Board&,int);
vector<Board> done(1<<20);
U hits;
// The first capture was answered by immediate recapture, except in
// the two late b7 branches. In those branches recount all visible
// White men inside Black's half against the original reserve.
bool localSecond(const Board&p,bool need){
 core=half;
 Reserves::White w;
 if(target!=9||goal==2)w=w.add(first,true).drop(0);
 U u=p.side[1]&half;
 while(u){
   int t=pop(u),k=0;
   while(!(bit(t)&p.pc[k]))k++;
   w=w.add(Foe(t,k),true);
 }
 if(w.n>2||w.s<0)abort();
 static unordered_map<Key,bool,H> secondCache;
 Key slot{Home(p),core,w.key(3,false,need)};
 auto it=secondCache.find(slot);
 if(it==secondCache.end())it=secondCache.emplace(slot,w.answer(Home(p),3,need)).first;
 return it->second;
}
bool explore(const Board&p,int j){
 Board q;
 // A rook capture on f7 allows one more developing move, ...Ne5.
 bool extra=target==13&&first.k==R;
 M action=j==(int)follow.size()?M{18,28,N,N}:follow.at(j);
 if(target==2&&first.k==B&&action.a==2)action={2,20,Q,Q};
 if(!prescribed(p,action,q))return false;
 if((target!=9||goal==2)&&(q.side[1]&half))return false;
 if(j+1==(int)follow.size()+extra){
    core=half;
    Reserves::White w;
    // Account for the original intruder, either recaptured or
    // still visible on b7. A withdrawn intruder is back outside.
    if(target!=9||goal==2)w=w.add(first,true).drop(0);
    else if(intruder(q).t>=0)w=w.add(intruder(q),true);
    bool need=target==20&&first.k==R;
    static unordered_map<Key,bool,H> finalCache;
    Key k{Home(q),core,w.key(4,false,need)};
    auto it=finalCache.find(k);
    if(it==finalCache.end())it=finalCache.emplace(k,w.hold(Home(q),4,need)).first;
    if(!it->second)return false;
    ++terminals;
    return true;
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
       for(int n=0;n<=(target==18&&m.b==18&&m.t==B?5:4);n++)if((n==2&&localSecond(r,target==20&&first.k==R&&(q.side[0]&bit(m.b))&&(!Reserves::fourthTargets||(m.b==20&&m.t==N))))||reply(r,3,n)){ok=true;break;}
     }else ok=played(r,j+1);
     if(!ok&&land)cerr<<"Unproved second landing "<<path<<endl;
     path.resize(path.size()-4);
     return !ok;
   }))return false;
 }
 return true;
}
// Each cached position is after one White landing and before a Black
// move. The conditional flag is determined by the target (fixed in
// the current run) and the missing White rook in a recapture line.
bool played(const Board&p,int j){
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
   }else if(m.b==target&&(p.side[0]&bit(m.b))){
     // -2 omits rooks, -3 omits knights. A nonnegative filter
     // selects one specific type. -1 covers all types.
     if((filter>=0&&filter!=m.t)||(filter==-2&&m.t==R)||(filter==-3&&m.t==N)){path.resize(path.size()-4);return false;}
     first=intruder(q);
     ++firsts;
     if(!played(q,0)){
       ++failures;
       cerr<<"Unproved first landing "<<path<<endl;
     }
   }
   path.resize(path.size()-4);
   return false;
 });
}
int main(int argc,char**argv){
 if(argc!=3&&argc!=4)return 2;
 filter=argc>3?atoi(argv[3]):-1;
 init();goal=atoi(argv[1])-1;target=atoi(argv[2]);
#ifdef NARROW_E6
 if(target!=20||goal<3)return 2;
 Reserves::fourthTargets=bit(20);
#endif
 if(goal<2||goal>4||filter< -3||filter>K)return 2;
 if(target==9){
    if(goal==2){follow.push_back({2,9,B,B});follow.push_back({9,2,B,B});}
    else follow.push_back({0,2,R,R});
 }
 else if(target==2)follow.push_back({3,2,Q,Q});
 else if(target==13){follow.push_back({4,13,K,K});follow.push_back({13,4,K,K});}
 else if(target==8)follow.push_back({0,8,R,R});
 else if(target==14)follow.push_back({5,14,B,B});
 else if(target==20)follow.push_back({13,20,P,P});
 else if(target==21)follow.push_back({14,21,P,P});
 else if(target==12)follow.push_back({3,12,Q,Q});
 else if(target==18)follow.push_back({9,18,P,P});
 else return 2;
 if(goal==2&&target!=2)follow.push_back(plan[2]);
 if(goal<4)follow.push_back(plan[4]);
 if(target==12)follow.push_back({12,11,Q,Q});else if(target==2)follow.push_back({2,11,Q,Q});else follow.push_back(plan[3]);
 if((target==18||target==20)&&goal<4)swap(follow.back(),follow[follow.size()-2]);
 test(start,0);
 cout<<"Turn "<<goal+1<<" target "<<target<<" piece "<<filter<<" first "<<firsts
     <<" second "<<seconds<<" local "<<terminals<<" reuse "<<hits
     <<" unverified "<<failures<<endl;
 return (!firsts||!terminals||failures)?1:0;
}
