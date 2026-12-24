#include "coverage.hpp"

// A sufficient test for the first three White destinations on ranks 5-8.
// The first two White moves and the first Black reply are checked in main.
// Any failed constructive shortcut returns to full search or fails the test.
constexpr U half=0xffffffff;
U checks[6]{};
// An en passant target or a defender outside the zone blocks this shortcut.
bool qualifies(const Board&p,int d){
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
bool enter(Board p,int d,int n);
// At budget zero only immediate checkmate matters. Remaining legal moves are screened for king safety.
bool reply(Board p,int d,int n){
 if(d==0)return !p.checked(0)||p.each<0>(0,[&](M r){return !p.moved(0,r).checked(0);});
 vector<pair<int,M>> rank;
 p.each<0>(0,[&](M r){
  if(!(bit(r.b)&half))return false;
  auto q=p.moved(0,r);
  if(q.checked(0))return false;
  int i=r.a*64+r.b;
  int score=(bit(r.b)&p.side[1])?-1:i==6*64+21?0:i==10*64+26?1:i==12*64+20?2:i==5*64+19?3:4;
  rank.push_back({score,r});return false;
 });
 stable_sort(rank.begin(),rank.end(),[](auto x,auto y){return x.first<y.first;});
 if(n>0)for(auto [_,r]:rank){if(enter(p.moved(0,r),d,n))return true;}
 else for(auto [_,r]:rank){if(qualifies(p.moved(0,r),d))return true;}
 return false;
}
// Enumerate every legal White move, taking landings first.
bool enter(Board p,int d,int n){
 if(qualifies(p,d))return true;
 if(n==0)return false;
 for(int k=0;k<2;k++){
  if(p.each<0>(1,[&](M m){
    bool land=bit(m.b)&half;
    if(land==(k==1))return false;
    auto q=p.moved(1,m);
    if(q.checked(1))return false;
    return !reply(q,d-land,n-1);
  }))return false;
 }
 return true;
}

int main(){
 init();
 vector<M> openings;start.each<0>(1,[&](M m){openings.push_back(m);return false;});
 if(openings.size()!=20)abort();
 size_t all=0;
 for(auto m:openings){
  auto p=start.moved(1,m);
  if(p.checked(1)||(bit(m.b)&half))abort();
  Board q{};
  bool first=p.each<0>(0,[&](M r){
   if(r.uci()!="g1f3")return false;
   q=p.moved(0,r);return !q.checked(0);
  });
  if(!first)abort();
  int passed=0,total=0;
  q.each<0>(1,[&](M r){
   auto next=q.moved(1,r);if(next.checked(1))return false;
   int remaining=3-int(bool(bit(r.b)&half));
   if(reply(next,remaining,2))++passed;
   ++total;
   return false;
  });
  cout<<m.uci()<<" "<<passed<<"/"<<total<<endl;
  if(!total||passed!=total)return 1;
  all+=passed;
 }
 cout<<"success "<<all<<" prefixes"<<endl;
 cout<<"ordinary local certificates for budgets 1, 2, 3: "<<checks[1]<<" "<<checks[2]<<" "<<checks[3]<<endl;
 cout<<"last-entry certificates with one intruder: "<<checks[0]<<endl;
}
