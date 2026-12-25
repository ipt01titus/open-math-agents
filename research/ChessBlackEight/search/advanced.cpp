#include "advanced.hpp"
using namespace PawnRun;
vector<M> plan{{1,18,N,N},{11,19,P,P},{2,20,B,B},{6,21,N,N},{3,11,Q,Q},{0,2,R,R}};
White white(const Board&p){
 White w;
 w.s=0;
 U u=p.side[1];
 while(u){
  int t=pop(u),k=0;
  while(!(bit(t)&p.pc[k]))k++;
  if(t<32)w=w.add(Foe(t,k),false);
  else w.s+=unit(Foe(t,k));
 }
 return w;
}
long counts[8];
string path;
bool hand(const Board&p,int d){
 if((p.side[0]&~half)||p.ep>=0||p.checked(0))return false;
 White w=white(p);
 Home b(p);

 static unordered_map<Key,bool,H> table;
 if(w.n>2)return w.hold(b,d);
 Key k{b,core,w.key(d,false)};
 auto it=table.find(k);
 if(it==table.end()){

    bool good=w.hold(b,d);
    it=table.emplace(k,good).first;
 }
 return it->second;
}
bool after(const Board&p,int d,int n,int stage);
// Exact White continuation until handoff, at most n more White turns.
// Exhausting the allowance never counts as success.
bool react(const Board&p,int d,int n,int stage,bool landed){

 if(!d||(landed&&white(p).done(d)))return !p.checked(0)||p.each<0>(0,[&](M r){return !p.moved(0,r).checked(0);});
 struct Rated{int rank;M m;Board q;};
 vector<Rated> v;
 p.each<0>(0,[&](M m){
  if(m.b>=32)return false;
  auto q=p.moved(0,m);
  if(q.checked(0)||q.ep>=0)return false;
  int rank=(p.side[1]&bit(m.b))?-1:100;
  for(int j=0;j<int(plan.size());j++)
   if(plan[j].a==m.a&&plan[j].b==m.b)rank=j;
  v.push_back({rank,m,q});
  return false;
 });
 stable_sort(v.begin(),v.end(),[](auto&x,auto&y){return x.rank<y.rank;});
 for(auto &[rank,m,q]:v){
  if(d==5&&stage<=1)break;
  if(rank>=100&&d>=5&&n>0)break;
  if(hand(q,d))return true;
 }
 if(n>0)for(auto &[rank,m,q]:v){
  path+=m.uci();
  bool yes=after(q,d,n-1,stage+1);
  path.resize(path.size()-4);
  if(yes)return true;
 }

 return false;
}
bool after(const Board&p,int d,int n,int stage){
 for(int pass=0;pass<2;pass++){
  if(p.each<0>(1,[&](M m){
    bool land=m.b<32;
    if(land!=(pass==0))return false;
    auto q=p.moved(1,m);
    if(q.checked(1))return false;
    if(m.t==P&&((m.b<16&&d>=3)||(m.t!=m.u&&d>=2)))return true;
    path+=m.uci();
    bool ok=react(q,d-land,n,stage,land);
    path.resize(path.size()-4);
    return !ok;
  }))return false;
 }
 return true;
}
bool early(const Board&p,int stage,int first,int maxn){
 return !p.each<0>(1,[&](M m){
   auto q=p.moved(1,m);
   if(q.checked(1))return false;
   path+=m.uci();
   bool ok=true;
   if(m.b<32){
    if(stage==first){
     ++counts[stage];
     ok=react(q,5,maxn,stage,true);
     if(!ok)cerr<<"Failed reflected line "<<path<<endl;
    }
   }else if(stage<first){
     M r=plan[stage];
     if(!q.each<0>(0,[&](M x){return x.a==r.a&&x.b==r.b&&x.t==r.t&&x.u==r.u;}))abort();
     auto a=q.moved(0,r);
     if(a.checked(0)||a.ep>=0)abort();
     path+=r.uci();
     ok=early(a,stage+1,first,maxn);
     path.resize(path.size()-4);
   }
   path.resize(path.size()-4);
   return !ok;
 });
}
// No landing before Black completes the fourth move. Verify that
// the fixed sequence and both directions of the rook shuttle are safe.
// At stages 4, 5 and 6 phase handles every possible first arrival.
bool late(){
 Home b(start);
 for(int j=0;j<6;++j){
   if(!b.safe())return false;
   if(j>=4&&!White{}.phase(b,6))return false;
   M m=plan[j];
   if(b.at(m.a)!=m.t||!(b.quiet(m.a)&bit(m.b)))return false;
   auto c=b.go(m.a,m.b);
   if(j==5&&(!(c.quiet(2)&bit(0))||!(c.go(2,0)==b)))return false;
   b=c;
 }
 return White{}.phase(b,6);
}
int main(){
 init();
 if(core!=half)return 1;
 const long expected[]={0,24,1006,32221};
 for(int j=1;j<=3;++j){
   if(!early(start,0,j,3)||counts[j]!=expected[j]||core!=half)return 1;
   cout<<"First landing on White turn "<<j+1<<", histories "<<counts[j]<<", PASS"<<endl;
 }
 if(!late()||core!=half)return 1;
 cout<<"First landing from turn 5, all three phases and both rook directions, PASS"<<endl;
}
