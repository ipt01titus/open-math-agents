#include "weight.hpp"

// Complete positions until we find a local certificate, from turn 2 or 3.

constexpr U half=0xffffffff;
vector<M> plan{{1,18,N,N},{11,19,P,P},{2,20,B,B},{6,21,N,N},{3,11,Q,Q},{0,2,R,R},{8,16,P,P},{7,6,R,R},{13,4,K,K},{2,11,B,B},{11,20,B,B},{14,22,P,P},{9,2,B,B},{14,30,P,P},{12,20,P,P},{6,12,N,N},{14,21,P,P},{13,20,P,P},{3,12,Q,Q},{2,29,B,B},{14,23,P,P},{4,13,K,K}};
int goal;
bool hard;
long cnt[6]{},failed[6]{},hits[6][3]{};
// A cached positive local result depends only on Black pieces, fixed
// core and counters. The unobserved board can be changed arbitrarily.
unordered_map<Key,bool,H> localmemo;
unordered_map<Key,M,H> hints;
struct Item {Board p;int d,n,k,ok;};
vector<Item> exact(1<<18);
bool proved(const Board&p,int d,int n,int level){
 if((p.side[0]&~half)||p.ep>=0)return false;
 Home b(p);
 core=half&~p.side[1];
 if(d==1&&n>=2)return Known::keep(b,1);
 if(n==2&&!one(b))return false;
 if(!b.safe())return false;
 Key key{b,core,10*d+n};
 auto it=localmemo.find(key);
 if(it!=localmemo.end())return it->second;
 if(d>=5&&n>0&&level<3)return false;
 if(d>=4&&n>0&&level<=3&&(!Coverage::ok(b,2)))return false;
 bool ok=Band::hold(b,d,n);
 localmemo.emplace(key,ok);
 return ok;
}
bool visit(const Board&p,int d,int n,int k,int level);
struct Choice{M m;int score;Board q;};
bool answer(const Board&p,int d,int n,int k,int level){

 if(d==0)return !p.checked(0)||p.each<0>(0,[&](M r){return !p.moved(0,r).checked(0);});
 Key key{Home(p),half&~p.side[1],10*d+n};
 auto it=hints.find(key);
 vector<Choice> rank;
 p.each<0>(0,[&](M r){
  if(!(bit(r.b)&half))return false;
  auto q=p.moved(0,r);
  if(q.checked(0))return false;
  int score=(bit(r.b)&p.side[1])?-1:100;
  for(size_t j=0;j<plan.size();++j)if(plan[j].a==r.a&&plan[j].b==r.b)score=j;
  if(it!=hints.end()&&it->second.a==r.a&&it->second.b==r.b)score=-2;
  rank.push_back({r,score,q});return false;
 });
 stable_sort(rank.begin(),rank.end(),[](auto const&x,auto const&y){return x.score<y.score;});
 for(auto &[m,score,q]:rank){
   if(score==100&&d>=4&&(!hard||k>0))continue;
   if(proved(q,d,n,level)){hints[key]=m;return true;}
 }
 if(!k)return false;
 for(auto &[m,score,q]:rank){
  if(score==100&&!hard)break;
  if(visit(q,d,n,k,level+1)){hints[key]=m;return true;}
 }
 return false;
}
// Transpositions require the complete board, both counters and a compatible
// allowance. A failed shortcut can only cause a pessimistic result.
bool prove(const Board&p,int d,int n,int k,int level){
 U h=p.side[0]^p.rights;h=h*0x9e3779b97f4a7c15ull+(p.side[1]^U(p.ep));for(auto v:p.pc)h=h*0x9e3779b97f4a7c15ull+v;h=(h^(h>>32))*0x9e3779b97f4a7c15ull;
 auto &e=exact[h>>46];
 if(d==e.d&&n==e.n&&!memcmp(&p,&e.p,sizeof(Board))&&(e.ok?e.k<=k:e.k>=k)){return e.ok;}
 bool yes=answer(p,d,n,k,level);e={p,d,n,k,yes};return yes;
}
// The same rule applies on the sixth landing. Every actual White
// reply within the selected budget is required before local handoff.
bool visit(const Board&p,int d,int n,int k,int level){
 for(int i=0;i<2;i++){
  if(p.each<0>(1,[&](M m){
    bool land=bit(m.b)&half;
    if(land!=(i==1))return false;
    bool cap=(p.side[0]&bit(m.b))||(m.t==P&&p.ep==m.b);
    int a=land&&cap?Band::price(m.b):0;
    if(a>n)return false;
    auto q=p.moved(1,m);
    if(q.checked(1))return false;
    return !prove(q,d-land,n-a,k-1,level);
  }))return false;
 }
 return true;
}
void first(const Board&p,int j,string path=""){
 p.each<0>(1,[&](M m){
   auto q=p.moved(1,m);if(q.checked(1))return false;
   if(m.b<32){
    if(j!=goal)return false;
    ++cnt[j];
    bool cap=bit(m.b)&p.side[0];
    int n=2-cap*Band::price(m.b);
    if(cap)++hits[j][2-n];
    hard=(j==2&&m.t==Q)||(j==3&&cap&&(m.b==13||m.b==2));
    int depth=hard?4:5-j;
    if(!prove(q,5,n,depth,j)){
      ++failed[j];cerr<<"Unproved reflected prefix "<<path<<m.uci()<<endl;
    }
   }else if(j<goal){
    auto r=plan[j-1];if(!q.each<0>(0,[&](M x){return x.a==r.a&&x.b==r.b&&x.t==r.t&&x.u==r.u;}))abort();
    q=q.moved(0,r);if(q.checked(0)||q.ep>=0)abort();
    first(q,j+1,path+m.uci()+" ");
   }
   return false;
 });
}
int main(int argc,char**argv){
 if(argc!=2)return 2;
 init(); goal=atoi(argv[1]);
 if(goal!=2&&goal!=3)return 2;
 first(start,1);
 cout<<"Turn "<<goal<<", first landings "<<cnt[goal]<<", capture counts by cost 0/1/2: "
     <<hits[goal][0]<<"/"<<hits[goal][1]<<"/"<<hits[goal][2]<<", unresolved "<<failed[goal]<<endl;
 return failed[goal]||cnt[goal]!=(goal==2?24:1006);
}
