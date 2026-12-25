#include "ext.hpp"
// Full-board search for selected first landings on turn two and three.
// On every local handoff the count n covers ALL remaining captures.
// The move order and early black pruning can only lose certificates.

constexpr U half=0xffffffff;
vector<M> plan{{1,18,N,N},{11,19,P,P},{2,20,B,B},{6,21,N,N},{3,11,Q,Q},{0,2,R,R},{8,16,P,P},{7,6,R,R},{13,4,K,K},{2,11,B,B},{11,20,B,B},{14,22,P,P},{9,2,B,B},{14,30,P,P},{12,20,P,P},{6,12,N,N},{14,21,P,P},{13,20,P,P},{3,12,Q,Q},{2,29,B,B},{14,23,P,P},{4,13,K,K}};
int goal;

int histories=0,passed=0,firstHits=0;
// The main cache depends only on Black pieces, fixed
// core and counters. The unobserved board can be changed arbitrarily.
unordered_map<Key,bool,H> localmemo;
unordered_map<Key,M,H> hints;
struct Item {Board p;int d,n,k,ok;};
vector<Item> exact(1<<18);

// In singlememo the key also identifies the retained White piece.
unordered_map<Key,bool,H> singlememo;
bool proved(const Board&p,int d,int n,int level){
 if((p.side[0]&~half)||p.ep>=0)return false;
 if(d>=5&&n>=2&&level<5)return false;
 if(d>=5&&n>=1&&level<3)return false;
 Home b(p);
 core=half&~p.side[1];
 auto main=[&](){
   if(d==1&&n)return Known::keep(b,1);
   if(n>0&&!one(b))return false;
   if(n==0&&!b.safe())return false;
   Key key{b,core,10*d+n};
   auto it=localmemo.find(key);
   if(it!=localmemo.end())return it->second;
   if(goal==3&&d>=3&&n>0&&!Coverage::ok(b,2))return false;
   if(goal==2&&d>=4&&n>0&&level<=3&&!Coverage::ok(b,2))return false;
   if(goal==3&&d>=4&&n>=2&&level<5&&!Known::check(b,3))return false;
   bool ok=Extend::hold(b,d,min(n,d));
   localmemo.emplace(key,ok);
   return ok;
 };
 if(main())return true;
 if(d==1||!n||(d>=4&&level<(goal==3?5:4)))return false;
 U white=p.side[1]&half;
 while(white){
   int i=pop(white);
   int k=0;
   while(!(bit(i)&p.pc[k]))k++;
   Foe w(i,k);
   U old=core;core|=bit(i);
   bool ok=false;
   if(one(b,w)){
    Key key{b,core,100*(6*i+k)+10*d+n};
    auto it=singlememo.find(key);
    if(it!=singlememo.end())ok=it->second;
    else{
      ok=Extend::stay(b,w,d,min(n,d));singlememo.emplace(key,ok);
    }
   }
   core=old;if(ok)return true;
 }
 return false;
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
   if(score==100&&d>=4)continue;
   if(goal==3&&k>0&&d==5&&n==2&&level<5)continue;
   if(goal==3&&k==0&&d==5&&n==2&&score>5)break;
   if(d>=4&&k>0&&score>=6)continue;
   if(proved(q,d,n,level)){hints[key]=m;return true;}
 }
 if(!k)return false;
 for(auto &[m,score,q]:rank){
  if(score>=6)break;
  if(goal==3&&d==5&&n==2&&score>4)break;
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
// Captures count even on the last landing.
bool visit(const Board&p,int d,int n,int k,int level){
 for(int i=0;i<2;i++){
  if(p.each<0>(1,[&](M m){
    bool land=bit(m.b)&half;
    if(land!=(i==1))return false;
    bool cap=(p.side[0]&bit(m.b))||(m.t==P&&p.ep==m.b);
    int a=land&&cap;
    if(a&&!n)return false;
    auto q=p.moved(1,m);
    if(q.checked(1))return false;
    return !prove(q,d-land,n-a,k-1,level);
  }))return false;
 }
 return true;
}
string real(M m){
 m.a^=56; m.b^=56;
 return m.uci();
}
void first(const Board&p,int j,string path=""){
 p.each<0>(1,[&](M m){
   auto q=p.moved(1,m);if(q.checked(1))return false;
   if(m.b<32){
    if(j!=goal)return false;
    ++histories;
    bool cap=bit(m.b)&p.side[0];
    int depth=(j==2?4:2);
    // For turn two, this run targets destinations a5 and b5, Nd5 and moves of the bishop from c1.
    if(j==2&&m.b!=24&&m.b!=25&&m.a!=58&&!(m.t==N&&m.b==27))return false;
    if(prove(q,5,2-cap,depth,j)){
      ++passed;firstHits+=cap;
      cout<<path<<real(m)<<endl;
    }
   }else if(j<goal){
    auto r=plan[j-1];if(!q.each<0>(0,[&](M x){return x.a==r.a&&x.b==r.b&&x.t==r.t&&x.u==r.u;}))abort();
    q=q.moved(0,r);if(q.checked(0)||q.ep>=0)abort();
    first(q,j+1,path+real(m)+" "+real(r)+" ");
   }
   return false;
 });
}
int main(int argc,char**argv){
 if(argc!=2)return 2;
 init();goal=atoi(argv[1]);
 if(goal!=2&&goal!=3)return 2;
 first(start,1);
 cout<<"Turn "<<goal<<", total histories "<<histories<<", two captures proved "<<passed<<", of which first hits "<<firstHits<<endl;
 return histories!=(goal==2?24:1006)||passed!=(goal==2?9:659)||firstHits!=(goal==2?0:27);
}
