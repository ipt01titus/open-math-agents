#define LATE_OMITTED
#include "exact4w.hpp"
using namespace Arrive;
const vector<M> setupPlan{{1,18,N,N},{11,19,P,P},{2,20,B,B},{6,21,N,N},{3,11,Q,Q}};
int turn,target,origin,kind,finish,depth;
vector<M> plan;
struct Group { Home b; int n=0,s=0,quota=0; vector<Board> row; };
map<array<int,4>,Group> groups;
long firsts=0,seconds[6]{},waitCount[6]{},last[6]{};
Board play(const Board&p,M m){
 if(!p.each<0>(0,[&](M x){return x.a==m.a&&x.b==m.b&&x.t==m.t&&x.u==m.u;}))abort();
 auto q=p.moved(0,m);if(q.checked(0)||q.ep>=0)abort();return q;
}
void scan(const Board&p,int j=0,int k=-1){
 p.each<0>(1,[&](M m){
   if(j<turn-1&&m.b<32)return false;
   if(j==turn-1&&(m.b!=target||(kind>=0&&m.t!=kind)))return false;
   auto q=p.moved(1,m);if(q.checked(1))return false;
   if(j<turn-1){scan(play(q,plan[j]),j+1);return false;}
   if(m.u!=m.t)abort();
   if(j==turn-1){
     if(!(p.side[0]&bit(m.b)))abort();
     ++firsts;
     if(j==finish-1)abort();
     scan(play(q,plan[j]),j+1,m.t);
   }else if(m.b<32){
     ++seconds[j];
     int n=3-!!(p.side[0]&bit(m.b));
     auto w=Exact::white(q,n);Home b(q);
     if(w.n!=1||w.a[0].t!=m.b||w.a[0].k!=m.t||p.side[1]&half)abort();
     auto &g=groups[{j,k,m.b,m.t}];
     if(g.row.empty()){g.b=b;g.n=w.n;g.s=w.s;g.quota=n;}
     else if(!(g.b==b)||g.n!=w.n||g.s!=w.s||g.quota!=n)abort();
     g.row.push_back(q);
   }else{
     ++waitCount[j];
     q=play(q,plan[j]);
     if(j+1==finish){++last[k];}
     else scan(q,j+1,k);
   }
   return false;
 });
}
int main(int argc,char**argv){
 if(argc!=6)return 2;
 init();turn=atoi(argv[1]);target=atoi(argv[2]);origin=atoi(argv[3]);kind=atoi(argv[4]);depth=atoi(argv[5]);finish=6;
 if(target!=8||kind<B||kind>Q||(origin!=18 && !(origin==0&&kind==B)))return 2;
 if(turn<3||turn>5||target<0||target>=32||kind<-1||kind>Q||depth<0||depth>2)return 2;
 plan.insert(plan.end(),setupPlan.begin(),setupPlan.begin()+turn-1);
 Home b(start);
 for(M m:plan)b=b.go(m.a,m.b);
 if(b.at(target)<0||b.at(target)==K||!(b.from(target)&bit(origin)))return 2;
 int k=b.at(origin);plan.push_back({origin,target,k,k});
 plan.insert(plan.end(),setupPlan.begin()+turn-1,setupPlan.end());
 // All testable recaptures here leave each remaining setup move available.
 if(plan.size()!=6)return 2;
 scan(start);
 cout<<"first "<<turn<<" "<<target<<" "<<origin<<" "<<kind<<" "<<firsts<<endl;
 if(!firsts)return 2;
 for(int j=turn;j<finish;j++)cout<<"stage "<<j+1<<" "<<seconds[j]<<" "<<waitCount[j]<<endl;
 b=Home(start);for(M m:plan)b=b.go(m.a,m.b);
 for(int k=0;k<6;k++)if(last[k]){
   auto w=White{}.add(Foe(target,k),true).drop(0);w.quota=3;
   if((target==8&&(origin==18&&(k==B||k==R||k==Q)||origin==0&&k==B)||target==14&&origin==5||target==15&&origin==7||target==21&&origin==12)
     && b==setup(0).go(origin,target)){
     cout<<"hold "<<k<<" "<<last[k]<<" REF"<<endl;continue;
   }
   bool ok=(b.at(0)==R&&(b.quiet(0)&bit(2))&&(b.go(0,2).quiet(2)&1)) && w.phase(b,5)&&w.phase(b.go(0,2),5);
   cout<<"hold "<<k<<" "<<last[k]<<" "<<(ok?"PASS":"OPEN")<<endl;if(!ok)return 1;
 }
 long local=0,exact=0,fail=0;
 for(const auto &[key,g]:groups){
   auto [j,k,t,x]=key;
   auto w=Exact::white(g.row.front(),g.quota);
   if(w.n!=1||w.a[0].t!=t||w.a[0].k!=x)abort();
   bool ok=w.answer(g.b,4,true);
   if(ok)local+=g.row.size();
   else{
     if(g.row.size()<=1000)for(const auto&q:g.row){if(!Exact::search(q,4,g.quota,depth)){++fail;cerr<<"failed "<<j<<" "<<k<<" "<<t<<" "<<x<<endl;break;}++exact;}
     else ++fail;
   }
   cout<<"group "<<j+1<<" "<<k<<" "<<t<<" "<<x<<" "<<g.row.size()<<" "<<(ok?"LOCAL":fail?"OPEN":"EXACT")<<endl;
   if(fail)return 1;
 }
 cout<<"result "<<firsts<<" "<<local<<" "<<exact<<" PASS"<<endl;
 return core!=half;
}
