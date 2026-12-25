#include "alert3.hpp"
// After 4.Qxf7+ or 4.Rxf7, handle selected second arrivals
// with full positions before returning to the material ledger.
namespace Regain{
using Reserves::White;
int kind,desired;
long paths=0,steps=0;
vector<M> plan{{1,18,N,N},{11,19,P,P},{2,20,B,B},{20,13,B,B}};
White white(const Board&p,int n){
 White z; z.quota=n; z.s=0;
 U o=p.side[1];
 while(o){
   int i=pop(o),k=0;
   while(!(bit(i)&p.pc[k]))k++;
   Foe a(i,k);
   if(i<32)z=z.add(a,false);
   else z.s+=Reserves::unit(a);
 }
 return z;
}
bool trial(const Board&p,int d,int n,int more);
bool search(const Board&p,int d,int n,int more){
 ++steps;
 if(!d)return !p.checked(0)||p.each<0>(0,[&](M r){return !p.moved(0,r).checked(0);});
 auto w=white(p,n);
 auto b=Home(p);
 if(d==4 && more>0){
    for(auto [i,t]:vector<pair<int,int>>{{12,20},{13,4},{6,21},{3,11}}){
      if(!p.each<0>(0,[&](M z){return z.a==i&&z.b==t;}))continue;
      auto q=p.moved(0,{i,t,b.at(i),b.at(i)});
      if(q.checked(0)||q.ep>=0)continue;
      if(trial(q,d,n,more-1))return true;
    }
  }
  if(w.n<=2&&w.answer(b,d,true))return true;
 if(!more)return false;
 return p.each<0>(0,[&](M m){
    if(m.b>=32)return false;
    auto q=p.moved(0,m);
    if(q.ep>=0||q.checked(0))return false;
    if(!(bit(m.b)&p.side[1])&&m.t!=K&&m.a!=2&&m.a!=6&&m.a!=14&&m.a!=3)return false;
    return trial(q,d,n,more-1);
 });
}
bool trial(const Board&p,int d,int n,int more){
 for(int i=1;i>=0;i--){
  if(p.each<0>(1,[&](M m){
    if((m.b<32)!=i)return false;
    auto q=p.moved(1,m);
    if(q.checked(1))return false;
    int a=!!(p.side[0]&bit(m.b));
    if(a>n)return false;
    if(m.u!=m.t)return true;
    bool passed=search(q,d-i,n-a,more);

    return !passed;
  }))return false;
 }
 return true;
}

Board play(const Board&p,M m){
 if(!p.each<0>(0,[&](M x){return x.a==m.a&&x.b==m.b&&x.t==m.t&&x.u==m.u;}))abort();
 auto q=p.moved(0,m);
 if(q.checked(0)||q.ep>=0)abort();
 return q;
}
int more;
void scan(const Board&p,int j=0){
 p.each<0>(1,[&](M m){
  auto q=p.moved(1,m);
  if(q.checked(1))return false;
  if(j<3){
    if(m.b>=32)scan(play(q,plan.at(j)),j+1);
  }else if(j==3){
    if(m.b==13&&m.u==kind)scan(play(q,plan.at(j)),4);
  }else if(desired==21){
    if(j==4){
      if(m.b>=32)scan(play(q,{6,21,N,N}),5);
    }else if(m.b==21&&m.u==N){
      ++paths;
      if(!search(q,4,1,more+1))exit(1);
    }
  }else if(m.b==desired&&m.u==(kind==R?P:B)){
    ++paths;
    if(kind==Q){
      auto r=play(q,{4,13,K,K});
      if(!trial(r,4,1,more))exit(1);
    }else{
      auto r=play(q,{6,21,N,N});
      if(!trial(r,4,2,more))exit(1);
    }
  }
  return false;
 });
}
}
int main(int argc,char**argv){
 if(argc!=3)return 2;
 init();using namespace Regain;
 desired=atoi(argv[1]);more=atoi(argv[2]);kind=desired<=21?Q:R;
 if(desired!=13&&desired!=21&&desired!=24&&desired!=31)return 2;
 scan(start);
 if(paths!=(desired==21?3:kind==Q?4:1)||core!=0xffffffff)return 1;
 cout<<desired<<" "<<more<<" "<<paths<<" "<<steps<<" PASS"<<endl;
 return 0;
}
