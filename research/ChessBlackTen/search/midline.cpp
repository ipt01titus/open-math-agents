// Two exceptions in midb.cpp. Supply the ten integer arguments in midrun.sh.
#include "verifyt.hpp"
using namespace Reserves;
vector<M> plan{{1,18,N,N},{11,19,P,P},{2,20,B,B},{6,21,N,N},{3,11,Q,Q}};
double timer(){return (double)clock()/CLOCKS_PER_SEC;}
int stage,t,i,endJ,k0,s,k1,hint,depth,legal,from;
Board play(Board p,M m){
 if(!p.each<0>(0,[&](M x){return x.a==m.a&&x.b==m.b&&x.t==m.t&&x.u==m.u;}))abort();
 auto q=p.moved(0,m);
 if(q.checked(0)||q.ep>=0)abort();
 return q;
}
void scan(const Board&p,int j=0){
 p.each<0>(1,[&](M x){
   auto q=p.moved(1,x);
   if(q.checked(1))return false;
   if(j<stage){
     if(x.b>=32)scan(play(q,plan.at(j)),j+1);
   }else if(j==stage){
     if(x.b!=t||(k0>=0&&x.u!=k0))return false;
     if(x.u==P||x.u==K||!(p.side[0]&bit(t)))abort();
     auto b=Home(p);auto r=play(q,{i,t==9?1:t,b.at(i),b.at(i)});
     scan(r,j+1);
   }else if(x.b<32){
     if(x.b!=s||x.u!=k1||j!=endJ)return false;
     int quota=2-!!(p.side[0]&bit(s));
     ++legal;
     if(!q.each<0>(0,[&](M m){
       if(m.a!=from||m.b!=hint)return false;
       auto r=q.moved(0,m);
       if(r.checked(0)||r.ep>=0)return false;
       return Exact::trial(r,4,quota,depth);
     })){
       cerr<<"gap "<<legal<<" "<<Exact::steps<<" @"<<timer()<<endl;exit(1);
     }
     if(legal==1||legal%20==0)cerr<<"ok "<<legal<<" "<<Exact::steps<<" @"<<timer()<<endl;
   }else if(j<endJ){
     if(t==9&&x.a==9)abort();
     auto r=play(q,plan.at(j-1));
     scan(r,j+1);
   }
   return false;
 });
}
int main(int argc,char**argv){
 if(argc<11)return 2;
 init();
 stage=atoi(argv[1]);t=atoi(argv[2]);i=atoi(argv[3]);k0=atoi(argv[4]);endJ=atoi(argv[5]);s=atoi(argv[6]);k1=atoi(argv[7]);from=atoi(argv[8]);hint=atoi(argv[9]);depth=atoi(argv[10]);
 scan(start);
 if(!legal||core!=half)return 1;
 cout<<stage<<" "<<t<<" "<<i<<" "<<k0<<" "<<endJ<<" "<<s<<" "<<k1<<" "<<from<<" "<<hint<<" "<<depth<<" histories "<<legal<<" nodes "<<Exact::steps<<" PASS"<<endl;
 return 0;
}
