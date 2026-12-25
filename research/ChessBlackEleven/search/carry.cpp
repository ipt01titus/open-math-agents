#include "verifyt.hpp"
// First white entry on move two or three. Stay with the common plan
// up to ...Nf6 unless a second landing interrupts it. Those interruptions
// are verified separately. Check the nonuniform continuations of turn 5.
using namespace Reserves;
vector<M> plan{{1,18,N,N},{11,19,P,P},{2,20,B,B},{6,21,N,N},{3,11,Q,Q}};
int t;
long firsts[4],wait4[4],empty4[4],lower5,other5,exception6;
vector<Board> row[32];
Board play(const Board&p,M m){
 if(!p.each<0>(0,[&](M x){return x.a==m.a&&x.b==m.b&&x.t==m.t&&x.u==m.u;}))abort();
 auto q=p.moved(0,m);
 if(q.checked(0)||q.ep>=0)abort();
 return q;
}
void fifth(const Board&p,int k){
 p.each<0>(1,[&](M z){
   auto r=p.moved(1,z);
   if(r.checked(1))return false;
   if(z.u!=z.t)abort();
   if(z.b<32){
     if(t==31?set<int>{8,9,13,14,15,17,20,21}.count(z.b):z.b==20||z.b==9)
       row[z.b].push_back(r);
     else ++other5;
     return false;
   }
   ++lower5;
   auto u=play(r,plan.at(4));
   if(t!=31||z.a==31||(k!=B&&k!=Q))return false;
   u.each<0>(1,[&](M x){
     if(x.b!=20||(x.u!=N&&x.u!=R))return false;
     auto a=u.moved(1,x);
     if(a.checked(1))return false;
     ++exception6;
     if(!Exact::trial(play(a,{11,20,Q,Q}),4,2,1))exit(1);
     return false;
   });
   return false;
 });
}
void scan(const Board&p,int j=0,int n=0,int k=-1){
 p.each<0>(1,[&](M x){
   if(x.b<32&&(n||x.b!=t||j>=3))return false;
   auto q=p.moved(1,x);
   if(q.checked(1))return false;
   if(x.u!=x.t)abort();
   int l=n,f=k;
   if(x.b<32){
     if(p.side[0]&bit(t))abort();
     l=j+1;f=x.u;++firsts[l];
   }
   if(!l&&j>=2)return false;
   auto r=play(q,plan.at(j));
   if(j<3)scan(r,j+1,l,f);
   else{
     ++wait4[l];
     if(!(r.side[1]&half)){++empty4[l];return false;}
     if((r.side[1]&half)!=bit(t)||f==K)abort();
     fifth(r,f);
   }
   return false;
 });
}
bool answer(const Board&q,int s,int quota){
 for(int pass=0;pass<=3;pass++){
   if(q.each<0>(0,[&](M m){
     if(m.b>=32)return false;
     int rank=m.a==13&&m.b==20?0:m.a==0&&m.b==1&&s==9?0:
         (q.side[1]&bit(m.b))?1:m.a==3&&m.b==11?2:3;
     if(pass!=rank)return false;
     auto r=q.moved(0,m);
     if(r.checked(0)||r.ep>=0)return false;
     return Exact::trial(r,4,quota,1);
   }))return true;
 }
 return false;
}
int main(int argc,char**argv){
 if(argc!=2)return 2;
 init();t=atoi(argv[1]);
 if(!set<int>{27,28,29,31}.count(t))return 2;
 scan(start);
 Home b(start);
 for(int j=0;j<4;j++)b=b.go(plan[j].a,plan[j].b);
 cout<<t;
 for(int n:{2,3})cout<<" "<<firsts[n]<<" "<<wait4[n]<<" "<<empty4[n];
 cout<<" "<<lower5<<" "<<other5<<" "<<exception6<<endl;
 for(int s=0;s<32;++s)if(!row[s].empty()){
    cerr<<t<<" "<<s<<" "<<row[s].size()<<" @"<<clock()*1e-6<<endl;
    int n=0;
    for(const auto&q:row[s]){
      if(!answer(q,s,3-!!(b.o&bit(s)))){cerr<<"gap "<<s<<" "<<n<<endl;return 1;}
      ++n;
    }
    cout<<t<<" "<<s<<" "<<n<<endl;
 }
 if(!firsts[2]||!firsts[3]||core!=half)return 1;
 cout<<t<<" PASS"<<endl;
}
