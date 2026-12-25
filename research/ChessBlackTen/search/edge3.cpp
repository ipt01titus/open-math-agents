
#include "verifyt.hpp"
// Quiet first landing on turn three. Play ...Be6 and test every fourth
// White move. A return to the lower board, or any other lower move, is
// met by ...Nf6 and leads to pre.cpp with target t omitted.
using namespace Reserves;
vector<M> plan{{1,18,N,N},{11,19,P,P},{2,20,B,B},{6,21,N,N}};
int t;
long firsts,waitcount,moved;
vector<Board> row[32][6];
Board play(Board p,M m){
 if(!p.each<0>(0,[&](M x){return x.a==m.a&&x.b==m.b&&x.t==m.t&&x.u==m.u;}))abort();
 auto q=p.moved(0,m);
 if(q.checked(0)||q.ep>=0)abort();
 return q;
}
void scan(const Board&p,int j=0){
 p.each<0>(1,[&](M x){
   if(j<2&&x.b<32)return false;
   if(j==2&&x.b!=t)return false;
   auto q=p.moved(1,x);
   if(q.checked(1))return false;
   if(x.u!=x.t)abort();
   if(j<3){
     if(j==2){if(p.side[0]&bit(t))abort();++firsts;}
     scan(play(q,plan.at(j)),j+1);
   }else if(x.b<32){
     if(x.b==4||x.b==t)abort();
     row[x.b][x.u].push_back(q);
   }else{
     play(q,plan.at(3));
     ++waitcount;
     if(x.a==t)++moved;
   }
   return false;
 });
}
bool answer(const Board&q,int quota){
 auto b=Home(q);auto v=Exact::white(q,quota);
 if((q.side[1]&bit(31))&&v.n==2){
    for(auto m:vector<M>{{9,16,P,P},{6,23,N,N},{14,23,P,P}}){
       if(m.b!=t)continue;
       if(!q.each<0>(0,[&](M a){return a.a==m.a&&a.b==m.b&&a.t==m.t;}))continue;
       auto r=q.moved(0,m);
       if(r.checked(0)||r.ep>=0)continue;
       cerr<<"trial "<<m.a<<" @"<<(double)clock()/CLOCKS_PER_SEC<<endl;
       if(Exact::trial(r,4,quota,0))return true;
    }
 }

 if((b.pc[N]&bit(6))&&(b.quiet(6,v.o)&bit(21))&&v.keep(b.go(6,21),4))return true;
 if(v.n==2&&(b.pc[N]&bit(6))&&(b.quiet(6,v.o)&bit(21))){
   int j=(v.a[0].t!=t);
   if(v.a[j].t!=t)abort();
   if(v.forget(j,[&](const White&z){return z.keep(b.go(6,21),4);}))return true;
 }
 if(v.answer(b,4))return true;
 for(int pass=0;pass<3;pass++){
   if(q.each<0>(0,[&](M m){
     if(m.b>=32)return false;
     int kind=(m.a==6&&m.b==21)?0:((q.side[1]&bit(m.b))?1:2);
     if(kind!=pass)return false;
     auto r=q.moved(0,m);
     if(r.ep>=0||r.checked(0))return false;
     return Exact::trial(r,4,quota,0);
   }))return true;
 }
 return false;
}
int main(int argc,char**argv){
 if(argc!=4)return 2;
 int lo=atoi(argv[2]),hi=atoi(argv[3]);if(lo<0||lo>=hi||hi>32)return 2;
 init();t=atoi(argv[1]);
 if(t!=16&&t!=23&&t!=24&&t!=25&&t!=26&&t!=30)return 2;
 scan(start);
 Home b(start);
 for(int j=0;j<3;j++)b=b.go(plan[j].a,plan[j].b);
 int n=0,gap=0;
 for(int s=lo;s<hi;++s)for(int x=0;x<6;++x){
   if(row[s][x].empty())continue;
   cerr<<s<<" "<<x<<" "<<row[s][x].size()<<" @"<<(double)clock()/CLOCKS_PER_SEC<<endl;
   int quota=3-!!(b.o&bit(s));
   for(const auto& q:row[s][x]){
     if(!answer(q,quota)){cerr<<"Missing "<<s<<" "<<x<<endl;gap++;break;}
     ++n;
   }
 }
 if(!firsts||gap||core!=half)return 1;
 cout<<lo<<" "<<hi<<" "<<t<<" Be6 "<<firsts<<" second "<<n<<" waits "<<waitcount<<" of which departures "<<moved<<" Nf6 PASS"<<endl;
}
