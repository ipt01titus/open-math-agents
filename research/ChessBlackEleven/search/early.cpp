
#include "trio.hpp"
// Quiet first landing on turn first. Follow the common plan until
// the second landing. Inspect that landing on turn stop+1. Lower moves
// lead to the next stage or to the separate post-Nf6 analysis.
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
int first,stop;
void scan(const Board&p,int j=0){
 p.each<0>(1,[&](M x){
   if(j<first-1&&x.b<32)return false;
   if(j==first-1&&x.b!=t)return false;
   auto q=p.moved(1,x);
   if(q.checked(1))return false;
   if(x.u!=x.t)abort();
   if(j==first-1){if(p.side[0]&bit(t))abort();++firsts;}
   if(j>=first&&x.b<32){
     if(j==stop)row[x.b][x.u].push_back(q);
     return false;
   }
   auto r=play(q,plan.at(j));
   if(j<stop)scan(r,j+1);
   else{
     ++waitcount;
     if(!(r.side[1]&bit(t)))++moved;
   }
   return false;
 });
}
bool answer(const Board&q,int quota){
 if(q.side[1]&bit(20)){
   if(q.each<0>(0,[&](M z){
     if(z.a!=13||z.b!=20)return false;
     auto r=q.moved(0,z);
     return !r.checked(0)&&r.ep<0&&Exact::trial(r,4,quota,2);
   }))return true;
 }
 for(int pass=0;pass<3;pass++){
   if(q.each<0>(0,[&](M m){
     if(m.b>=32)return false;
     int kind=(m.a==plan[stop].a&&m.b==plan[stop].b)?0:((q.side[1]&bit(m.b))?1:2);
     if(kind!=pass)return false;
     auto r=q.moved(0,m);
     if(r.ep>=0||r.checked(0))return false;
     return Exact::trial(r,4,quota,2);
   }))return true;
 }
 return false;
}
int main(int argc,char**argv){
 if(argc!=6)return 2;first=atoi(argv[4]);stop=atoi(argv[5]);if(first<2||stop<first||stop>3)return 2;
 int lo=atoi(argv[2]),hi=atoi(argv[3]);if(lo<0||lo>=hi||hi>32)return 2;
 init();t=atoi(argv[1]);
 if(t<16||t>=32)return 2;
 scan(start);
 Home b(start);
 for(int j=0;j<stop;j++)b=b.go(plan[j].a,plan[j].b);
 int n=0,gap=0;
 for(int s=lo;s<hi;++s)for(int x=0;x<6;++x){
   if(row[s][x].empty())continue;
   cerr<<s<<" "<<x<<" "<<row[s][x].size()<<" @"<<(double)clock()/CLOCKS_PER_SEC<<endl;
   int quota=3-!!(b.o&bit(s));
   for(const auto& q:row[s][x]){
     cerr<<"row "<<n<<" @"<<clock()*1e-6<<endl;if(!answer(q,quota)){cerr<<"Missing "<<s<<" "<<x<<endl;gap++;break;}
     ++n;
   }
 }
 if(!firsts||gap||core!=half)return 1;
 cout<<first<<" "<<stop<<" "<<lo<<" "<<hi<<" "<<t<<" first "<<firsts<<" second "<<n<<" waits "<<waitcount<<" of which departures "<<moved<<" PASS"<<endl;
 return 0;
}
