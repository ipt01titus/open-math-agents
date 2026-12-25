#include "verifyt.hpp"
// 4.xe6 fxe6 followed by a second landing on turn five.
// Keep the exact position and try one extra concrete move on each side.
using namespace Reserves;
vector<M> plan{{1,18,N,N},{11,19,P,P},{2,20,B,B},{13,20,P,P}};
double timer(){return (double)clock()/CLOCKS_PER_SEC;}
vector<Board> rows[6][32][6];
int first[6];
void scan(const Board&p,int j=0,int invader=-1){
 p.each<0>(1,[&](M x){
   auto q=p.moved(1,x);
   if(q.checked(1))return false;
   if(j<3){if(x.b<32)return false;}
   else if(j==3){
     if(x.b!=20)return false;
     ++first[x.u];
     if(x.u==P||x.u==K||!(p.side[0]&bit(20)))abort();
     invader=x.u;
   }else{
     if(x.b<32)rows[invader][x.b][x.u].push_back(q);
     return false;
   }
   auto m=plan.at(j);
   if(!q.each<0>(0,[&](M y){return y.a==m.a&&y.b==m.b&&y.t==m.t&&y.u==m.u;}))abort();
   auto r=q.moved(0,m);
   if(r.checked(0)||r.ep>=0)abort();
   scan(r,j+1,invader);
   return false;
 });
}
bool answer(const Board&q,int quota){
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
 init();
 scan(start);
 int gap=0;
 int lo=argc>1?atoi(argv[1]):0,hi=argc>2?atoi(argv[2]):32;
 int total=0;
 for(int s=lo;s<hi;s++)for(int x=0;x<6;x++)for(int k=0;k<6;k++){
   auto& row=rows[k][s][x];if(row.empty())continue;
   // The sixteen 4.Nxe6 fxe6 5.Qh5+ histories have a separate tactical proof.
   if(s==31&&x==Q&&k==N){if(row.size()!=16)abort(); continue;}
   cerr<<"try "<<s<<" "<<x<<" "<<k<<" "<<row.size()<<" @"<<timer()<<endl;
   int count=0;
   for(auto& q:row){
     int quota=2-!!(Home(start).go(1,18).go(11,19).go(2,20).go(13,20).o&bit(s));
     if(!answer(q,quota)){
       ++gap;
       cerr<<"Missing "<<s<<" "<<x<<" "<<k<<" "<<count<<" "<<row.size()<<" @"<<timer()<<endl;
       break;
     }
     ++count;
   }
   total+=count;
 }
 if(core!=half||gap)return 1;
 cout<<lo<<" "<<hi<<" second "<<total<<" nodes "<<Exact::steps<<" PASS"<<endl;
 return 0;
}
