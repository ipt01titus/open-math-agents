#include "verifyt.hpp"
// Universal concrete second moves for named targets after a quiet
// first landing. Exact::trial searches through a complete White turn
// before handing the position to the local proof.
using namespace Reserves;
vector<M> plan{{1,18,N,N},{11,19,P,P},{2,20,B,B},{6,21,N,N}};
int t,s,depth;
long roots;
vector<Board> row[6][6];
void scan(const Board&p,int j=0,int invader=-1){
 p.each<0>(1,[&](M x){
   if(j<3&&x.b<32)return false;
   if(j==3&&x.b!=t)return false;
   if(j==4&&x.b!=s)return false;
   auto q=p.moved(1,x);
   if(q.checked(1))return false;
   if(x.t!=x.u)abort();
   if(j==4){row[invader][x.u].push_back(q);return false;}
   if(j==3){
     if(p.side[0]&bit(t))abort();
     ++roots;invader=x.u;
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
 for(int pass=0;pass<=3;pass++){
   if(q.each<0>(0,[&](M m){
     if(m.b>=32)return false;
     int rank=m.a==13&&m.b==20?0:m.a==0&&m.b==1&&s==9?0:
         (q.side[1]&bit(m.b))?1:m.a==3&&m.b==11?2:3;
     if(pass!=rank)return false;
     auto r=q.moved(0,m);
     if(r.checked(0)||r.ep>=0)return false;
     return Exact::trial(r,4,quota,depth);
   }))return true;
 }
 return false;
}
int main(int argc,char**argv){
 if(argc!=4)return 2;
 init();t=atoi(argv[1]);s=atoi(argv[2]);depth=atoi(argv[3]);
 if(t<24||t>31||s<0||s>=32||s==t||depth<0||depth>2)return 2;
 scan(start);
 Home b(start);
 for(auto m:plan)b=b.go(m.a,m.b);
 int quota=3-!!(b.o&bit(s));
 int total=0;
 for(int k=0;k<6;k++)for(int x=0;x<6;x++){
   if(row[k][x].empty())continue;
   cerr<<"try "<<t<<" "<<s<<" "<<k<<" "<<x<<" "<<row[k][x].size()<<" @"<<(double)clock()/CLOCKS_PER_SEC<<endl;
   int count=0;
   for(auto& q:row[k][x]){
     if(!answer(q,quota)){cerr<<"gap "<<k<<" "<<x<<" "<<count<<endl;return 1;}
     ++count;
   }
   total+=count;
 }
 if(!roots||core!=half)return 1;
 cout<<t<<" "<<s<<" "<<depth<<" first "<<roots<<" second "<<total<<" nodes "<<Exact::steps<<" PASS"<<endl;
}
