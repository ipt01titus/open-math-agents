#define LATE_OMITTED
#include "exact4w.hpp"
using namespace Arrive;
vector<M> plan{{1,18,N,N},{11,19,P,P},{2,20,B,B},{6,21,N,N},{12,21,P,P},{3,11,Q,Q}};
vector<Board> row[6][6];
long firsts[6],seconds[6],waitsCount[6],sub[6][6];
Board play(const Board&p,M m){
 if(!p.each<0>(0,[&](M x){return x.a==m.a&&x.b==m.b&&x.t==m.t&&x.u==m.u;}))abort();
 auto q=p.moved(0,m);if(q.checked(0)||q.ep>=0)abort();return q;
}
void scan(const Board&p,int j=0,int k=-1){
 p.each<0>(1,[&](M m){
   if(j<4&&m.b<32)return false;
   if(j==4&&m.b!=21)return false;
   auto q=p.moved(1,m);
   if(q.checked(1))return false;
   if(m.u!=m.t)abort();
   if(j==4){
      if(!(p.side[0]&bit(21)))abort();++firsts[m.t];
      scan(play(q,plan[j]),j+1,m.t);
   }else if(j==5){
      if(m.b<32){
        ++seconds[k];
        if(m.b==20&&(m.t==N||m.t==R)){row[k][m.t].push_back(q);++sub[k][m.t];}
      }else{
        ++waitsCount[k];
        play(q,plan[j]);
      }
   }else scan(play(q,plan[j]),j+1);
   return false;
 });
}
bool answer(const Board&q,int left){
 // Local witness may depend on the exact next white move. Prefer the
 // immediate recapture, then completing ...Qd7 and the other moves.
 for(int pass=0;pass<3;pass++)if(q.each<0>(0,[&](M m){
   if(m.b>=32)return false;
   int rank=m.a==13&&m.b==20?0:(m.a==3&&m.b==11)?1:2;
   if(rank!=pass)return false;
   auto p=q.moved(0,m);
   if(p.checked(0)||p.ep>=0)return false;
   return Exact::trial(p,4,2,left);
 }))return true;
 return false;
}
int main(int argc,char**argv){
 if(argc!=4)return 2;
 init();int first=atoi(argv[1]),second=atoi(argv[2]),dep=atoi(argv[3]);
 if(first<N||first>Q||(second!=N&&second!=R)||dep<0||dep>2)return 2;
 scan(start);
 int k=first,x=second;
 if(!firsts[k])return 2;
 cout<<"count "<<k<<" "<<firsts[k]<<" "<<seconds[k]<<" "<<waitsCount[k]<<" "<<sub[k][N]<<" "<<sub[k][R]<<endl;
 if(row[k][x].empty()){cout<<"empty "<<k<<" "<<x<<" PASS"<<endl;return 0;}
 auto q=row[k][x].front();
 auto z=Exact::white(q,2);
 for(const auto&r:row[k][x]){
   auto w=Exact::white(r,2);
   if(!(Home(q)==Home(r)) || z.n!=w.n || z.s!=w.s || z.o!=w.o
      || z.key(4,false)!=w.key(4,false))abort();
 }
 if(z.answer(Home(q),4,true)){
    cout<<"local "<<k<<" "<<x<<" "<<row[k][x].size()<<" PASS"<<endl;
    return 0;
 }
 int n=0,fail=0;
 for(const auto&q:row[k][x]){
   cerr<<k<<" "<<x<<" "<<n<<" @"<<clock()*1e-6<<endl;
   if(!answer(q,dep)){++fail;cerr<<"GAP "<<n<<endl;break;}
   ++n;
 }
 cout<<"exact "<<k<<" "<<x<<" "<<n<<" of "<<row[k][x].size()<<" "<<(fail?"OPEN":"PASS")<<endl;
 return fail||core!=half;
}
