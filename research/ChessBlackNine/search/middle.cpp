#include "inventory.hpp"
// Six landings with at most two White captures, including the first
// and last landings. The proof covers all first entries on White
// turns four and five except the explicitly listed target squares.
// Separate exact counts measure the number of opening histories only.
namespace Mid {
vector<M> plan{{1,18,N,N},{11,19,P,P},{2,20,B,B},{6,21,N,N}};
long counts[5][32][6];
void scan(const Board&p,int j=0){
 p.each<0>(1,[&](M m){
   auto q=p.moved(1,m);
   if(q.checked(1))return false;
   if(m.b<32){
     if(j>=3)++counts[j][m.b][m.u];
     return false;
   }
   if(j<4){
     M r=plan.at(j);
     if(!q.each<0>(0,[&](M x){return x.a==r.a&&x.b==r.b&&x.t==r.t&&x.u==r.u;}))abort();
     q=q.moved(0,r);
     if(q.checked(0)||q.ep>=0)abort();
     scan(q,j+1);
   }
   return false;
 });
}
bool separate(int stage,int t){
 if(stage==4)return false;
 return t==13||t==16||t==17||t==20||t==22||t==26||t==28||t==31;
}
int run(){
 init();
 scan(start);
 Home b(start);
 int stage=0;
 for(M m:plan){
   if(!b.safe()||b.at(m.a)!=m.t||!(b.quiet(m.a)&bit(m.b)))return 1;
   b=b.go(m.a,m.b);
   if(++stage<3)continue;
   if(!b.safe())return 1;
   long total=0,passed=0;
   int pairs=0,proved=0;
   cout<<"First landing on White turn "<<stage+1;
   if(stage==3)cout<<", separate targets";
   for(int t=0;t<32;t++){
     bool seen[6]={};
     bool skip=separate(stage,t);
     if(t!=4){
       if(!inbound(b,{},t,[&](Foe w){
         if(seen[w.k])return false;
         seen[w.k]=true;
         ++pairs;
         if(!skip)++proved;
         return (ext(t,b.o)&~core)!=0;
       }))return 1;
       if(stage==4&&t==20){
         // All geometric first captures on e6. Reply with ...fxe6.
         if(b.at(13)!=P||b.at(t)!=B||!(b.from(t)&bit(13)))return 1;
         for(int k=0;k<6;k++)if(seen[k]){
           if(k==P||k==K)return 1;
           auto w=Reserves::White{}.add(Foe(t,k),true).drop(0);
           w.quota=1;
           if(!w.hold(b.go(13,t),5)||core!=0xffffffff)return 1;
         }
       }else if(!skip&&(!Extend::block(b,6,2,t)||core!=0xffffffff)){
         cerr<<" Unproved square "<<t<<endl;return 1;
       }
     }
     long matches=0;
     for(int k=0;k<6;k++){
       long n=counts[stage][t][k];
       if(n&&!seen[k])return 1;
       matches+=n;
     }
     total+=matches;
     if(!skip)passed+=matches;
     else cout<<" "<<char('a'+t%8)<<char('8'-t/8)<<"("<<matches<<")";
   }
   if(stage==3?(total!=32221||passed!=20945||pairs!=90):(total!=950672||passed!=950672||pairs!=84))return 1;
   cout<<", two captures certified for "<<proved<<"/"<<pairs<<" pairs, "<<passed<<"/"<<total<<" first-landing histories."<<endl;
 }
 return 0;
}
}
int main(){return Mid::run();}
