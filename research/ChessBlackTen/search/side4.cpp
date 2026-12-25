#define LATE_OMITTED
#include "verifyt.hpp"
// White's fourth move is the first landing, on b6, g6 or f6. Black answers
// ...cxb6, ...hxg6 or ...Nxf6. Test every fifth White move on the exact board.
// An unchanged fifth move on b6 and g6 branches is met by ...Nf6.
// This reaches the position after the corresponding fifth-turn arrival
// and recapture. On f6 the knight is already on f6, so ...Qd7 reaches
// the late position with five landings and all three captures left.
// In either case the continuation gives White her full initial stock.
using namespace Reserves;
vector<M> plan{{1,18,N,N},{11,19,P,P},{2,20,B,B},{6,21,N,N}};
int t,i,kind;
vector<Board> rows[6][32][6];
long firsts[6],waitcount[6],counts[6][32][6];
Board play(Board p,M m){
 if(!p.each<0>(0,[&](M x){return x.a==m.a&&x.b==m.b&&x.t==m.t&&x.u==m.u;}))abort();
 auto q=p.moved(0,m);
 if(q.checked(0)||q.ep>=0)abort();
 return q;
}
void scan(const Board&p,int j=0,int invader=-1){
 p.each<0>(1,[&](M x){
   auto q=p.moved(1,x);
   if(q.checked(1))return false;
   if(j<3){
     if(x.b>=32)scan(play(q,plan.at(j)),j+1);
   }else if(j==3){
     if(x.b!=t)return false;
     ++firsts[x.u];
     if(x.u==P||x.u==K||(p.side[0]&bit(t)))abort();
     scan(play(q,{i,t,kind,kind}),4,x.u);
   }else if(x.b<32){
     if(x.b==4||x.t!=x.u)abort();
     ++counts[invader][x.b][x.u];
     rows[invader][x.b][x.u].push_back(q);
   }else{
     play(q,plan.at(3));
     ++waitcount[invader];
   }
   return false;
 });
}

int main(int argc,char**argv){
 if(argc!=2)return 2;
 init();
 t=atoi(argv[1]);
 if(t!=17&&t!=22&&t!=21)return 2;
 i=t==21?6:t-7;
 kind=t==21?N:P;
 if(t==21)plan.at(3)={3,11,Q,Q};
 M m=plan.at(3);
 Home b(start);
 for(int j=0;j<3;j++)b=b.go(plan[j].a,plan[j].b);
 if(b.at(t)>=0||b.at(i)!=kind||!(b.from(t)&bit(i)))return 1;
 Home h=b.go(i,t);
 if(h.at(m.a)!=m.t||!(h.quiet(m.a)&bit(m.b)))return 1;
 Home next=h.go(m.a,m.b);
 if(t==21){
   if(!(next==Arrive::setup(0)))return 1;
 }else if(!(next==b.go(6,21).go(i,t)))return 1;
 scan(start);
 int groups=0;
 for(int k=0;k<6;k++)if(firsts[k]){
   ++groups;
   auto w=White{}.add(Foe(t,k),true).drop(0);
   w.quota=3;
   long second=0;
   for(int s=0;s<32;s++){
     for(int x=0;x<6;x++)if(counts[k][s][x]){
       second+=counts[k][s][x];
       auto v=w.add(Foe(s,x),true);
       v.quota-=!!(h.o&bit(s));
       Home z=h.remove(s);
       cerr<<t<<" "<<k<<" "<<s<<" "<<x<<" @"<<(double)clock()/CLOCKS_PER_SEC<<endl;
       // For h5 after a bishop or rook, and Qh5 after a knight,
       // play ...Nf6 and also keep the exact sixth White move.
       if(t==17&&s==31&&(k==B||k==R||x==Q)){
         for(const auto& q:rows[k][s][x]){
           if(!Exact::trial(play(q,plan.at(3)),4,3,0))return 1;
         }
         continue;
       }
       if(s!=m.b&&s!=m.a&&v.keep(z.go(m.a,m.b),4))continue;
       if(!v.answer(z,4,true))return 1;
     }
   }
   if(core!=half)return 1;
   cout<<"4 "<<t<<" "<<i<<" 4 "<<k<<" "<<firsts[k]<<" "<<second<<" "<<waitcount[k]<<" 0 1 PASS"<<endl;
 }
 return groups!=4;
}
