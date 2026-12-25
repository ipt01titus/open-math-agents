#define main recapture_main
#include "recapture.cpp"
#undef main
// Two move orders after 1.e4 Nc6. The second landing leaves
// both e5 and h5 occupied. Every actual reply is regenerated.
namespace Centre{
int count=0;
void scan(const Board&p,int j=0,int dest=0){
 p.each<0>(1,[&](M m){
   auto q=p.moved(1,m);
   if(q.checked(1))return false;
   if(j==1||j==2){
     if(!((m.b==28&&m.u==P)||(m.b==31&&m.u==Q))||m.b==dest)return false;
     if(p.side[0]&bit(m.b))abort();
   }
   if(j==2){
     ++count;
     if(!q.each<0>(0,[&](M x){return x.a==2&&x.b==20&&x.t==B&&x.u==B;}))abort();
     auto r=q.moved(0,{2,20,B,B});
     if(r.checked(0)||r.ep>=0||!Regain::trial(r,4,2,1))exit(1);
   }else{
     M z=Regain::plan.at(j);
     if(!q.each<0>(0,[&](M x){return x.a==z.a&&x.b==z.b&&x.t==z.t&&x.u==z.u;}))abort();
     q=q.moved(0,z);
     if(q.checked(0)||q.ep>=0)abort();
     scan(q,j+1,m.b);
   }
   return false;
 });
}
}
int main(){
 init();
 Centre::scan(start);
 if(Centre::count!=2||core!=0xffffffff)return 1;
 cout<<"Pe5 and Qh5, both orders, "<<Regain::steps<<" nodes, PASS"<<endl;
 return 0;
}
