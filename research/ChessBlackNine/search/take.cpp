#include "inventory.hpp"
// Early landing with immediate recapture, then up to two setup moves.
// Every concrete second landing is checked before any further setup.
namespace Take{
long nexts[2][32][6],first,waits;
int invader,t;
vector<M> plan{{1,18,N,N},{11,19,P,P}};
void scan(const Board&p,int j=0){
 p.each<0>(1,[&](M m){
   auto q=p.moved(1,m);
   if(q.checked(1))return false;
   if(j<2 && m.b<32)return false;
   if(j==2){
     if(m.b!=t||m.u!=invader)return false;
     first++;
   }
   if(j>=3&&m.b<32){nexts[j-3][m.b][m.u]++;return false;}
   M z=plan.at(j);
   if(!q.each<0>(0,[&](M x){return x.a==z.a&&x.b==z.b&&x.t==z.t&&x.u==z.u;}))abort();
   q=q.moved(0,z);
   if(q.checked(0)||q.ep>=0)abort();
   if(j==4)waits++;else scan(q,j+1);
   return false;
 });
}
int run(string label){
 init();
 if(label.size()!=3)return 2;
 t=(8-(label[2]-'0'))*8+label[1]-'a';
 invader=label[0]=='B'?B:Q;
 M be{2,20,B,B},nf{6,21,N,N},qd{3,11,Q,Q};
 if(t==13)plan.insert(plan.end(),{{4,13,K,K},{13,4,K,K},be});
 else if(t==11)plan.insert(plan.end(),{{2,11,B,B},nf,{11,20,B,B}});
 else if(t==22||t==23)plan.insert(plan.end(),{{t==22?15:14,t,P,P},be,nf});
 else if(t==20||t==29)plan.insert(plan.end(),{{2,t,B,B},nf,qd});
 else return 2;
 scan(start);
 if(!first||!waits)return 1;
 Home b(start);
 for(int j=0;j<2;j++)b=b.go(plan[j].a,plan[j].b);
 auto w=Reserves::White{}.add(Foe(t,invader),true).drop(0);
 w.quota=2-!!(b.o&bit(t));
 if(!(b.from(t)&bit(plan[2].a)))abort();
 long covered=0;
 for(int j=2;j<=4;j++){
   b=b.go(plan[j].a,plan[j].b);
   if(j==4){
     if(!w.hold(b,5)){cerr<<"no hold"<<endl;return 1;}
     break;
   }
   for(int a=0;a<32;a++)for(int k=0;k<6;k++)if(nexts[j-2][a][k]){
     covered+=nexts[j-2][a][k];
     if(Extend::block(b,5,w.quota,a))continue;
     auto z=w.add(Foe(a,k),true);
     z.quota-=!!(bit(a)&b.o);
     if(!z.answer(b.remove(a),4,true)){cerr<<"missing "<<j<<" "<<a<<" "<<k<<endl;return 1;}
   }
 }
 if(core!=0xffffffff)return 1;
 cout<<label<<" "<<first<<" "<<covered<<" "<<waits<<" PASS"<<endl;
 return 0;
}
}
int main(int argc,char**argv){if(argc!=2)return 2;return Take::run(argv[1]);}
