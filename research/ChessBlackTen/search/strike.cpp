#include "strike.hpp"
// First capture on White turn three with immediate recapture, then up to two setup moves.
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
     if(!(p.side[0]&bit(m.b)))abort();
     first++;
   }
   if(j>=3&&m.b<32){if(m.t!=m.u)abort();nexts[j-3][m.b][m.u]++;return false;}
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
 if(!set<string>{"Ba7","Bc6","Bc8","Bd6","Bg7","Bh7","Nc6","Nd6",
   "Qa7","Qb7","Qc6","Qc8","Qg7","Qh7"}.count(label))return 2;
 Reserves::preferMaterial=label=="Qb7"||label=="Qc6"||label=="Qc8";
 t=(8-(label[2]-'0'))*8+label[1]-'a';
 invader=int(string("PNBRQK").find(label[0]));
 M be{2,20,B,B},nf{6,21,N,N};
 if(t==8||t==15)plan.insert(plan.end(),{{t==8?0:7,t,R,R},be,nf});
 else if(t==18)plan.insert(plan.end(),{{9,t,P,P},be,nf});
 else if(t==2)plan.insert(plan.end(),{{0,t,R,R},nf,{12,20,P,P}});
 else if(t==19)plan.insert(plan.end(),{{3,t,Q,Q},be,nf});
 else if(t==14)plan.insert(plan.end(),{{5,t,B,B},be,nf});
 else if(t==9)plan.insert(plan.end(),{{2,t,B,B},nf,{12,20,P,P}});
 else return 2;
 scan(start);
 if(!first||!waits)return 1;
 Home b(start);
 for(int j=0;j<2;j++)b=b.go(plan[j].a,plan[j].b);
 auto w=Reserves::White{}.add(Foe(t,invader),true).drop(0);
 if(b.at(t)<0||b.at(t)==K)abort();
 w.quota=2;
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
     if(invader!=Q&&Extend::block(b,5,w.quota,a))continue;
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
