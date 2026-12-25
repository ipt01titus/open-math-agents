#include "x.hpp"
// Six landings and three captures for selected first targets.
// The first is a capture. All subsequent targets are unrestricted.
int main(int argc,char**argv){
 if(argc<3)return 2;
 init();
 int stage=atoi(argv[1]);
 if(stage<4||stage>6)return 2;
 Home b(start);
 int j=0;
 for(M m:vector<M>{{1,18,N,N},{11,19,P,P},{2,20,B,B},{6,21,N,N},{3,11,Q,Q},{0,2,R,R}}){
   if(!b.safe()||b.at(m.a)!=m.t||!(b.quiet(m.a)&bit(m.b)))return 1;
   b=b.go(m.a,m.b);
   if(++j==stage)break;
 }
 if(!b.safe())return 1;
 for(int k=2;k<argc;k++){
   string name=argv[k];
   if(name.size()!=2||name[0]<'a'||name[0]>'h'||name[1]<'5'||name[1]>'8')return 2;
   int t=(8-(name[1]-'0'))*8+name[0]-'a';
   if(b.at(t)<0||b.at(t)==K)return 1;
   int count=0;
   inbound(b,{},t,[&](Foe w){++count;return true;});
   if(!count||!Extend::block(b,6,3,t)||core!=0xffffffff)return 1;
   cout<<stage<<" "<<name<<" "<<count<<" capture PASS"<<endl;
 }
}
