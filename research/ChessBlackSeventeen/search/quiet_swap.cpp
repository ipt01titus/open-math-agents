#include "phase16.hpp"
using namespace B7Event;
int main(int argc,char**argv){
 if(argc!=4)return 2;init();int t=atoi(argv[1]);Watch::effort=atoll(argv[2]);int mode=atoi(argv[3]);if(t<8||t>=32)return 2;
 Home b=setup(1);if(b.at(t)>=0)return 2;core=half^bit(t);if(!(b.quiet(2)&bit(1)))return 2;b=b.go(2,1);White w;w.quota=4;
 if(!w.safe(b)||!(b.quiet(14)&bit(22))||!w.safe(b.go(14,22)))return 2;
 cout<<"swap "<<t<<" "<<mode<<" budget 5 4"<<endl;
 if(mode==0){bool ok=Watch::limited([&]{return w.phase(b,5);});cout<<"phase "<<(ok?"PASS":"OPEN")<<" cuts "<<Watch::cuts<<" @"<<clock()*1e-6<<endl;return !ok;}
 int n=0,gap=0;State s{b,w,5,{}};all_events(s,[&](int a,int j,int target,int k,bool prom,const State& v){if(prom)abort();auto before=Watch::cuts;bool ok=Watch::generic(v.b,v.w,v.d);cout<<"next "<<a<<" "<<j<<" "<<target<<" "<<k<<" "<<v.d<<" "<<v.w.quota<<" "<<(ok?"PASS":"OPEN")<<" "<<Watch::cuts-before<<endl;++n;gap+=!ok;},false);
 cout<<"wait REF g7g6"<<endl;cout<<"phase "<<n<<" "<<gap<<" cuts "<<Watch::cuts<<" @"<<clock()*1e-6<<endl;return gap!=0;
}
