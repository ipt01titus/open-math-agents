#include "phase17.hpp"
using namespace B7Event;
// Retry selected event rows, or enumerate an alternative transfer.
int main(int argc,char**argv){
 if(argc<5)return 2;init();int t=atoi(argv[1]);Watch::effort=atoll(argv[2]);int rook=atoi(argv[3]),mode=atoi(argv[4]);if(t<8||t>=32||(rook!=0&&rook!=1))return 2;
 Home b=setup(1);if(b.at(t)>=0)return 2;core=half^bit(t);if(!(b.quiet(2)&bit(rook)))return 2;b=b.go(2,rook);White w;w.quota=4;
 if(!w.safe(b)||!(b.quiet(14)&bit(22))||!w.safe(b.go(14,22)))return 2;
 cout<<"transfer "<<t<<" "<<rook<<" "<<mode<<" budget 5 4"<<endl;
 set<pair<int,int>> filter;for(int i=5;i+1<argc;i+=2)filter.insert({atoi(argv[i]),atoi(argv[i+1])});
 int n=0,gap=0;State s{b,w,5,{}};all_events(s,[&](int a,int j,int target,int k,bool prom,const State& v){if(prom)abort();if(!filter.empty()&&!filter.count({target,k}))return;auto before=Watch::cuts;bool ok=Watch::generic(v.b,v.w,v.d);cout<<"next "<<a<<" "<<j<<" "<<target<<" "<<k<<" "<<v.d<<" "<<v.w.quota<<" "<<(ok?"PASS":"OPEN")<<" "<<Watch::cuts-before<<endl;++n;gap+=!ok;},false);
 cout<<"wait REF g7g6"<<endl;cout<<"phase "<<n<<" "<<gap<<" cuts "<<Watch::cuts<<" @"<<clock()*1e-6<<endl;return gap!=0;
}
