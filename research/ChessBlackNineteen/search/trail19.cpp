#include "phase19.hpp"
using namespace B7Event;
vector<int> split(const char*s){vector<int>v;stringstream a(s);string x;while(getline(a,x,','))v.push_back(stoi(x));return v;}
int main(int argc,char**argv){
 // root stage 0/1 (first R on b7 / direct Rxb8+), initial rook phase,
 // effort, includeWait, then alternating explicit black moves and white event codes.
 if(argc<6)return 2;init();int stage=atoi(argv[1]),p=atoi(argv[2]);Watch::effort=atoll(argv[3]);int include=atoi(argv[4]);
 State s=stage?event(R,1,1,R):root(R,-1,p);
 for(int i=5;i<argc;++i){auto v=split(argv[i]);if(v.size()==2){if(!take_or_move(s,v[0],v[1])){cerr<<"illegal "<<argv[i]<<endl;return 2;}}
 else if(v.size()==4){bool seen=false;State u;all_events(s,[&](int a,int j,int t,int k,bool prom,const State&x){if(!prom&&a==v[0]&&j==v[1]&&t==v[2]&&k==v[3]){u=x;seen=true;}});if(!seen)return 2;s=u;}else return 2;}
 cout<<"trail";for(int i=1;i<argc;++i)cout<<" "<<argv[i];cout<<" budget "<<s.d<<" "<<s.w.quota<<" reserve "<<s.w.s<<endl;
 int n=0,gap=0;all_events(s,[&](int a,int j,int t,int k,bool prom,const State&v){if(prom)abort();long before=Watch::cuts;bool ok=Watch::generic(v.b,v.w,v.d);cout<<"next "<<a<<" "<<j<<" "<<t<<" "<<k<<" "<<v.d<<" "<<v.w.quota<<" "<<(ok?"PASS":"OPEN")<<" "<<Watch::cuts-before<<endl;++n;gap+=!ok;},include);
 cout<<"phase "<<n<<" "<<gap<<" cuts "<<Watch::cuts<<" @"<<clock()*1e-6<<endl;return gap!=0;
}
