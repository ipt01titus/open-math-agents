#include "phase19.hpp"
using namespace B7Event;
int main(int argc,char**argv){if(argc!=2)return 2;init();Watch::effort=atoll(argv[1]);State s=event(R,1,1,R);if(!take_or_move(s,18,3))abort();
 cout<<"wait root budget "<<s.d<<" "<<s.w.quota<<" effort "<<Watch::effort<<endl;
 bool ok=Watch::generic(s.b,s.w,s.d);cout<<"wait "<<(ok?"PASS":"OPEN")<<" cuts "<<Watch::cuts<<" @"<<clock()*1e-6<<endl;return !ok;}
