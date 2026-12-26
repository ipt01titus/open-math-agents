#include "phase17.hpp"
using namespace B7Event;
int main(int argc,char**argv){
 if(argc!=6)return 2;init();int ph=atoi(argv[1]),from=atoi(argv[2]),at=atoi(argv[3]),kind=atoi(argv[4]);Watch::effort=atoll(argv[5]);State s=root(R,-1,ph);
 s.b=s.b.remove(from);s.w.s-=unit({at,kind});if(s.w.s<0)abort();
 bool ok=Watch::limited([&]{return s.w.keep(s.b,s.d);});
 cout<<"trade "<<ph<<" "<<from<<" "<<at<<" "<<kind<<" "<<s.d<<" "<<s.w.quota<<" "<<(ok?"PASS":"OPEN")<<" cuts "<<Watch::cuts<<" @"<<clock()*1e-6<<endl;
 return !ok;
}
