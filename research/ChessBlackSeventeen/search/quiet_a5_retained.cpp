#include "phase17.hpp"
using namespace B7Event;
int main(int argc,char**argv){
 if(argc!=4)return 2;init();int k=atoi(argv[1]);Watch::effort=atoll(argv[2]);int m=atoi(argv[3]);
 // first quiet landing a5, ...Rc8-a8, next exterior Rxe6.
 // The first occupant cannot be the rook that takes e6.
 Home b=setup(0).remove(20);
 White w;w.quota=3;w=w.add({24,k},true).add({20,R},true);
 bool ok=Watch::generic(b,w,4);
 cout<<"retained 24 "<<k<<" 20 "<<R<<" 4 3 "<<(ok?"PASS":"OPEN")<<" cuts "<<Watch::cuts<<" @"<<clock()*1e-6<<endl;return !ok;
}
