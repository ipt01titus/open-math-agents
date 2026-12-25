#include "arrive.hpp"
using namespace Arrive;
int main(int argc,char**argv){
 if(argc!=3)return 2;
 init();
 int t=atoi(argv[1]);int i=atoi(argv[2]);
 if(t<16||t>=32||i<0||i>=32||setup(0).at(t)>=0)return 2;
 return !take(t,i,t<24?4:5);
}
