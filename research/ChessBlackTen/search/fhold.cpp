#include "alert3.hpp"
// If no White man enters the upper half after ...Kxf7 before the end
// of turn six, fseven.cpp checks the legality of all setup moves. The
// following position is now common to all such histories.
int main(int argc,char**argv){
 if(argc!=2)return 2;
 init();
 string label=argv[1];
 if(label!="Qf7"&&label!="Bf7")return 2;
 int k=label[0]=='Q'?Q:B;
 Home b(start);
 for(auto [f,t]:vector<pair<int,int>>{{1,18},{11,19},{4,13},{13,4},{6,21},{2,20}})b=b.go(f,t);
 auto w=Reserves::White{}.add(Foe(13,k),true).drop(0);
 w.quota=2;
 if(!w.hold(b,5)||core!=0xffffffff)return 1;
 cout<<label<<" ...Kxf7 ...Ke8 ...Nf6 ...Be6 5/2 PASS"<<endl;
 return 0;
}
