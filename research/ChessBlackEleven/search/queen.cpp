#define main separate
#include "early.cpp"
#undef main
int main(){
 init();first=stop=2;t=31;scan(start);
 int n=0;
 for(const auto&q:row[28][Q]){
   if(!answer(q,3))return 1;
   ++n;
 }
 if(core!=half||n!=2)return 1;
 cout<<"h5 Qe5 "<<n<<" PASS"<<endl;
}
