#define CHAIN_BATCH_LIBRARY
#include "chain_batch21.cpp"

int main(int argc,char**argv){
 if(argc!=5)return 2;init();int heavy=atoi(argv[1]),pin=atoi(argv[2]);
 Watch::effort=atoll(argv[3]);initialTier=atoi(argv[4]);phaseLimit=30000;
 if(!prepare())return 3;
 State s=event(R,1,1,R);if(!take_or_move(s,18,3))return 3;
 Watch::Outside v=Watch::Outside{}.add({49,P}).add({41,heavy}).add({32,pin});
 if(!Watch::valid(s.w,v))return 3;
 cout<<"stack "<<heavy<<" "<<pin<<endl;
 bool tradeOk=Watch::limited([&](){return trade.w.keep(trade.b,trade.d);});
 if(!tradeOk)return 1;
 bool nonwait=Watch::safe(s.b,s.w,v)&&events_only(s,v,initialTier);
 cout<<"original-nonwait "<<(nonwait?"PASS":"OPEN")<<endl;
 bool unchanged=root(v);
 cout<<"same-observation "<<(unchanged?"PASS":"OPEN")<<endl;
 bool changed=true;int total=0,bad=0;
 for(int i=0;i<v.n;i++){
   U opts=Watch::lower_waits(v.a[i],Watch::observed(s.b,s.w,v));
   while(opts){
    int t=pop(opts);auto vv=v.move(i,t).clear_deny();
    bool ok=child(s.b,s.w,vv,s.d,s.d+1,initialTier)||root(vv);
    ++total;bad+=!ok;changed&=ok;
    cout<<"changed "<<v.a[i].t<<" "<<v.a[i].k<<" "<<t<<" "<<(ok?"PASS":"OPEN")<<" @ "<<clock()*1e-6<<endl;
   }
 }
 cout<<"result "<<(nonwait&&unchanged&&changed?"PASS":"OPEN")<<" nonwait "<<nonwait<<" unchanged "<<unchanged<<" changed "<<total<<" open "<<bad<<" cuts "<<Watch::cuts<<" @ "<<clock()*1e-6<<endl;
}
