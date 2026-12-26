#define CHAIN_LIBRARY
#include "../../ChessBlackTwentyOne/search/chain21.cpp"
// Generic transfer after the queen's direct rook trade.
int main(int argc,char**argv){
 if(argc!=4)return 2;init();Watch::effort=atoll(argv[1]);initialTier=atoi(argv[2]);phaseLimit=atoll(argv[3]);
 State s=event(R,1,1,R);
 if(!take_or_move(s,11,2)||!take_or_move(s,2,1))return 3;
 cout<<"trade-generic keep "<<Watch::limited([&](){return s.w.keep(s.b,s.d);})
  <<" phase "<<Watch::limited([&](){return s.w.phase(s.b,s.d);})<<" cuts "<<Watch::cuts<<endl;
 // Find any universally safe next reply after an unchanged-core wait.
 bool hold=s.w.answer(s.b,s.d);
 cout<<"generic next "<<(hold?"PASS":"OPEN")<<endl;
 if(hold){
   waits(s.b,s.w.o,[&](const Home&c){
    bool ok=Watch::limited([&](){return s.w.keep(c,s.d);});
    if(ok)cout<<"next-witness "<<fst(s.b.o&~c.o)<<" "<<fst(c.o&~s.b.o)<<endl;
    return ok;
   });
 }
 bool ok=events_only(s,Watch::Outside{},initialTier);
 cout<<"trade nonwait "<<(ok?"PASS":"OPEN")<<" calls "<<phaseCalls<<" cuts "<<Watch::cuts<<endl;
}
