#define main separate
#include "early.cpp"
#undef main
// Two move orders e4, Qh5, e5 and e4, e5, Qh5. All upper moves quiet.
// Try the pawn, not the bishop, on e6. Recheck both boards.
int main(){
 init();first=stop=2;
 for(int u:{31,28}){
    for(auto& arr:row)for(auto& r:arr)r.clear();
    t=u;
    scan(start);
    auto& cases=u==31?row[28][P]:row[31][Q];
    if(cases.size()!=1)return 1;
    Board q=cases.front();
    if(!(q.pc[Q]&q.side[1]&bit(31))||!(q.pc[P]&q.side[1]&bit(28)))return 1;
    Board r=play(q,{12,20,P,P});
    if(!Exact::trial(r,4,3,1)||core!=half)return 1;
    cout<<u<<" e7e6 4/3 PASS"<<endl;
 }
}
