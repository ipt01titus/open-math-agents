// Verify the early attack on f2 after Nc3 and d3, in defender coordinates.
// Here the defender is Black in the actual game. Reverse ranks and colors.
// Build with g++ -O3 -std=c++17 early_f2.cpp -o early_f2.
// The lines written to stdout must be checked by the local verifier.
#include "rules.hpp"
#ifdef NDEBUG
#error Enable assertions
#endif

namespace {
using Line = vector<string>;
using State = array<BB,9>;
constexpr BB zone = 0x7effff;
constexpr int f2=13, e3=20, e4=28, g4=30, c5=34;
const Line mainPlan{"f2e1","g2g3","g1f3","e2e3","d1e2"};
const Line lastPlan{"e1d1","g1h3","c3b1"};

// Each row gives the defender's layout, the enemy landing, the recapture
// and any planned quiet moves if the opponent stays outside the zone.
const map<pair<string,int>,Line> book{
    {{"R.BQKB.RPPP....P..NPPNP.",1},{"a1b1"}}, // b1
    {{"R.BQKB.RPPP....P..NPPNP.",6},{"h1g1"}}, // g1
    {{"R.BQKB.RPPP....P..NPPNP.",11},{"c1d2"}}, // d2
    {{"R.BQKB.RPPP....P..NPPNP.",12},{"d1e2"}}, // e2
    {{"R.BQKB.RPPP....P..NPPNP.",13},{"e1f2","f2e1"}}, // f2
    {{"R.BQKB.RPPP....P..NPPNP.",14},{"f1g2"}}, // g2
    {{"R.BQKB.RPPP....P..NPPNP.",17},{"a2b3"}}, // b3
    {{"R.BQKB.RPPP.P..P..NP.NP.",6},{"h1g1","d1d2"}}, // g1
    {{"R.BQKB.RPPP.P..P..NP.NP.",11},{"d1d2"}}, // d2
    {{"R.BQKB.RPPP.P..P..NP.NP.",13},{"e1f2","f2e1","d1d2"}}, // f2
    {{"R.BQKB.RPPP.P..P..NP.NP.",14},{"f1g2","d1d2"}}, // g2
    {{"R.BQKB.RPPP.P..P..NP.NP.",17},{"a2b3","d1d2"}}, // b3
    {{"R.BQKB.RPPP.P..P..NP.NP.",20},{"c1e3"}}, // e3
    {{"R.BQKBNRPPP.P..P..NP..P.",11},{"d1d2","g1f3"}}, // d2
    {{"R.BQKBNRPPP.P..P..NP..P.",13},{"e1f2","f2e1","g1f3","d1d2"}}, // f2
    {{"R.BQKBNRPPP.P..P..NP..P.",14},{"f1g2","d1d2"}}, // g2
    {{"R.BQKBNRPPP.P..P..NP..P.",17},{"a2b3","g1f3","d1d2"}}, // b3
    {{"R.BQKBNRPPP.P..P..NP..P.",20},{"c1e3","g1f3"}}, // e3
    {{"R.BQKBNRPPP.P..P..NP..P.",21},{"g1f3","d1d2"}}, // f3
    {{"R.BQKBNRPPP.P.PP..NP....",11},{"d1d2","e1d1"}}, // d2
    {{"R.BQKBNRPPP.P.PP..NP....",20},{"c1e3","e3f2","d1c1"}}, // e3
    {{"R.BQKBNRPPP.P.PP..NP....",21},{"g1f3","g2g3","d1d2"}}, // f3
    {{"R.BQKBNRPPP.P.PP..NP....",22},{"h2g3","g1f3","d1d2"}}, // g3
    {{"R.BQKBNRPPP.P.PP..NP....",13},{"e1f2","f2e1","g2g3","g1f3","d1d2"}}, // f2
    {{"R..QKBNRPPP.P..P..NPB.P.",13},{"e3f2","g1f3","d1d2"}}, // f2
    {{"R.Q.KBNRPPP.P..P..NPB.P.",13},{"e3f2","g1f3"}}, // f2
    {{"R.Q.KBNRPPP.P..P..NPB.P.",21},{"g1f3"}}, // f3
};

set<tuple<int,BB,string>> roots;
set<pair<State,pair<int,Line>>> seen;
int histories=0, checks=0;
long long visits=0, edges=0, handoffs=0, escapes=0, ourLast=0, rare=0;

State key(const Board& p){
    assert(p.ep<0);
    return {p.side[0],p.side[1],p.pc[0],p.pc[1],p.pc[2],p.pc[3],p.pc[4],p.pc[5],BB(p.rights)};
}
string layout(const Board& p){
    string s(24,'.');
    for(int i=0;i<6;i++){
        BB u=p.side[0]&p.pc[i]&0xffffff;
        while(u)s[pop(u)]="PNBRQK"[i];
    }
    return s;
}
int square(const string& s){
    return s[0]-'a'+8*(s[1]-'1');
}
void walk(const Board& p,int n,const Line& plan,bool special=false);
bool reply(const Board& p,int n,const Line& plan,bool take,bool special=false){
    assert(!plan.empty());
    int a=square(plan.front()), t=square(plan.front().substr(2));
    return p.each<0>(0,[&](M m){
        if(m.a!=a || m.b!=t || m.u!=m.t)return false;
        Board q=p.moved(0,m);
        if(q.checked(0))return false;
        assert(!(m.t==P && m.b==p.ep));
        assert(bool(p.side[1]&bit(m.b))==take);
        if(n>take)walk(q,n-take,Line(plan.begin()+1,plan.end()),special);
        else ourLast++;
        return true;
    });
}
bool immediate(const Board& p,bool requireCapture){
    return p.each<0>(0,[&](M m){
        if(requireCapture && !(p.side[1]&bit(m.b)) && !(m.t==P && m.b==p.ep))return false;
        return !p.moved(0,m).checked(0);
    });
}
void walk(const Board& p,int n,const Line& plan,bool special){
    assert(p.ep<0 && (n==1||n==2));
    if(plan.empty()){
        BB area=(special ? 0xffffff : zone)&~p.side[1];
        // The dxe4 variation always finishes before a handoff.
        assert(!(p.side[0]&~area));
        assert(!(p.side[1]&p.pc[K]&area));
        assert(!p.checked(0));
        roots.emplace(n,area,layout(p));
        handoffs++;
        return;
    }
    // The ep square is absent on all these opponent turns. Transposition
    // reuse includes the remaining plan. Every nonterminal continuation
    // shortens it or spends a capture, so no cycle argument is needed here.
    if(!special && !seen.emplace(key(p),make_pair(n,plan)).second)return;
    visits++;
    p.each<0>(1,[&](M m){
        Board q=p.moved(1,m);
        if(q.checked(1))return false;
        edges++;
        int t=m.b;
        bool cap=p.side[0]&bit(t);
        int left=n-cap;
        if(!left){
            assert(!q.checked(0)||immediate(q,false));
            escapes++;
        }else if(left==1 && immediate(q,true)){
            ourLast++;
        }else if(special){
            assert(reply(q,left,plan,false,true));
        }else if(!(bit(t)&zone)){
            assert(!cap);
            bool ok=false;
            if(left==2&&plan.size()==3&&(q.side[1]&bit(e4))&&
               ((q.pc[N]&bit(e4))||(q.attacked(e4,1)&&q.attacked(e3,1))||
                (q.side[1]&q.pc[Q]&0x1010101010000000ULL)))
                ok=reply(q,left,{"d3e4","g1f3","c1e3"},true);
            if(!ok&&left==2&&plan.size()==3&&(q.side[1]&q.pc[B]&bit(c5))&&
               (q.side[1]&q.pc[N]&bit(g4)))
                ok=reply(q,left,{"c1e3","d1c1","g1f3"},false);
            if(!ok)ok=reply(q,left,plan,false);
            if(!ok&&plan.size()>1){
                Line alt=plan;
                swap(alt[0],alt[1]);
                ok=reply(q,left,alt,false);
            }
            assert(ok);
        }else if(n==2 && cap && t==e3){
            assert(reply(q,left,{"d1d2","g1f3"},false));
        }else if(n==2 && cap && t==7){
            assert(reply(q,left,{"e2e3","d1e2"},false));
        }else if(n==1 && t==f2){
            assert(m.t==B);
            assert(reply(q,left,lastPlan,false,true));
            rare++;
        }else{
            assert(n==2);
            const auto& line=book.at({layout(p),t});
            assert(reply(q,left,line,true));
        }
        return false;
    });
}

// Enumerate all three opposing moves with the first two defensive replies
// fixed. Keep exactly the histories whose first capture is on f2 at ply 5.
set<State> initial;
void enter(const Board& p,int stage){
    p.each<0>(1,[&](M m){
        Board q=p.moved(1,m);
        if(q.checked(1))return false;
        bool cap=p.side[0]&bit(m.b);
        if(stage==2 ? (!cap||m.b!=f2) : cap)return false;
        const string required=stage==0?"b1c3":stage==1?"d2d3":"e1f2";
        bool ok=q.each<0>(0,[&](M r){
            if(r.uci()!=required)return false;
            Board y=q.moved(0,r);
            if(y.checked(0))return false;
            assert(bool(q.side[1]&bit(r.b))==(stage==2));
            if(stage<2)enter(y,stage+1);
            else{
                histories++;
                checks+=q.checked(0);
                if(initial.insert(key(y)).second)walk(y,2,mainPlan);
            }
            return true;
        });
        assert(ok);
        return false;
    });
}
}
int main(){
    init();
    enter(start,0);
    assert(histories==10 && checks==7 && initial.size()==6);
    cerr<<"f2 histories "<<histories<<", checking "<<checks<<", distinct after Kxf2 "
        <<initial.size()<<", rare bishop lines "<<rare<<"\n";
    cerr<<"states "<<visits<<", opponent moves "<<edges<<", defended final captures "
        <<escapes<<", own final captures "<<ourLast<<", handoffs "<<handoffs
        <<", roots "<<roots.size()<<"\n";
    for(auto [n,area,b]:roots)cout<<n<<" "<<hex<<area<<dec<<" "<<b<<"\n";
}
