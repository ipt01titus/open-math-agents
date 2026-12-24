// Verify a finite invariant. This checker does not use the move generator
// that found the rows. It covers both colors by rank and color reversal.
#include "soft_five.hpp"
#include <algorithm>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <tuple>
#include <vector>
#ifdef NDEBUG
#error Enable assertions
#endif

using namespace std;
using LastCaptureCheck::Grid;
using LastCaptureCheck::Mask;
using State = tuple<int,Mask,string>;
using Policy = array<string,25>; // waiting move followed by a1,...,h3
map<State,Policy> table;
set<State> reached;
vector<State> work;
long long captures=0,shrinks=0,arrivals=0;
int coord(const string& s){
    assert(s.size()==2 && s[0]>='a' && s[0]<='h' && s[1]>='1' && s[1]<='4');
    return s[0]-'a'+8*(s[1]-'1');
}
Grid shell(string layout,Mask region){
    assert(layout.size()==24 && (region>>24)==0);
    Grid p;
    p.zone=region;
    copy(layout.begin(),layout.end(),p.board.begin());
    assert(count(layout.begin(),layout.end(),'K')==1);
    for(int s=0;s<24;s++)if(layout[s]!='.'){
        assert(p.local(s) && string("PNBRQK").find(layout[s])!=string::npos);
        if(layout[s]=='P')assert(s>=8);
    }
    assert(p.safe());
    return p;
}
void enqueue(const Grid& p,int n){
    if(n<=0)return;
    State key(n,p.zone,string(p.board.begin(),p.board.begin()+24));
    assert(table.count(key));
    if(reached.insert(key).second)work.push_back(key);
}

Grid move(const Grid& p,const string& m,int capture=-1){
    assert(m.size()==4);
    int a=coord(m.substr(0,2)),t=coord(m.substr(2));
    assert(a!=t && p.local(a) && p.local(t) && Grid::ours(p.board[a]));
    char piece=p.board[a];
    if(capture<0)assert(p.board[t]=='.');
    else assert(capture==t);
    if(piece=='P'&&capture<0)assert(t==a+8);
    else assert(p.attack(piece,a,t,true));
    Grid c=p.move(a,t,piece);
    assert(c.safe());
    return c;
}
void verify(State st){
    auto [d,region,layout]=st;
    assert(1<=d&&d<=2);
    const Grid p=shell(layout,region);
    const auto& policy=table.at(st);
    // Opponent stayed outside: the board in the region is unchanged.
    enqueue(move(p,policy[0]),d);
    for(int t=0;t<24;t++){
        const string& code=policy[1+t];
        if(!p.local(t)||p.board[t]=='K'){assert(code==".");continue;}
        bool possible=false,royal=false;
        bool arrivalOK=p.arrivals(t,[&](const Grid& q,bool){
            possible=true;
            arrivals++;
            royal|=q.board[t]=='k';
            return true;
        });
        assert(arrivalOK);
        if(code=="."){assert(!possible);continue;}
        if(!possible)continue;
        int n=d; // Only the defending side spends budget.
        if(code.front()=='-'){
            // Forget the intruder, regarding that square as arbitrary.
            // A legal quiet move must work even under this weaker invariant.
            assert(n>=1);
            Grid c=p;
            c.zone&=~(Mask(1)<<t);
            c.board[t]='.';
            enqueue(move(c,code.substr(1)),n);
            shrinks++;
            continue;
        }
        // The arriving piece is removed. No legal opposing king move
        // enters a square attacked by this response.
        assert(!royal);
        enqueue(move(p,code,t),n-1);
        captures++;
    }
}
// The defender plays from below. Before a setup move we require the
// three home ranks free of enemy pieces. Also require f4 to be clear of
// the enemy exactly when we move to, occupy, or leave it.
void verifyOpening(const char* file){
    ifstream in(file);
    int length;
    string target;
    assert(in>>length>>target);
    assert(length>0&&target.size()==24);
    constexpr Mask home=0xffffff;
    constexpr int f4=29;
    Grid p=shell("RNBQKBNRPPPPPPPP........",home);
    bool canCastle=true;
    for(int i=1;i<=length;i++){
        string m;
        assert(in>>m);
        assert(m.size()==4);
        int t=coord(m.substr(2));
        p.zone=home;
        if(t==f4||p.board[f4]!='.'){
            p.zone|=Mask(1)<<f4;
            cout<<"f4 restriction before own move "<<i<<"."<<endl;
        }
        assert(p.safe());
        if(m=="e1g1"){
            // e1 is already safe. Check f1 with the rook still on h1,
            // then g1 with the rook on f1. No previous king/rook move.
            assert(canCastle&&p.board[4]=='K'&&p.board[7]=='R');
            assert(p.board[5]=='.'&&p.board[6]=='.');
            // The project tests all three squares on the initial board.
            for(int x=4;x<=6;x++)for(int a=0;a<64;a++)if(!p.local(a)){
                assert(!p.attack('q',a,x,false)&&!p.attack('n',a,x,false));
            }
            Grid transit=move(p,"e1f1");
            assert(transit.safe());
            p=p.move(4,6,'K').move(7,5,'R');
            assert(p.safe());
        }else p=move(p,m);
        int a=coord(m.substr(0,2));
        if(a==4||a==7)canCastle=false;
    }
    string extra;
    assert(!(in>>extra)&&in.eof());
    for(int i=24;i<32;i++)assert(p.board[i]=='.');
    assert(string(p.board.begin(),p.board.begin()+24)==target);
    enqueue(shell(target,home),2);
    cout<<"Checked "<<length<<" setup moves to ["<<target<<"]."<<endl;
}
int main(int argc,char**argv){
    assert(argc==3);
    ifstream in(argv[1]);assert(in.good());
    int n;Mask region;string s;
    while(in>>n>>hex>>region>>dec>>s){
        Policy policy;
        for(auto& step:policy){in>>step;assert(in);}
        assert(table.emplace(State(n,region,s),policy).second);
    }
    assert(in.eof());
    verifyOpening(argv[2]);
    for(size_t i=0;i<work.size();i++)verify(work[i]);
    assert(reached.size()==table.size());
    cout<<"Checked "<<work.size()<<" states and "<<arrivals<<" landing types."<<endl;
    cout<<captures<<" capturing responses, "<<shrinks<<" region reductions."<<endl;
 return 0;
}
