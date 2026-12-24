// Verify a finite invariant. This checker does not use the move generator
// that found the rows. It covers both colors by rank and color reversal.
#include "soft_five.hpp"
#include <algorithm>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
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
long long captures=0,shrinks=0,retained=0,boundary=0,arrivals=0;
int coord(const string& s){
    assert(s.size()==2 && s[0]>='a' && s[0]<='h' && s[1]>='1' && s[1]<='3');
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
    assert(1<=d&&d<=4);
    const Grid p=shell(layout,region);
    const auto& policy=table.at(st);
    // Opponent stayed outside: the board in the region is unchanged.
    enqueue(move(p,policy[0]),d);
    for(int t=0;t<24;t++){
        const string& code=policy[1+t];
        if(!p.local(t)||p.board[t]=='K'){assert(code==".");continue;}
        bool possible=false,royal=false;
        bool arrivalOK=p.arrivals(t,[&](const Grid& q,bool cap){
            possible=true;
            arrivals++;
            royal|=q.board[t]=='k';
            if(code=="!")return d==1 && cap && q.boundary(true);
            return true;
        });
        assert(arrivalOK);
        if(code=="."){assert(!possible);continue;}
        if(!possible)continue;
        int n=d-(p.board[t]!='.');
        if(code=="!"){boundary++;continue;}
        if(code=="*"){
            assert(n==1 && confirmSoft(layout,region,t));
            retained++;
            continue;
        }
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
int main(int argc,char**argv){
    assert(argc==2||argc==3);
    ifstream in(argv[1]);assert(in.good());
    int n;Mask region;string s;
    while(in>>n>>hex>>region>>dec>>s){
        Policy policy;
        for(auto& step:policy){in>>step;assert(in);}
        assert(table.emplace(State(n,region,s),policy).second);
    }
    assert(in.eof());
    if(argc==2)enqueue(shell("R.Q.KB.RPPP.PPPP..NPBN..",0x7effff),4);
    else{
        ifstream roots(argv[2]);assert(roots.good());
        while(roots>>n>>hex>>region>>dec>>s){assert(n>=1);enqueue(shell(s,region),n);}
        assert(roots.eof()&&!work.empty());
    }
    for(size_t i=0;i<work.size();i++)verify(work[i]);
    assert(reached.size()==table.size());
    cout<<"Checked "<<work.size()<<" states and "<<arrivals<<" landing types."<<endl;
    cout<<captures<<" capturing responses, "<<shrinks<<" region reductions, "<<retained
        <<" retained-attacker checks, "<<boundary<<" final-capture guards."<<endl;
}
