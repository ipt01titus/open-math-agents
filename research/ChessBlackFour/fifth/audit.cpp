// Transfers to a separately checked table after a direct capture.
// No search code from the synthesizer is used here.
#include "soft_five.hpp"
#include <algorithm>
#include <fstream>
#include <iostream>
#include <map>
#include <tuple>
#ifdef NDEBUG
#error Enable assertions
#endif
using namespace std;
using LastCaptureCheck::Grid;
using LastCaptureCheck::Mask;
using State = tuple<int,Mask,string>;
using Steps = array<string,25>;
map<State,Steps> original;
map<string,vector<pair<int,Mask>>> certified;

void readTable(const char* file,bool old){
    ifstream in(file);
    int n;
    Mask zone;
    string s;
    assert(in);
    while(in>>n>>hex>>zone>>dec>>s){
        Steps policy;
        for(auto& step:policy){in>>step; assert(in);}
        assert(1<=n&&n<=4&&s.size()==24);
        if(old)assert(original.emplace(State(n,zone,s),policy).second);
        certified[s].emplace_back(n,zone);
    }
    assert(in.eof());
}
string name(int i){
    return string(1,'a'+i%8)+char('1'+i/8);
}
int main(int argc,char**argv){
    assert(argc==3);
    readTable(argv[1],true);
    readTable(argv[2],false);
    for(auto& [s,states]:certified)sort(states.rbegin(),states.rend());
    long long covered[5]={},total[5]={},landings=0,changed=0,limits[10]={};
    for(const auto& [state,policy]:original){
        auto [n,zone,s]=state;
        Grid p; p.zone=zone;
        copy(s.begin(),s.end(),p.board.begin());
        for(int t=0;t<24;t++){
            if(policy[1+t]==".")continue;
            // Old budget n. The new budget is n+1, the arrival costs
            // zero or one, and our immediate capture costs one.
            int left=n-int(s[t]!='.');

            ++total[n];
            for(int a=0;a<24;a++){
                if(!Grid::ours(s[a])||!p.attack(s[a],a,t,true))continue;
                Grid after=p.move(a,t,s[a]);
                string layout(after.board.begin(),after.board.begin()+24);
                auto it=certified.find(layout);
                if(it==certified.end())continue;
                auto dest=find_if(it->second.begin(),it->second.end(),[&](auto key){
                    return key.first>=left&&!(key.second&~zone);
                });
                if(dest==it->second.end())continue;
                int types=0;
                bool ok=p.arrivals(t,[&](const Grid& q,bool cap){
                    ++types;
                    if(q.board[t]=='k'||!Grid::theirs(q.board[t])||cap!=(s[t]!='.'))return false;
                    if(!q.attack(s[a],a,t,true))return false;
                    auto c=q.move(a,t,s[a]);
                    return c.safe()&&c.board==after.board;
                });
                if(!ok||types==0)continue;
                string m=name(a)+name(t);
                cout<<n<<" "<<hex<<zone<<dec<<" "<<s<<" "<<name(t)<<" "<<m<<" "
                    <<dest->first<<" "<<hex<<dest->second<<dec<<" "<<layout<<"\n";
                ++covered[n];
                ++limits[5+dest->first-left];
                changed+=m!=policy[1+t];
                landings+=types;
                break;
            }
        }
    }
    for(int i=1;i<=4;i++)cerr<<"Old budget "<<i<<": "<<covered[i]<<" / "<<total[i]<<"\n";
    for(int i=5;i<=9;i++)cerr<<"Through capture "<<i<<": "<<limits[i]<<"\n";
    cerr<<"Arrival types "<<landings<<", changed or specialized responses "<<changed<<"\n";
}
