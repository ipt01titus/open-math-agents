// Validate selected responses during setup, followed by any number of
// moves within the two-own-captures invariant. This uses the independent
// square-by-square checker, never the synthesis functions.
#define main check_complete
#include "../double/check.cpp"
#undef main

int main(int argc,char **argv){
    assert(argc==4);
    ifstream plan(argv[1]), policy(argv[2]), in(argv[3]);
    assert(plan && policy && in);
    int n; Mask region; string s;
    while(in>>n>>hex>>region>>dec>>s){
        Policy row;
        for(auto& step:row)assert(in>>step);
        assert(table.emplace(State(n,region,s),row).second);
    }
    assert(in.eof());
    int length; string target;
    assert(plan>>length>>target);
    // Each full setup is checked separately by ../double/check.cpp.
    // Reconstruct the same local board just before the first entry.
    constexpr Mask home=0xffffff;
    Grid p=shell("RNBQKBNRPPPPPPPP........",home);
    vector<Grid> before{p};
    for(int k=1;k<=length;k++){
        string m;assert(plan>>m && m.size()==4);
        int a=coord(m.substr(0,2)),t=coord(m.substr(2));
        if(t==29)p.zone|=Mask(1)<<29;
        if(m=="e1g1")p=p.move(4,6,'K').move(7,5,'R');
        else p=move(p,m);
        if(p.board[29]=='.')p.zone=home;
        before.push_back(p);
    }
    assert(string(p.board.begin(),p.board.begin()+24)==target);
    map<int,set<string>> used;
    int k;string square,action;
    while(policy>>k>>square>>action){
        assert(0<k && k<length && square.size()==2);
        int t=coord(square);
        p=before.at(k);
        assert(t<24 && p.zone==home && p.safe() && p.board[t]!='K');
        assert(used[k].insert(square).second);
        bool possible=false,royal=false;
        assert(p.arrivals(t,[&](const Grid& q,bool){
           possible=true;royal|=q.board[t]=='k';return true;
        }));
        assert(possible);
        if(action.front()=='-'){
            p.zone&=~(Mask(1)<<t);
            p.board[t]='.';
            enqueue(move(p,action.substr(1)),2);
        }else{
            assert(!royal);
            enqueue(move(p,action,t),1);
        }
    }
    assert(policy.eof());
    int count=0;
    for(auto& [j,targets]:used){
        cout<<j;
        for(auto& t:targets){cout<<" "<<t;count++;}
        cout<<endl;
    }
    for(size_t i=0;i<work.size();i++)verify(work[i]);
    assert(reached.size()==table.size());
    cout<<count<<" early (step, square) pairs, "<<reached.size()<<" continuation states."<<endl;
    return 0;
}
