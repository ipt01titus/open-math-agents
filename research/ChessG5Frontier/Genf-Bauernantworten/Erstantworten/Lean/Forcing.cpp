// SPDX-License-Identifier: Apache-2.0
#define CHESS_CENSUS_LIBRARY
#include "MateCensus.cpp"
std::string flip(std::string s) {
    for (char& c:s) if (c>='1' && c<='8') c=char('8'-(c-'1'));
    return s;
}
struct Sweep {
    long long counts[8][10]{};
    Color attacker;
    Search engine;
    int depth;
    bool skip;
    Sweep(Color a, int d, bool s):attacker(a),engine(~a,true,19),depth(d),skip(s){}
    void walk(Board& b, int pairs, Line& opening) {
        if (pairs==0) {
            auto f=opening[0][0]-'a';
            ++counts[f][0];
            for (int k=1;k<=depth;++k) {
                int plies=k*2-(attacker==Color::WHITE);
                if (!engine.run(b,plies)) {
                    ++counts[f][k];
                    Line path;
                    witness(b,engine,attacker,plies,path,opening);
                    break;
                }
            }
            return;
        }
        Movelist white;
        movegen::legalmoves(white,b);
        for(auto w:white) {
            auto x=uci::moveToUci(w);
            if(opening.empty() && (x[0]!=x[2] || x[1]!='2' || x[3]!='3')) continue;
            if(skip && opening.size()==2 && x.substr(0,2)==opening[0].substr(2,2)) continue;
            auto y=flip(x);
            b.makeMove(w);
            Movelist black;
            movegen::legalmoves(black,b);
            for(auto r:black){
                if(uci::moveToUci(r)!=y)continue;
                b.makeMove(r);
                opening.push_back(x);opening.push_back(y);
                walk(b,pairs-1,opening);
                opening.pop_back();opening.pop_back();
                b.unmakeMove(r);
                break;
            }
            b.unmakeMove(w);
        }
    }
};
int main(int argc, char** argv) {
    if(argc!=5)return 2;
    Board b;
    Line opening;
    Sweep s(std::string(argv[1])=="W"?Color::WHITE:Color::BLACK,std::stoi(argv[3]),std::stoi(argv[4]));
    s.walk(b,std::stoi(argv[2]),opening);
    for(int i=0;i<8;++i) {
        std::cerr<<char('a'+i);
        for(int j=0;j<=s.depth;++j)std::cerr<<' '<<s.counts[i][j];
        std::cerr<<'\n';
    }
}
