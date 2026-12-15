// SPDX-License-Identifier: Apache-2.0
// UCI table of material balances after White's seventh move and Black's reply, with mate at either endpoint taking priority.
// Not an evaluation of game outcome. Disservin chess-library, C++17.
#include "chess.hpp"
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
#include <algorithm>
using namespace chess;
using namespace std;

int gain(const Board& b, Move m) {
    constexpr int weight[]={1,3,3,5,9,0,0};
    int a=m.typeOf()==Move::ENPASSANT ? 1 :
        m.typeOf()==Move::CASTLING ? 0 : weight[b.at<PieceType>(m.to())];
    return a+(m.typeOf()==Move::PROMOTION ? weight[m.promotionType()]-1 : 0);
}
Movelist moves(const Board& b) {
    Movelist v;
    movegen::legalmoves(v,b);
    if(v.empty()) throw runtime_error("unexpected terminal node: "+b.getFen());
    return v;
}
string name(Move m){return uci::moveToUci(m);}
void play(Board& b,const string& u) {
    for(auto m:moves(b)) if (name(m)==u) {
        b.makeMove(m);
        return;
    }
    throw runtime_error("bad prefix");
}
int seventh(Board& b, int material) {
    int score=-100;
    for(auto x:moves(b)) {
        int post=material+gain(b,x);
        b.makeMove(x);
        Movelist replies;
        movegen::legalmoves(replies,b);
        if(replies.empty()) {
            score=max(score,b.inCheck()?100:0);
        } else {
            int worst=101;
            for(auto z:replies) {
                int value=post-gain(b,z);
                b.makeMove(z);
                Movelist next;
                movegen::legalmoves(next,b);
                if(next.empty()) value=b.inCheck()?-100:0;
                b.unmakeMove(z);
                worst=min(worst,value);
                if(worst<=score) break;
            }
            score=max(score,worst);
        }
        b.unmakeMove(x);
    }
    return score;
}
int main(int argc,char** argv) {
    if(argc!=2) return 2;
    Board b;
    for(string u:{"e2e4","e7e5","d1h5","c7c5","h5e5","d8e7","e5e7"}) play(b,u);
    play(b,argv[1]);
    // Black e-pawn gone and both queens gone: +1 for White.
    for(auto w:moves(b)) {
        int a=1+gain(b,w);
        b.makeMove(w);
        for(auto m:moves(b)) {
            int d=a-gain(b,m);
            b.makeMove(m);
            for(auto x:moves(b)) {
                int e=d+gain(b,x);
                b.makeMove(x);
                cout<<name(w)<<' '<<name(m)<<' '<<name(x);
                for(auto z:moves(b)) {
                    int f=e-gain(b,z);
                    b.makeMove(z);
                    int value=seventh(b,f);
                    b.unmakeMove(z);
                    cout<<' '<<name(z)<<'='<<value;
                }
                cout<<'\n';
                b.unmakeMove(x);
            }
            b.unmakeMove(m);
        }
        b.unmakeMove(w);
    }
}
