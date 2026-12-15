// SPDX-License-Identifier: Apache-2.0
// Independent placement count. Run next to Disjoint.txt.
#include "chess.hpp"
#include <fstream>
#include <map>
#include <unordered_map>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
#include <set>
using namespace chess;
using namespace std;

using Pair = pair<string,string>;
using Bag = map<Pair,map<string,vector<size_t>>>;

Movelist legal(const Board &b) {
    Movelist moves;
    movegen::legalmoves(moves,b);
    if (moves.empty()) throw runtime_error("unexpected terminal branch");
    return moves;
}

void play(Board &b, string u) {
    for (auto m: legal(b)) if (uci::moveToUci(m) == u) {
        b.makeMove(m);
        return;
    }
    throw runtime_error("illegal move: "+u);
}

void test(string r, size_t count, size_t boards, size_t pairs, set<Pair> expected) {
    Board board;
    for (auto u: {"e2e4","e7e5","d1h5","c7c5","h5e5","d8e7","e5e7"}) play(board,u);
    play(board,r);
    unordered_map<string,size_t> index;
    vector<string> owner;
    size_t visited=0;
    Bag bag;
    for (auto w: legal(board)) {
        auto row=uci::moveToUci(w);
        board.makeMove(w);
        for (auto m: legal(board)) {
            auto &group=bag[{row,uci::moveToUci(m)}];
            board.makeMove(m);
            for (auto x: legal(board)) {
                auto &ids=group[uci::moveToUci(x)];
                board.makeMove(x);
                for (auto z: legal(board)) {
                    board.makeMove(z);
                    auto f=board.getFen();
                    auto result=index.emplace(f.substr(0,f.find(' ')),owner.size());
                    auto id=result.first->second;
                    if (result.second) owner.push_back(row);
                    else if (owner[id]!=row) owner[id]="";
                    ids.push_back(id);
                    ++visited;
                    board.unmakeMove(z);
                }
                board.unmakeMove(x);
            }
            board.unmakeMove(m);
        }
        board.unmakeMove(w);
    }
    set<Pair> possible;
    for (auto &entry: bag) {
        bool ok=true;
        for (auto &group:entry.second) {
            bool overlaps=false;
            for (auto id:group.second) if (owner.at(id).empty()) overlaps=true;
            if (!overlaps) ok=false;
        }
        if (ok) possible.insert(entry.first);
    }
    cout<<r<<" pairs="<<bag.size()<<" histories="<<visited<<" placements="<<owner.size();
    for (auto p:possible) cout<<" ("<<p.first<<","<<p.second<<")";
    cout<<endl;
    if (visited!=count || owner.size()!=boards || bag.size()!=pairs || possible!=expected)
        throw runtime_error("mismatch");
}
void verify402() {
    ifstream in("Disjoint.txt");
    string w,x;
    set<Pair> seen;
    unordered_map<string,Pair> owner;
    size_t n=0;
    while (in>>w>>x) {
        Board b;
        for (auto u: {"e2e4","e7e5","d1h5","c7c5","h5e5","d8e7","e5e7","f8e7"}) play(b,u);
        play(b,w);
        string reply="b8c6";
        if (w=="b2b4") reply="c5b4";
        if (w=="b2b3") reply="c5c4";
        if (w=="g2g3") reply="e7f8";
        if (w=="f2f3" || w=="f2f4") reply="e7h4";
        play(b,reply);
        play(b,x);
        Pair key{w,x};
        if (!seen.insert(key).second) throw runtime_error("duplicate pair");
        for (auto z: legal(b)) {
            b.makeMove(z);
            string fen=b.getFen();
            auto where=owner.emplace(fen.substr(0,fen.find(' ')),key);
            if (where.first->second!=key) throw runtime_error("overlap");
            ++n;
            b.unmakeMove(z);
        }
    }
    if (seen.size()!=402) throw runtime_error("wrong certificate size");
    cout<<seen.size()<<" disjoint sets, "<<n<<" legal alternatives, "<<owner.size()<<" placements"<<endl;
}
int main() {
    verify402();
    test("f8e7",466348,150876,671,{{"b2b4","c5b4"},{"f2f3","e7h4"},{"f2f4","e7h4"}});
    test("g8e7",375870,122752,590,{{"b2b4","c5b4"}});
    test("e8e7",366192,120659,589,{{"e4e5","e7e6"}});
}
