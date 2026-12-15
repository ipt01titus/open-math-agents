// SPDX-License-Identifier: GPL-3.0-or-later
// Independent verifier using Stockfish's position and move generation code.
// After White's or Black's seventh move, mate scores +100 or -100 and
// stalemate scores zero. Otherwise count White minus Black material after 7...
// Separately report which max-min values differ if terminal positions
// immediately after Black's seventh move are instead scored by material.
#include "attacks.h"
#include "position.h"
#include "movegen.h"

#include <algorithm>
#include <array>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <stdexcept>
#include <string>

using namespace Stockfish;
using namespace std;
using Count = uint64_t;
using Row = map<string,int>;
using Table = map<string,Row>;

struct Totals {
    Count rows=0, b6=0, w7=0, b7=0;
    Count changed=0, wMate=0, wStale=0, bMate=0, bStale=0;
    void print(const string& label) const {
        cout << label << " rows=" << rows << " B6=" << b6 << " W7=" << w7
             << " B7=" << b7 << " W7mate=" << wMate << " W7stalemate=" << wStale
             << " B7mate=" << bMate << " B7stalemate=" << bStale
             << " changed=" << changed << endl;
    }
};

static string uci(Move m) {
    auto square=[](Square s) {
        return string{char('a'+file_of(s)),char('1'+rank_of(s))};
    };
    Square dest=m.to_sq();
    if (m.type_of()==CASTLING)
        dest=make_square(dest>m.from_sq()?FILE_G:FILE_C, rank_of(dest));
    string result=square(m.from_sq())+square(dest);
    if (m.type_of()==PROMOTION) result+=" pnbrqk"[m.promotion_type()];
    return result;
}

static Table readTable(const filesystem::path& path) {
    ifstream input(path);
    if (!input) throw runtime_error("cannot open "+path.string());
    Table table;
    string line;
    while (getline(input,line)) {
        istringstream row(line);
        string w,m,x,item;
        if (!(row>>w>>m>>x)) throw runtime_error("invalid prefix");
        const string key=w+" "+m+" "+x;
        auto [it,unique]=table.try_emplace(key);
        if (!unique) throw runtime_error("duplicate row "+key);
        while (row>>item) {
            auto k=item.find('=');
            if (k==string::npos) throw runtime_error("invalid entry "+item);
            const string text=item.substr(k+1);
            int value=stoi(text);
            if (text!=to_string(value) || !it->second.emplace(item.substr(0,k),value).second)
                throw runtime_error("invalid or duplicate entry "+item);
        }
        if (it->second.empty()) throw runtime_error("empty row "+key);
    }
    if (!input.eof()) throw runtime_error("read failed");
    return table;
}

static int balance(const Position& p) {
    auto total=[&](Color c) {
        return p.count<PAWN>(c) + 3*(p.count<KNIGHT>(c)+p.count<BISHOP>(c))
             + 5*p.count<ROOK>(c) + 9*p.count<QUEEN>(c);
    };
    return total(WHITE)-total(BLACK);
}

// Every seventh move and reply is made on the board. No incremental score,
// branch pruning, position cache or deduplication is used.
static int seventh(Position& p, Totals& t, const string& prefix, Move sixth) {
    MoveList<LEGAL> moves(p);
    if (!moves.size()) throw runtime_error("terminal before 7");
    t.w7+=moves.size();
    int result=-101, rawResult=-101;
    string terminals;
    for (Move white : moves) {
        StateInfo first;
        p.do_move(white,first);
        MoveList<LEGAL> replies(p);
        t.b7+=replies.size();
        int response=101, rawResponse=101;
        if (!replies.size()) {
            if (p.checkers()) { ++t.wMate; response=100; }
            else { ++t.wStale; response=0; }
            rawResponse=response;
        }
        for (Move black : replies) {
            StateInfo second;
            p.do_move(black,second);
            int score=balance(p);
            rawResponse=min(rawResponse,score);
            if (!MoveList<LEGAL>(p).size()) {
                if (p.checkers()) { ++t.bMate; score=-100; }
                else { ++t.bStale; score=0; }
                terminals+=" "+uci(white)+" "+uci(black);
            }
            response=min(response,score);
            p.undo_move(black);
        }
        result=max(result,response);
        rawResult=max(rawResult,rawResponse);
        p.undo_move(white);
    }
    if (result!=rawResult) {
        ++t.changed;
        cout << "changed " << prefix << ' ' << uci(sixth)
             << " raw=" << rawResult << " score=" << result
             << " terminal W7 B7 pairs:" << terminals << endl;
    }
    return result;
}

static void audit(Position& p, Table& table, Totals& t, const string& cap, int depth=0, string key={}) {
    MoveList<LEGAL> moves(p);
    if (moves.size()==0) throw runtime_error("terminal before 6... "+key);
    if (depth<3) {
        for (Move m : moves) {
            StateInfo step;
            p.do_move(m,step);
            audit(p,table,t,cap,depth+1,key+(depth?" ":"")+uci(m));
            p.undo_move(m);
        }
        return;
    }
    auto row=table.find(key);
    if (row==table.end()) throw runtime_error("missing row "+key);
    ++t.rows;
    for (Move z : moves) {
        auto entry=row->second.find(uci(z));
        if (entry==row->second.end()) throw runtime_error("missing response "+key+" "+uci(z));
        StateInfo step;
        p.do_move(z,step);
        int actual=seventh(p,t,cap+" "+key,z);
        p.undo_move(z);
        if (actual!=entry->second)
            throw runtime_error(key+" "+uci(z)+" expected "+to_string(entry->second)
                                +" calculated "+to_string(actual));
        row->second.erase(entry);
        ++t.b6;
    }
    if (!row->second.empty()) throw runtime_error("extra response "+key);
    table.erase(row);
}

int main(int argc,char** argv) try {
    if (argc!=2) throw runtime_error("usage: AuditSeven table-directory");
    Attacks::init();
    Position::init();
    Position p;
    array<StateInfo,8> states;
    if (p.set("rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR w KQkq - 0 1",false,&states[0]))
        throw runtime_error("invalid initial position");
    int n=0;
    for (string code: {"e2e4","e7e5","d1h5","c7c5","h5e5","d8e7","e5e7"}) {
        MoveList<LEGAL> moves(p);
        auto it=find_if(moves.begin(),moves.end(),[&](Move m){return uci(m)==code;});
        if (it==moves.end()) throw runtime_error("illegal opening move "+code);
        p.do_move(*it,states[++n]);
    }
    map<string,Move> captures;
    for (Move m: MoveList<LEGAL>(p)) captures.emplace(uci(m),m);
    if (captures.size()!=3) throw runtime_error("wrong number of captures");
    Totals all;
    for (string code: {"e8e7","f8e7","g8e7"}) {
        auto table=readTable(filesystem::path(argv[1])/(code+".txt"));
        Move cap=captures.at(code);
        StateInfo after;
        p.do_move(cap,after);
        Totals t;
        audit(p,table,t,code);
        if (!table.empty()) throw runtime_error("extra row "+table.begin()->first);
        p.undo_move(cap);
        t.print(code);
        all.changed+=t.changed;
        all.rows+=t.rows; all.b6+=t.b6; all.w7+=t.w7; all.b7+=t.b7;
        all.wMate+=t.wMate; all.wStale+=t.wStale; all.bMate+=t.bMate; all.bStale+=t.bStale;
    }
    if (all.b6!=1208410) throw runtime_error("unexpected total");
    all.print("verified");
    return 0;
} catch (const exception& e) {
    cerr << "audit failed: " << e.what() << endl;
    return 1;
}
