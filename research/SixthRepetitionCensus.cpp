// Count the actually reachable nonempty signatures at ply six, after the last clock reset.
// Disservin/chess-library 0.9.12. All equality comparisons use full FEN fields.
#include "chess.hpp"
#include <algorithm>
#include <array>
#include <iostream>
#include <set>
#include <string>
#include <vector>

using namespace chess;

struct Search {
    std::array<std::string, 5> past;
    std::array<std::uint64_t,3> paths{};
    std::array<std::set<std::string>,3> keys;
    std::set<std::string> boardsWithHistory;
    void go(Board& board, size_t depth) {
        const auto key = board.getFen(false);
        Movelist moves;
        movegen::legalmoves(moves,board);
        if (depth < 5) {
            past[depth] = key;
            for (auto m : moves) {
                board.makeMove<true>(m);
                go(board,depth+1);
                board.unmakeMove(m);
            }
            return;
        }
        // The six prior positions run from ply 0 through ply 5. A repeated pair
        // inside them must be four plies apart. A clock reset discards its older member.
        std::vector<std::string> flags;
        const auto clock = board.halfMoveClock();
        if (clock == 5 && past[0] == past[4]) flags.push_back(past[0]);
        if (clock >= 4 && past[1] == key) flags.push_back(past[1]);
        if (flags.empty()) {
            paths[0] += moves.size();
            return;
        }
        std::sort(flags.begin(),flags.end());
        for (auto m : moves) {
            board.makeMove<true>(m);
            if (board.halfMoveClock() == 0) ++paths[0];
            else {
                ++paths[flags.size()];
                const auto state = board.getFen(false) + " " + std::to_string(board.halfMoveClock());
                boardsWithHistory.insert(state);
                auto signature = state;
                for (const auto& f : flags) signature += "|" + f;
                keys[flags.size()].insert(signature);
            }
            board.unmakeMove(m);
        }
    }
};

int main() {
    Board board;
    Search s;
    s.go(board,0);
    for (size_t n=0;n<3;++n) std::cout << n << " " << s.paths[n] << " " << s.keys[n].size() << "\n";
    std::cout << "flagged board-clock pairs " << s.boardsWithHistory.size() << "\n";
}
