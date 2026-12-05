// Compile with C++17 and Disservin/chess-library 0.9.12.
#include "chess.hpp"
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <unordered_set>

using namespace chess;

struct Census {
    std::array<std::string, 5> past;
    std::string start;
    std::unordered_set<std::string> boards, allClocks, normal;
    std::map<std::string, int> guarded;
    size_t paths = 0, cycles = 0;

    void visit(Board& board, int depth, bool repeatedStart = false) {
        const auto key = board.getFen(false);
        if (depth == 5) {
            ++paths;
            const auto clock = board.halfMoveClock();
            const auto withClock = key + " " + std::to_string(clock);
            boards.insert(key);
            allClocks.insert(withClock);
            if (repeatedStart && clock != 0) {
                assert(clock == 5);
                assert(key != start);
                ++guarded[withClock];
                ++cycles;
            } else {
                normal.insert(withClock);
            }
            return;
        }

        for (int i = 0; i < depth; ++i) {
            if (key == past[i]) {
                assert(depth == 4 && i == 0 && key == start);
                repeatedStart = true;
            }
        }
        past[depth] = key;
        Movelist moves;
        movegen::legalmoves(moves, board);
        for (auto move : moves) {
            board.makeMove<true>(move);
            visit(board, depth + 1, repeatedStart);
            board.unmakeMove(move);
        }
    }
};

int main() {
    Board board;
    Census result;
    result.start = board.getFen(false);
    result.visit(board, 0);
    std::cout << "paths " << result.paths << "\nboards " << result.boards.size()
              << "\nboard_clock " << result.allClocks.size() << "\nordinary " << result.normal.size()
              << "\nguarded_paths " << result.cycles << "\nguarded_keys " << result.guarded.size()
              << "\nsufficient_keys " << result.normal.size() + result.guarded.size() << "\n";
    for (const auto& entry : result.guarded) {
        std::cout << "guard " << entry.second << " also_ordinary " << result.normal.count(entry.first)
                  << " " << entry.first << "\n";
    }
}
