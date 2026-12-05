// Compare identical tactical computations on all five-ply opening paths.
// Disservin/chess-library 0.9.12. The hash selects a bucket, packed equality resolves collisions.
#include "chess.hpp"
#include <chrono>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>

using namespace chess;

struct Key {
    PackedBoard board;
    std::uint64_t zobrist;
    unsigned clock;
    bool repeatedStart;
    bool operator==(const Key& rhs) const {
        return clock == rhs.clock && repeatedStart == rhs.repeatedStart && board == rhs.board;
    }
};
struct Hash {
    size_t operator()(const Key& key) const {
        return size_t(key.zobrist ^ (std::uint64_t(key.clock * 2 + key.repeatedStart) * 0x9e3779b97f4a7c15ULL));
    }
};

unsigned mates(Board& board) {
    unsigned count = 0;
    Movelist moves, replies;
    movegen::legalmoves(moves, board);
    for (auto move : moves) {
        if (board.givesCheck(move) == CheckType::NO_CHECK) continue;
        board.makeMove<true>(move);
        movegen::legalmoves(replies, board);
        count += replies.empty();
        board.unmakeMove(move);
    }
    return count;
}

unsigned leaf(Board& board, unsigned plies) {
    if (plies == 1) return mates(board);
    Movelist moves;
    movegen::legalmoves(moves, board);
    unsigned total = 0;
    for (auto move : moves) {
        board.makeMove<true>(move);
        total += mates(board);
        board.unmakeMove(move);
    }
    return total;
}

struct Run {
    const bool cache;
    const unsigned plies;
    const PackedBoard start = Board::Compact::encode(Board());
    std::unordered_map<Key, unsigned, Hash> seen;
    std::uint64_t calls = 0, paths = 0, matingLines = 0;

    void walk(Board& board, unsigned depth, bool repeated = false) {
        if (depth == 5) {
            ++paths;
            if (cache) {
                Key key{Board::Compact::encode(board),board.hash(),board.halfMoveClock(),
                        repeated && board.halfMoveClock() != 0};
                auto iter = seen.find(key);
                if (iter != seen.end()) {
                    matingLines += iter->second;
                    return;
                }
                ++calls;
                const auto n = leaf(board, plies);
                matingLines += n;
                seen.emplace(key, n);
            } else {
                ++calls;
                matingLines += leaf(board, plies);
            }
            return;
        }
        if (cache && depth == 4) repeated = Board::Compact::encode(board) == start;
        Movelist moves;
        movegen::legalmoves(moves, board);
        for (auto m : moves) {
            board.makeMove<true>(m);
            walk(board, depth + 1, repeated);
            board.unmakeMove(m);
        }
    }
};

int main(int argc, char** argv) {
    if (argc != 3) throw std::invalid_argument("expected plain|cache and 1|2");
    const std::string mode(argv[1]);
    const unsigned plies = std::stoul(argv[2]);
    if ((mode != "plain" && mode != "cache") || (plies != 1 && plies != 2)) return 2;
    const auto start = std::chrono::steady_clock::now();
    Run study{mode == "cache", plies};
    if (study.cache) study.seen.reserve(1450000);
    Board board;
    study.walk(board, 0);
    const double seconds = std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
    std::cout << mode << " " << plies << " " << study.paths << " " << study.calls << " "
              << study.matingLines << " " << seconds << std::endl;
}
