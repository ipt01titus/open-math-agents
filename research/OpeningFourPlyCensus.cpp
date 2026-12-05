// Independent full-string census. Build with Disservin/chess-library 0.9.12.
#include "chess.hpp"
#include <cassert>
#include <iostream>
#include <string>
#include <unordered_set>

using namespace chess;

struct Census {
    std::unordered_set<std::string> boards;
    std::unordered_set<std::string> clocks;
    std::string start;
    std::string startingPieces;
    unsigned long long four = 0, five = 0, returns = 0, afterReturn = 0, quietAfterReturn = 0;

    void visit(Board& board, int depth) {
        Movelist moves;
        movegen::legalmoves(moves, board);
        if (depth == 4) {
            ++four;
            five += moves.size();
            const auto key = board.getFen(false);
            boards.insert(key);
            clocks.insert(key + " " + std::to_string(board.halfMoveClock()));
            const bool restored = key.substr(0, key.find(' ')) == startingPieces;
            assert(restored == (key == start));
            if (restored) {
                ++returns;
                afterReturn += moves.size();
                for (auto move : moves) {
                    if (!board.isCapture(move) && board.at(move.from()).type() != PieceType::PAWN) ++quietAfterReturn;
                }
            }
            return;
        }
        for (auto move : moves) {
            board.makeMove<true>(move);
            visit(board, depth + 1);
            board.unmakeMove(move);
        }
    }
};

int main() {
    Board board;
    Census result;
    result.start = board.getFen(false);
    result.startingPieces = result.start.substr(0, result.start.find(' '));
    result.visit(board, 0);
    std::cout << result.four << " " << result.boards.size() << " " << result.clocks.size()
              << " " << result.five << " " << result.returns << " " << result.afterReturn
              << " " << result.quietAfterReturn << "\n";
}
