// SPDX-License-Identifier: Apache-2.0
#include "chess.hpp"
#include <iostream>
#include <sstream>
#include <string>

using namespace chess;

void visit(Board& board, int depth, const std::string& path) {
    Movelist moves;
    movegen::legalmoves(moves, board);
    for (const Move move : moves) {
        const std::string uci = uci::moveToUci(move);
        if (depth == 1 && !(uci[0] == uci[2] && uci[1] == '7' && uci[3] == '5'))
            continue;
        board.makeMove(move);
        if (depth < 3) {
            visit(board, depth + 1, path.empty() ? uci : path + " " + uci);
        } else {
            std::istringstream fen(board.getFen());
            std::string layout, turn, rights, ep;
            int clock;
            fen >> layout >> turn >> rights >> ep >> clock;
            std::cout << path << ' ' << uci << '\t' << layout << '\t' << (clock == 0) << '\n';
        }
        board.unmakeMove(move);
    }
}

int main() {
    Board board;
    visit(board, 0, "");
}
