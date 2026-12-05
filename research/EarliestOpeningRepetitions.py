"""Enumerate the complete four-ply tree, then join its returns at the tight repetition bound."""
import itertools
import json
import chess


def main():
    board = chess.Board()
    first = board._transposition_key()
    returns = []
    leaves = 0

    def visit(depth):
        nonlocal leaves
        if depth == 4:
            leaves += 1
            if board._transposition_key() == first:
                assert board.fen().split()[:4] == chess.STARTING_FEN.split()[:4]
                returns.append(tuple(m.uci() for m in board.move_stack))
            return
        for move in board.legal_moves:
            board.push(move)
            visit(depth + 1)
            board.pop()

    visit(0)
    assert leaves == 197281 and len(returns) == len(set(returns)) == 16
    prefixes = {a + b[:3] for a, b in itertools.product(returns, repeat=2)}
    assert len(prefixes) == 256
    for line in prefixes:
        board = chess.Board()
        for uci in line:
            board.push_uci(uci)
        assert not board.is_repetition(3) and board.can_claim_threefold_repetition()
    print(json.dumps(dict(four_ply_leaves=leaves, four_ply_returns=sorted(returns),
                          seven_ply_claimable_prefixes=len(prefixes),
                          eight_ply_third_visits=len(returns)**2,
                          sixteen_ply_fifth_visits=len(returns)**4), indent=2))


if __name__ == "__main__":
    main()
