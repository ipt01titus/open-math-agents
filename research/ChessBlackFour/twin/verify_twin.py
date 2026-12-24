"""Cross-check TwinTrap.lean and test an early repair with chess 1.11.2."""
from itertools import permutations
from pathlib import Path
import chess
import chess.pgn


def oriented(move, defense):
    m = chess.Move.from_uci(move)
    if defense == chess.BLACK:
        return m
    return chess.Move(chess.square_mirror(m.from_square), chess.square_mirror(m.to_square))


def early_repair(board):
    """Check all replies, with one optional king sidestep."""
    defense = board.turn
    moves = ["g5g2", "g5d5", "f8d6", "g5f6", "f7e6", "g5b5"]
    options = [oriented(m, defense) for m in moves]

    def can_take():
        return any(board.is_legal(m) and board.is_capture(m) for m in options)

    strike = oriented("d8g5", defense)
    assert board.is_legal(strike) and board.is_capture(strike)
    board.push(strike)
    assert board.outcome(claim_draw=True) is None
    replies = list(board.legal_moves)
    exceptions = {}
    for move in replies:
        board.push(move)
        assert board.outcome(claim_draw=True) is None
        if not can_take():
            step = oriented("e8d8", defense)
            assert board.is_legal(step) and not board.is_capture(step)
            board.push(step)
            assert board.outcome(claim_draw=True) is None
            following = list(board.legal_moves)
            exceptions[move] = len(following)
            for reply in following:
                board.push(reply)
                assert board.outcome(claim_draw=True) is None and can_take()
                board.pop()
            board.pop()
        board.pop()
    board.pop()
    assert set(exceptions) == {oriented(m, defense) for m in ["b5c7", "d5c7"]}
    assert len(replies) == 35 and sorted(exceptions.values()) == [31, 33]
    print(f"  early repair: {len(replies)} replies, king step needed in this policy for {exceptions}")


def verify(game):
    b = game.board()
    moves = list(game.mainline_moves())
    assert not game.errors
    for i, move in enumerate(moves):
        assert b.outcome(claim_draw=True) is None
        assert b.is_legal(move) and b.is_capture(move) == (i >= len(moves) - 3)
        if i == len(moves) - 4:
            print(game.headers["Event"])
            early_repair(b)
        if i == len(moves) - 3:
            contact = b.copy()
        if i == len(moves) - 2:
            assert b.is_check() and list(b.legal_moves) == [move]
        b.push(move)
    assert b.is_checkmate() and b.result() == game.headers["Result"]
    # Reorder the attacker's seven quiet moves with dependencies respected.
    slots = list(range(int(contact.turn == chess.BLACK), len(moves) - 3, 2))
    count = 0
    for order in permutations(range(7)):
        if not (order.index(0) < order.index(1) and order.index(2) < order.index(3)
                and order.index(4) < order.index(5) < order.index(6)):
            continue
        reordered = moves.copy()
        for i, j in enumerate(order):
            reordered[slots[i]] = moves[slots[j]]
        b = game.board()
        for i, move in enumerate(reordered):
            assert b.outcome(claim_draw=True) is None and b.is_legal(move)
            assert b.is_capture(move) == (i >= len(moves) - 3)
            if i == len(moves) - 3:
                assert b.fen().split()[:4] == contact.fen().split()[:4]
            if i == len(moves) - 2:
                assert list(b.legal_moves) == [move]
            b.push(move)
        assert b.is_checkmate()
        count += 1
    assert count == 210
    print(f"  {count} attack orders end in forced mate after entry")


if __name__ == "__main__":
    print(f"chess {chess.__version__}")
    with Path(__file__).with_name("TwinTrap.pgn").open() as source:
        for _ in range(4):
            verify(chess.pgn.read_game(source))
        assert chess.pgn.read_game(source) is None

