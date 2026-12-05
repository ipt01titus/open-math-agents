"""Run with python-chess 1.999 (chess 1.11.2). All input files live beside this script."""
import collections
import json
from pathlib import Path

import chess
import chess.pgn


def board_id(board):
    return " ".join(board.fen(en_passant="fen").split()[:4])


def repetition_id(board):
    return " ".join(board.fen(en_passant="legal").split()[:4])


def verify_graph(board, graph):
    root_id = board_id(board)
    assert graph[root_id][0] == 17
    # Compare complete positions with legally actionable en passant for repetition.
    # An equal FIDE position must have equal rank throughout this certificate.
    # Every certified move decreases rank, so no position can be repeated after
    # the initial capture. Pre-capture positions cannot return after material loss.
    ranks = {}
    seen = set()
    todo = [root_id]
    edges = 0
    while todo:
        key = todo.pop()
        if key in seen:
            continue
        seen.add(key)
        b = chess.Board(key + " 0 1")
        rank, moves = graph[key]
        assert rank >= 0 and b.is_valid()
        norm = repetition_id(b)
        assert ranks.setdefault(norm, rank) == rank
        if not moves:
            assert rank == 0 and b.turn == chess.WHITE and b.is_checkmate()
            continue
        legal = {m.uci() for m in b.legal_moves}
        assert len(set(moves)) == len(moves)
        if b.turn == chess.WHITE:
            assert set(moves) == legal
        else:
            assert len(moves) == 1 and moves[0] in legal
        heights = []
        for u in moves:
            b.push_uci(u)
            child = board_id(b)
            assert child in graph and graph[child][0] < rank
            heights.append(graph[child][0])
            todo.append(child)
            b.pop()
        assert rank >= max(heights) + 1
        edges += len(moves)
    assert seen == set(graph)
    return dict(nodes=len(seen), edges=edges, repetition_classes=len(ranks), max_halfmoves=graph[root_id][0])


def validate():
    if not __debug__:
        raise RuntimeError("Run without -O so every assertion is checked.")
    folder = Path(__file__).resolve().parent
    records = json.loads((folder / "TalTacticalCertificates.json").read_text())
    with (folder / "TalKristiansenSource.pgn").open() as source:
        game = chess.pgn.read_game(source)
    base = game.end().board()
    assert base.pop().uci() == "f5e6"
    assert base.ply() == 58
    policies = records["defences"]
    assert {row["x"] for row in policies} == {
        move.uci() for move in base.legal_moves
    } - {"f5e6", "g1f1"}
    assert len(policies) == 32
    won = set()
    for row in policies:
        b = base.copy()
        for u in (row["x"],row["b"]):
            assert b.outcome(claim_draw=False) is None
            b.push_uci(u)
        assert b.turn == chess.WHITE and not b.can_claim_draw()
        replies = [*row["won"],*row["rest"]]
        assert len(set(replies)) == len(replies)
        assert set(replies) == {m.uci() for m in b.legal_moves}
        won.update("_".join((row["x"],row["b"],a)) for a in row["won"])
    assert won == set(records["trees"]) and len(won) == 65

    def replay_tree(board, node):
        if not node:
            assert node == {} and board.is_checkmate() and board.turn == chess.WHITE
            return 0
        assert board.outcome(claim_draw=False) is None
        legal = {m.uci() for m in board.legal_moves}
        if board.turn == chess.WHITE:
            assert set(node) == legal and not board.can_claim_draw()
        else:
            assert len(node) == 1 and set(node) <= legal
        heights = []
        for u, child in node.items():
            board.push_uci(u)
            heights.append(replay_tree(board, child))
            board.pop()
        return 1 + max(heights)

    depths = collections.Counter()
    for moves, root in records["trees"].items():
        board = base.copy()
        for u in moves.split("_"):
            board.push_uci(u)
        depths[replay_tree(board, root)] += 1
    assert max(depths) <= 7
    f8 = next(row for row in policies if row["x"] == "f5f8")
    assert f8["b"] == "a8f8" and f8["rest"] == ["g6f8"] and len(f8["won"]) == 19
    board = base.copy()
    for u in (f8["x"], f8["b"], *f8["rest"]):
        board.push_uci(u)
    assert board.halfmove_clock == 0
    f8_proof = verify_graph(board, records["rook_capture"])
    c8 = next(row for row in policies if row["x"] == "f5c8")
    assert c8["b"] == "a8c8" and len(c8["won"]) == 5 and len(c8["rest"]) == 15
    board = base.copy()
    board.push_uci(c8["x"])
    assert board.outcome(claim_draw=False) is None
    assert records["c8_capture"][board_id(board)][1] == [c8["b"]]
    board.push_uci(c8["b"])
    assert board.halfmove_clock == 0 and not board.can_claim_draw()
    board.pop()
    c8_proof = verify_graph(board, records["c8_capture"])
    rest = { (r["x"], r["b"], m) for r in policies if r["x"] not in ("f5f8","f5c8") for m in r["rest"] }
    loops = records["returns"]
    assert len(loops) == len({tuple(row[:3]) for row in loops}) == 4
    for moves in loops:
        assert tuple(moves[:3]) in rest
        b = base.copy()
        for u in moves:
            assert b.outcome(claim_draw=False) is None
            b.push_uci(u)
        assert board_id(b) == board_id(base) and b.halfmove_clock >= base.halfmove_clock
    print(json.dumps(dict(first_moves=len(policies),
        white_responses=sum(len(r["rest"])+len(r["won"]) for r in policies),
        small_mates=dict(sorted(depths.items())), f8_residual=f8_proof, c8_full=c8_proof,
        remaining_first_moves=len(policies)-2,
        remaining_white_responses=len(rest), returns=len(loops), remaining_after_returns=len(rest)-len(loops)),
        indent=2))


if __name__ == "__main__":
    validate()
