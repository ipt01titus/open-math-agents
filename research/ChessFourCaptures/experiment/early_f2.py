"""Recheck the f7 entry, first king retreat and rare lines with python-chess.

Run with a path to the root list printed by early_f2.cpp.  This complements
the exhaustive C++ verification of the full intervening decision tree.
"""
from pathlib import Path
import sys
import chess


def starts():
    b = chess.Board()
    openings = {}
    histories = checks = 0
    for first in b.legal_moves:
        b.push(first)
        b.push_uci("b8c6")
        for second in b.legal_moves:
            if b.is_capture(second):
                continue
            b.push(second)
            b.push_uci("d7d6")
            for third in b.generate_legal_captures(to_mask=chess.BB_F7):
                b.push(third)
                checks += b.is_check()
                histories += 1
                b.push_uci("e8f7")
                openings[b.epd()] = b.mirror()
                b.pop()
                b.pop()
            b.pop()
            b.pop()
        b.pop()
        b.pop()
    assert (histories, checks, len(openings)) == (10, 7, 6)
    return list(openings.values())


def retreat(boards):
    cases = blocks = 0
    for b in boards:
        for m in b.legal_moves:
            assert not b.is_capture(m)
            b.push(m)
            if chess.Move.from_uci("f2e1") not in b.legal_moves:
                assert m.uci() == "d8h4" and b.is_check()
                assert chess.Move.from_uci("g2g3") in b.legal_moves
                blocks += 1
            cases += 1
            b.pop()
    return cases, blocks


def finish(b, plan, roots, count):
    assert not b.turn and not b.is_check()
    if not plan:
        assert not b.has_legal_en_passant()
        assert b.occupied_co[chess.WHITE] >> 24 == 0
        area = 0xffffff & ~b.occupied_co[chess.BLACK]
        layout = "".join(b.piece_at(i).symbol() if b.color_at(i) == chess.WHITE
                         else "." for i in range(24))
        assert f"1 {area:x} {layout}" in roots
        count[2] += 1
        return
    for m in b.legal_moves:
        cap = b.is_capture(m)
        b.push(m)
        if cap:
            assert not b.is_checkmate()
            count[0] += 1
        elif any(b.generate_legal_captures()):
            count[1] += 1
        else:
            assert not b.is_capture(chess.Move.from_uci(plan[0]))
            b.push_uci(plan[0])
            finish(b, plan[1:], roots, count)
            b.pop()
        b.pop()


def rare(boards, roots):
    count = [0, 0, 0]
    for first in ["e2e3", "e2e4"]:
        b = chess.Board()
        for uci in [first, "b8c6", "d1h5", "d7d6", "h5f7", "e8f7"]:
            b.push_uci(uci)
        b = b.mirror()
        assert b in boards
        for uci in "g8f6 f2e1 f6g4 g2g3 f8c5 c1e3 c5e3 d1d2 e3f2".split():
            assert b.is_capture(chess.Move.from_uci(uci)) == (uci == "c5e3")
            b.push_uci(uci)
        assert b.is_check() and [m.uci() for m in b.legal_moves] == ["e1d1"]
        b.push_uci("e1d1")
        finish(b, ["g1h3", "c3b1"], roots, count)
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    positions = starts()
    cases, blocks = retreat(positions)
    print(f"10 histories, 6 positions, {cases} replies, {blocks} g3 blocks.")
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_suffix(".roots")
    defended, own, handed = rare(positions, set(path.read_text().splitlines()))
    print(f"Bishop lines covered {defended} final enemy captures, "
          f"{own} final defensive captures and {handed} handoffs.")
