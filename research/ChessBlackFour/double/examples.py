"""Replay each opening for both colors and follow the certified table to two captures."""
from pathlib import Path
import chess
import chess.pgn

if not __debug__:
    raise RuntimeError("Enable assertions")
HERE = Path(__file__).resolve().parent
ZONE = 0xffffff


def original(move, defender):
    if defender:
        return move
    return chess.Move(chess.square_mirror(move.from_square), chess.square_mirror(move.to_square))


def layout(p, mask):
    assert not p.turn and not p.has_legal_en_passant()
    assert p.occupied_co[chess.WHITE] & ~mask == 0
    assert p.occupied_co[chess.BLACK] & mask == 0
    return "".join(p.piece_at(i).symbol() if p.occupied_co[chess.WHITE] >> i & 1 else "."
                   for i in range(24))


def replay(name, defender):
    length, target, *plan = (HERE / f"plan{name}.txt").read_text().split()
    assert int(length) == len(plan)
    shorter = name.startswith("16")
    table = {}
    file = HERE / ("table16.txt" if shorter else "table20.txt")
    for line in file.read_text().splitlines():
        depth, zone, board, *actions = line.split()
        assert len(actions) == 25
        table[int(depth), int(zone,16), board] = actions
    p = chess.Board()
    own = 0
    zone = ZONE

    def play(move):
        nonlocal own
        assert not p.is_game_over(claim_draw=True)
        m = original(move, defender)
        assert p.is_legal(m)
        if p.turn == defender and p.is_capture(m):
            own += 1
        p.push(m)

    for code in plan:
        if p.turn != defender:
            q = p if defender else p.mirror()
            wait = "b8c6" if q.piece_at(chess.B8) else "c6b8"
            play(chess.Move.from_uci(wait))
        q = p if defender else p.mirror()
        m = chess.Move.from_uci(code)
        zone_now = ZONE
        if q.piece_at(chess.F4) or m.to_square == chess.F4:
            zone_now |= chess.BB_F4
        assert not (q.occupied_co[chess.BLACK] & zone_now)
        assert not q.is_capture(m)
        play(m)
    assert own == 0 and layout(p if defender else p.mirror(), zone) == target
    attacks = ("a7a5 a5a4 a4b3" if shorter else "b7b5 b5b4 b4a3") + " h7h5 h5h4 h4g3"
    for attack in attacks.split():
        q = p if defender else p.mirror()
        actions = table[2-own, zone, layout(q, zone)]
        m = chess.Move.from_uci(attack)
        code = actions[1 + m.to_square if zone >> m.to_square & 1 else 0]
        play(m)
        if code.startswith("-"):
            zone &= ~(1 << m.to_square)
            code = code[1:]
        play(chess.Move.from_uci(code))
    assert own == 2 and not p.is_checkmate()
    game = chess.pgn.Game.from_board(p)
    game.headers["Event"] = f"Two defender captures, opening {name}"
    game.headers["White"] = "Defender" if defender else "Attacker"
    game.headers["Black"] = "Attacker" if defender else "Defender"
    return game


for plan in ["16", "16b", "18", "20"]:
    for color in [chess.WHITE, chess.BLACK]:
        print(replay(plan, color))
        print()
