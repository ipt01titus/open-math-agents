"""Reconstruct every two-turn White prefix after 1...Nc6 with chess 1.11.2."""
from collections import Counter
import sys
import chess


def mirror(u):
    m = chess.Move.from_uci(u)
    return chess.Move(chess.square_mirror(m.from_square),
                      chess.square_mirror(m.to_square), promotion=m.promotion).uci()


def branches():
    b = chess.Board()
    first = list(b.legal_moves)
    assert len(first) == 20
    answer = {}
    for m in first:
        b.push(m)
        assert chess.Move.from_uci("b8c6") in b.legal_moves
        b.push_uci("b8c6")
        second = list(b.legal_moves)
        assert second
        answer[m.uci()] = {n.uci() for n in second}
        b.pop()
        b.pop()
    return answer


def check(log, partial=False):
    expected = branches()
    seen = Counter()
    verified = Counter()
    unique = set()
    points = 0
    workers, start = [], None
    with open(log, encoding="utf-8") as f:
        for line in f:
            fields = line.rstrip().split()
            if fields[0] == "start":
                assert start is None
                start = int(fields[1])
                assert int(fields[2]) == sum(map(len, expected.values()))
            elif len(fields[0]) == 10 and fields[0].isdigit():
                key = m, n = mirror(fields[2]), mirror(fields[3])
                assert n in expected[m] and key not in unique
                unique.add(key)
                seen[m] += 1
                verified[m] += int(fields[4])
                assert fields[4] in ("0", "1")
            elif fields[0] == "worker":
                workers.append(int(fields[1]))
            elif fields[0] == "verified":
                assert int(fields[1]) == sum(verified.values())
                assert int(fields[3]) == sum(seen.values())
            elif fields[0] != "time":
                points += int(fields[1])
    for m in sorted(expected):
        print(f"{m} {verified[m]}/{len(expected[m])}")
    complete = [m for m,x in expected.items() if verified[m] == len(x)]
    print(f"Successful second-move branches {sum(verified.values())}/{sum(map(len,expected.values()))}")
    print(f"Fully covered first moves {len(complete)}/20")
    if not partial:
        assert len(complete) == 20
        assert workers and sorted(workers) == list(range(len(workers)))
        print("Calls to attack", points)


if __name__ == "__main__":
    check(sys.argv[1], "--partial" in sys.argv)

# Compare all the opening counts in the other, independent 1...Nf6 test.
if __name__ == "__main__" and "--partial" not in sys.argv:
    from pathlib import Path
    results = Path(__file__).with_name("landings.log").read_text().splitlines()
    actual = {}
    for entry in results[:20]:
        key, cnt = entry.split()
        accepted, expected = map(int, cnt.split("/"))
        assert accepted == expected
        actual[mirror(key)] = accepted
    b = chess.Board()
    matches = {}
    for m in list(b.legal_moves):
        b.push(m)
        assert chess.Move.from_uci("g8f6") in b.legal_moves
        b.push_uci("g8f6")
        matches[m.uci()] = len(list(b.legal_moves))
        b.pop()
        b.pop()
    assert matches == actual
    print("Black 1...Nf6 opening counts checked", sum(actual.values()))
