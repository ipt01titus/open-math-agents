"""Check the shape of the recorded logs and count calls. Does not replay chess."""
from pathlib import Path

expected = [f"{f}7{f}{r}" for f in "abcdefgh" for r in "56"]
expected += ["b8a6", "b8c6", "g8f6", "g8h6"]
for name, depth, workers in [("plain", 7, 3), ("nine", 9, 4), ("ten", 10, 6)]:
    lines = Path(__file__).with_name(name + ".log").read_text().splitlines()
    assert lines[-1] == "verified 20 / 20"
    openings, threads = [], []
    total = [0] * 5
    depth_calls = [0] * depth
    hits = 0
    for line in lines[:-1]:
        fields = line.split()
        if fields[0] == "worker":
            threads.append(int(fields[1]))
        elif fields[0] == "time":
            hits += int(fields[7])
        elif len(fields[0]) > 5:
            assert fields[3] == "1"
            openings.append(fields[2])
        else:
            d, *counts = map(int, fields)
            assert len(counts) == 5
            assert 0 < d < depth
            depth_calls[d] += counts[0]
            total = [a + b for a, b in zip(total, counts)]
    assert sorted(threads) == list(range(workers))
    assert sorted(openings) == sorted(expected)
    assert depth_calls[-1] == 20
    assert total[0] == total[1] + hits
    if name == "plain":
        assert total[2] == total[3] == 0
    print(name, "calls / after cache / outside proof / full local proof / backtracks")
    print(*total)
