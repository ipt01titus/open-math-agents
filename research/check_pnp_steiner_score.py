"""Reproduce the incidence, optimal-deletion, parity-repair and trade checks in Python 3."""
from collections import Counter
from itertools import combinations, product
from math import comb
from random import Random

from pnp_steiner_score import TRADES, analyze, projective, trade, signed_partial_bound


def exhaustive(rows, n):
    masks = [sum(1 << (x-1) for x in row) for row in rows]
    pop = [0] * (1 << n)
    for i in range(1,len(pop)):
        pop[i] = 1+pop[i & (i-1)]
    r = (n-1)//2
    ceiling = r*(r+1)//2
    best, winners, even_words = -1, [], set()
    for word in range(1 << n):
        counts = [0,0,0,0]
        for mask in masks:
            counts[pop[word & mask]] += 1
        t = pop[word]
        _,score,two,three = counts
        assert t*r == score+2*two+3*three
        assert comb(t,2) == two+3*three
        assert 2*(ceiling-score) == (t-r)*(t-r-1)+2*two
        if word and not score and not three:
            even_words.add(word)
        if score > best:
            best, winners = score, [word]
        elif score == best:
            winners.append(word)
    expected_ceiling = {(1 << n)-1-word for word in even_words}
    assert (set(winners) if best == ceiling else set()) == expected_ceiling
    info = analyze(rows)
    assert info["ceiling_witnesses"] == len(expected_ceiling)
    witness = info["witness"]
    if witness is not None:
        assert sum(1 << (x-1) for x in witness) in expected_ceiling
    return best,winners


def repairs(rows, n, winners, distance):
    row_masks = [sum(1 << (x-1) for x in row) for row in rows]
    deletions, edits = set(), 0
    for word in winners:
        intersections = [word & row for row in row_masks]
        bad = tuple(i for i, hit in enumerate(intersections) if bin(hit).count("1") != 1)
        assert len(bad) == distance and bad not in deletions
        assert all(intersections[i] == row_masks[i] for i in bad)
        deletions.add(bad)
        choices = [[row_masks[i] ^ (1 << (x-1)) for x in rows[i]] for i in bad]
        for flips in product(*choices):
            assert all(bin(intersections[i] ^ flip).count("1") == 1 for i,flip in zip(bad,flips))
            edits += 1
    assert len(deletions) == n and edits == n * 3**distance
    return len(deletions),edits


def affine_plane():
    def third(a,b):
        x,y = divmod(a,3)
        u,v = divmod(b,3)
        return 3*((-x-u)%3)+((-y-v)%3)
    return [(a+1,b+1,third(a,b)+1) for a,b in combinations(range(9),2) if b<third(a,b)]


def partial_checks():
    rng = Random(158)
    base = projective(3)
    for _ in range(256):
        gauge = rng.randrange(1 << 7)
        polarity = rng.randrange(1 << 7)
        keep = rng.randrange(1,1 << 7)
        rows = [tuple(-x if ((gauge >> (x-1)) ^ (polarity >> i)) & 1 else x for x in row)
                for i,row in enumerate(base) if (keep >> i) & 1]
        bound = signed_partial_bound(rows)
        assert bound is not None
        for row in rows:
            assert len({(x < 0) ^ bound["switches"][abs(x)] for x in row}) == 1
        for word in range(1 << 7):
            score = sum(sum(((word >> (abs(l)-1)) & 1) ^ (l < 0) for l in row)==1 for row in rows)
            assert score <= bound["ceiling"]
    inconsistent = list(base)
    a,b,c = inconsistent[0]
    inconsistent[0] = (-a,b,c)
    assert signed_partial_bound(inconsistent) is None
    assert signed_partial_bound(base+[base[0]]) is None
    # Two distinct order-15 deletions with the same number of rows.
    full = projective(4)
    bad = [row for row in full if all(x<=7 for x in row)]
    good = [row for row in full if row not in bad]
    altered = good[1:]+[bad[0]]
    assert len(good)==len(altered)==28
    assert signed_partial_bound(good)["ceiling"]==signed_partial_bound(altered)["ceiling"]==28
    def feasible(rows):
        return any(all(sum((word>>(x-1))&1 for x in row)==1 for row in rows) for word in range(1<<15))
    assert feasible(good) and not feasible(altered)
    restored = good+[bad[0]]
    assert len(restored)>signed_partial_bound(restored)["ceiling"]
    print("Signed partial designs: 32,768 assignment checks; matched SAT/UNSAT examples at 28 rows")


def main():
    partial_checks()
    rows = projective(4)
    expected = [(11,28,15),(12,28,7),(13,28,3),(14,28,1),(15,25,4)]
    before = Counter(frozenset(p) for row in rows for p in combinations(row,2))
    for stage,(rank,score,multiplicity) in enumerate(expected):
        assert Counter(frozenset(p) for row in rows for p in combinations(row,2)) == before
        best,winners = exhaustive(rows,15)
        assert (analyze(rows)["rank"],best,len(winners)) == (rank,score,multiplicity)
        if stage == 0:
            assert repairs(rows,15,winners,7) == (15,32805)
        if stage < len(TRADES):
            rows = trade(rows,TRADES[stage])
    assert sum(len(set(row)&set(range(1,8))) == 1 for row in rows) == 25
    best,winners = exhaustive(projective(3),7)
    assert best == 6 and repairs(projective(3),7,winners,1) == (7,21)
    a = affine_plane()
    abest,awinners = exhaustive(a,9)
    print("Affine order 9: rank, best, number of maximizers",analyze(a)["rank"],abest,len(awinners))
    for d in (3,4,5,6,7,8):
        rows = projective(d)
        info = analyze(rows)
        n = (1 << d)-1
        r = (n-1)//2
        witness = info["witness"]
        assert info["rank"] == n-d and info["ceiling_witnesses"] == n
        assert len(rows)-info["ceiling"] == r*(r-1)//6
        assert sum(len(set(row) & witness) == 1 for row in rows) == info["ceiling"]
    rng=Random(513)
    pts=list(range(1,16))
    rng.shuffle(pts)
    shuffled=[tuple(("p",pts[v-1]) for v in reversed(row)) for row in reversed(projective(4))]
    assert analyze(shuffled)["ceiling_witnesses"] == 15
    for malformed in ([],[(1,1,2)],projective(4)[:-1],projective(4)+[projective(4)[0]]):
        try:
            analyze(malformed)
        except ValueError:
            continue
        raise AssertionError("invalid design accepted")
    print("Assignment-level checks:",5*(1<<15)+(1<<7)+(1<<9))
    print("Distinct minimum parity-preserving sign repairs checked: 32805 at order 15, 21 at order 7")
    print("All five 15-point stages, projective dimensions 3 to 8, relabeling and malformed inputs passed")


if __name__ == "__main__":
    main()
