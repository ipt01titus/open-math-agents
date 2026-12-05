"""Finite linear inequalities in counts per *ordered* triple of band ranks."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product
from math import comb
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent / "sudoku-box-operators"))
from certificate import SHAPES, GRIDS, read_system, column


def perms(s):
    return 1 if s[0] == s[2] else (3 if s[0] == s[1] or s[1] == s[2] else 6)


def pivot(i, j):
    return 3 * (1 if i == j else 2)


def shape_id(s):
    return s[2] * (s[2] + 1) * (s[2] + 2) // 6 + s[1] * (s[1] + 1) // 2 + s[0]


def state(s, f):
    return ("p", tuple(sorted((k, flag) for k, flag in zip(s, f))))


class System:
    def __init__(self, w, interval, wanted=None, tail_arcs=None):
        lo, hi = interval
        tail_arcs = tail_arcs or {}
        rhs, joint = read_system(w)

        def tighten(caps, name):
            fused = {
                (int(a), int(b)): int(v) * GRIDS
                for a, b, v in (line.split() for line in (w / "ordered" / (name + ".joint")).open())
            }
            assert fused.keys() == caps.keys()
            return {key: min(value, fused[key]) for key, value in caps.items()}

        joint = tighten(joint, "plain")
        proper_totals = Counter()
        for (a, b), m in joint.items():
            proper_totals[a] += m
        joint = tighten(joint, "pair-dense")
        self.caps = {}
        self.rows = {}
        self.objective = {}

        def add(key, terms, bound):
            if wanted is not None and key not in wanted and key[0] != "tail":
                return
            d = {v: k for v, k in terms if k and self.caps.get(v, 0)}
            if d:
                self.rows[key] = (d, Q(bound))

        totals = Counter()
        for (a, b), m in joint.items():
            totals[a] += m
        coeffs = defaultdict(list)
        for (a, b), v in joint.items():
            if a > b or not lo <= sum(SHAPES[a]) <= hi:
                continue
            u = ("x", a, b)
            self.caps[u] = v if a == b else 2 * v
            self.objective[u] = 1
            if a == b:
                coeffs[a].append((u, 1))
            else:
                coeffs[a].append((u, Q(1, 2)))
                coeffs[b].append((u, Q(1, 2)))
        for a, L in coeffs.items():
            s = SHAPES[a]
            u = ("y", a)
            self.caps[u] = Q(totals[a], perms(s))
            items = [(u, perms(s))] + [(v, -z) for v, z in L]
            add(("link+", a), items, 0)
            add(("link-", a), [(v, -z) for v, z in items], 0)
        # Keep the rows supporting the old certified bound, plus available
        # constraints from the four other objectives at overlapping ranks.
        old = set()
        for line in (ROOT.parent / "sudoku-box-operators" / "dual.txt").read_text().splitlines():
            L, H, k, i, j, n, _ = line.split()
            if max(lo, int(L)) <= min(hi, int(H)):
                old.add((k, int(i), int(j), int(n)))
        oldrows = defaultdict(list)
        for a in coeffs:
            for r, c in column(SHAPES[a]):
                if r in old:
                    oldrows[r].append((("y", a), c * perms(SHAPES[a])))
        for r, L in oldrows.items():
            add(("old",) + r, L, rhs[r])
        H = defaultdict(Counter)
        for line in (w / "private.txt").read_text().splitlines():
            kind, i, j, k, e, v = line.split()
            H[kind, int(i), int(j), int(k)][int(e)] = int(v)
        L = defaultdict(Counter)
        for line in (w / "losscounts.txt").read_text().splitlines():
            kind, i, j, k, e, v = line.split()
            L[kind, int(i), int(j), int(k)][int(e)] = int(v)
        eh = {}
        eb = {}
        for line in (w / "spectral.joint.edges").read_text().splitlines():
            i, j, k, v = map(int, line.split())
            eb[i, j, k] = Q(v * GRIDS, pivot(i, j))
        for (k, i, j, n), v in rhs.items():
            if k == "exits":
                eh[i, j, n] = Q(v, pivot(i, j))
        # Each variable counts an exact combination of labelled strip sizes.
        # Only a finite induced part of the rank graph is needed.
        states = {}
        for a, s in enumerate(SHAPES):
            if max(s) > 22 or sum(s) > min(54, hi + 9) or sum(s) < max(0, lo - 1):
                continue
            for f in product(range(2), repeat=3):
                u = state(s, f)
                if u in states:
                    continue
                count = sum(f)
                pos = 0 if count in (0, 3) else f.index(1 if count == 1 else 0)
                i, j = s[:pos] + s[pos + 1 :]
                k = s[pos]
                kind = ("allend", "twoend", "chain", "point")[count]
                limit = Q(rhs[kind, i, j, k], pivot(i, j))
                self.caps[u] = limit
                states[u] = (s, f)
            six = ("six", a)
            self.caps[six] = Q(proper_totals[a], perms(s))
            states[six] = (s, (2, 2, 2))

        def get(s, f):
            return ("six", shape_id(tuple(sorted(s)))) if f[0] == 2 else state(s, f)

        for u, (s, f) in states.items():
            if not self.caps[u]:
                continue
            a = shape_id(s)
            y = ("y", a)
            add(("min", u), [(y, 1), (u, -1)], 0)
            if f[0] == 2:
                add(("sub", u), [(u, 1), (state(s, (1, 1, 1)), -1)], 0)
            else:
                for p in range(3):
                    if f[p]:
                        g = list(f)
                        g[p] = 0
                        add(("sub", u, p), [(u, 1), (state(s, g), -1)], 0)
            for p, k in enumerate(s):
                if k == 0 or (p and (s[p - 1], f[p - 1]) == (k, f[p])):
                    continue
                i, j = sorted(s[:p] + s[p + 1 :])
                both = f[0] == 2
                cnt = sum(f)
                if both or cnt == 3:
                    family = "local"
                elif cnt == 2 and f[p] == 0:
                    family = "single"
                else:
                    family = "free"
                exits = both or bool(f[p])
                raw = H[family, i, j, k]
                # All loads used below decrease with the private rank e, so
                # moving a limited endpoint budget to the first bins is safe.
                available = self.caps[u]
                bins = []
                for e, v in sorted(raw.items()):
                    take = min(available, Q(v, pivot(i, j)))
                    bins.append((e, take))
                    available -= take
                    if not available:
                        break
                for d in (1, 2, 3) if exits else (1, 2, 3, 5):
                    if k < d:
                        continue
                    source = list(s)
                    source[p] -= d
                    prev = get(source, f)
                    if prev not in states or not self.caps[prev]:
                        continue
                    n = k - d
                    family_loss = "filtered" if cnt == 3 or both else "unfiltered"

                    def edge_at(rank):
                        if both:
                            return eb[i, j, rank]
                        if cnt == 3:
                            return eh[i, j, rank]
                        return Q(
                            sum(e * v for e, v in L[family_loss, i, j, rank].items()), pivot(i, j)
                        )

                    loss = (
                        sum(
                            edge_at(n + j)
                            * Q(comb(n + j, j) * comb(26 - n - j, d - j - 1), d * comb(d - 1, j))
                            for j in range(d)
                        )
                        if exits
                        else 0
                    )
                    shifts = (0, 2) if exits and d > 1 else (0, 1, 2, 3, 5, 8)
                    # Allow an unused source budget. Subtracting a threshold
                    # from the addition count restricts the loss to its tail.
                    source_tails = {}
                    if exits and not both and d == 1:
                        for subtract in (1, 2, 4, 7):
                            if subtract >= 27 - n:
                                continue
                            available = self.caps[prev]
                            cost = 0
                            for lost, v in sorted(L[family_loss, i, j, n].items(), reverse=True):
                                if lost <= subtract:
                                    break
                                take = min(available, Q(v, pivot(i, j)))
                                cost += take * (lost - subtract)
                                available -= take
                                if not available:
                                    break
                            source_tails[subtract] = cost
                    if d == 1 and exits and not both and (u, p) in tail_arcs:
                        # Replay arbitrary integer slopes on the two one-step
                        # degree distributions, retaining only certified rows.
                        slopes = tail_arcs[u, p]
                        up_cache = {}
                        down_cache = {}
                        for shift, subtract in slopes:
                            if not (0 <= shift <= k and 0 <= subtract <= 27 - n):
                                continue
                            if shift not in down_cache:
                                down_cache[shift] = sum(v * max(0, shift - e) for e, v in bins)
                            if subtract not in up_cache:
                                available = self.caps[prev]
                                cost = 0
                                for lost, v in sorted(
                                    L[family_loss, i, j, n].items(), reverse=True
                                ):
                                    if lost <= subtract:
                                        break
                                    take = min(available, Q(v, pivot(i, j)))
                                    cost += take * (lost - subtract)
                                    available -= take
                                    if not available:
                                        break
                                up_cache[subtract] = cost
                            add(
                                ("tail", u, p, shift, subtract),
                                [(prev, 27 - n - subtract), (y, k - shift), (u, shift - k)],
                                up_cache[subtract] + down_cache[shift],
                            )
                    for shift in shifts:
                        if k - shift < d:
                            continue
                        threshold = comb(k - shift, d)
                        excess = sum(v * max(0, comb(k - e, d) - threshold) for e, v in bins)
                        terms = [(y, threshold), (u, -threshold)]
                        outdegree = comb(27 - n, d)
                        add(("degree", u, p, d, shift), [(prev, outdegree)] + terms, loss + excess)
                        if shift in (0, 2):
                            for subtract, cost in source_tails.items():
                                add(
                                    ("loss", u, p, shift, subtract),
                                    [(prev, outdegree - subtract)] + terms,
                                    cost + excess,
                                )
        # In a minimal mask h+v<=2k, where h and v are its two score sums.
        # Transposition exchanges the two marginal distributions. For each
        # threshold one of h<=t and v<=2k-t-1 must hold.
        score = defaultdict(Counter)
        for line in (w / "scorecounts.txt").read_text().splitlines():
            i, j, k, e, v = map(int, line.split())
            score[shape_id((i, j, k))][e] = v
        byrank = defaultdict(list)
        for a in coeffs:
            byrank[sum(SHAPES[a])].append(a)
        for k, states_at_k in byrank.items():
            cutoffs = range(max(0, k - 12), k + 1)
            for t in cutoffs:
                cut = (t, 2 * k - t - 1)
                fixed = {
                    a: [sum(v for e, v in score[a].items() if e <= z) for z in cut]
                    for a in states_at_k
                }
                for percent in (3, 15, 40, 75, 100):
                    cost = 0
                    terms = []
                    for a in states_at_k:
                        n = perms(SHAPES[a])
                        u = ("y", a)
                        coef = 1
                        for count in fixed[a]:
                            if count * 100 <= percent * self.caps[u]:
                                cost += n * count
                            else:
                                coef -= 1
                        terms.append((u, n * coef))
                    if any(c > 0 for _, c in terms):
                        add(("score", k, t, percent), terms, cost)
        # Intersect the antichain below a proper endpoint with the subcube
        # that contains every native private clue. Count in 54 and 81 cells.
        for D, frozen in [(81, 0)] + [(54, i) for i in range(23)]:
            rank = defaultdict(list)
            for a in coeffs:
                s = SHAPES[a]
                n = sum(s)
                if D == 81:
                    multi = perms(s)
                else:
                    if frozen not in s:
                        continue
                    other = list(s)
                    other.remove(frozen)
                    multi = 1 if other[0] == other[1] else 2
                    n -= frozen
                rank[n].append((("y", a), multi))
            if not rank:
                continue
            endcap = Counter()
            for (kind, i, j, n), v in rhs.items():
                if D == 81 and kind == "allend":
                    endcap[i + j + n] += Q(v, 3)
                elif D == 54 and kind == "twoend" and n == frozen:
                    endcap[i + j] += Q(v, 3)
            for b in range(1, 58 if D == 81 else 41):
                bins = []
                available = endcap[b]
                for e, v in sorted(H["total" if D == 81 else "double", frozen, 0, b].items()):
                    amount = min(available, Q(v, 1 if D == 81 else 3))
                    bins.append((e, amount))
                    available -= amount
                    if not available:
                        break
                if not bins:
                    continue
                for gap in (0, 3):
                    h = min(b - gap, max(rank))
                    if h < min(rank):
                        continue
                    for length in (4, 9):
                        l = max(h - length, min(rank))
                        for e0 in (3, 7, 11):
                            if l < e0:
                                continue
                            terms = []
                            for n in range(l, h + 1):
                                weight = Q(comb(D - n, b - n), comb(b - e0, b - n))
                                terms.extend((u, m * weight) for u, m in rank[n])
                            cost = sum(
                                v * max(Q(comb(b - e, b - z), comb(b - e0, b - z)) for z in (l, h))
                                for e, v in bins
                            )
                            add(("private", D, frozen, b, l, h, e0), terms, cost)
