"""Verify that no labelled, uniquely solvable, minimal 9x9 Sudoku has 50 clues.

Run `python3 verify.py` alongside the bundled proofs/ directory (Python 3.10+).
Run `python3 verify.py --solver /path/to/cadical` to regenerate the certificates.
The default run constructs every CNF and checks the supplied LRAT refutations
by reverse unit propagation. It requires no SAT solver or external libraries.
See README.md for the mathematical reduction behind the finite computation.
"""
import argparse
import gzip
from itertools import combinations, combinations_with_replacement, permutations
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
BOXES = range(9)
PERMS = list(permutations(range(3)))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def positions(mask):
    return [divmod(b, 3) for b in BOXES if (mask >> b) & 1]


def orbit(mask):
    cells = positions(mask)
    images = set()
    for r in PERMS:
        for c in PERMS:
            regular = [(r[i], c[j]) for i, j in cells]
            images.add(sum(1 << (3*a+b) for a, b in regular))
            images.add(sum(1 << (3*b+a) for a, b in regular))
    return images


class Formula:
    def __init__(self):
        self.size = 0
        self.clauses = []

    def variables(self, count):
        first = self.size + 1
        self.size += count
        return list(range(first, self.size + 1))

    def exactly_one(self, variables):
        self.clauses.append(variables)
        self.clauses.extend([-a, -b] for a, b in combinations(variables, 2))

    def at_least(self, variables, target):
        # Forbid k+1 false entries. An auxiliary threshold is forced as soon
        # as its prefix contains that many false variables.
        k = len(variables) - target
        require(k >= 0, 'target outside range')
        previous = []
        for i, x in enumerate(variables):
            current = self.variables(1 + min(i, k))
            self.clauses.append([x, current[0]])
            for j, old in enumerate(previous):
                self.clauses.append([-old, current[j]])
                if j+1 < len(current):
                    self.clauses.append([-old, x, current[j+1]])
            if len(current) > k:
                self.clauses.append([-current[k]])
            previous = current

    def write(self, path):
        with path.open('w') as stream:
            print('p cnf', self.size, len(self.clauses), file=stream)
            for clause in self.clauses:
                print(*clause, 0, file=stream)


def incoming_formula(mask, target):
    coords = positions(mask)
    h = len(coords)
    holes = set(coords)
    moves = []
    for p in permutations(range(h)):
        if {(coords[i][0], coords[p[i]][1]) for i in range(h)} != holes:
            continue
        moved = sum(1 << (h*i+p[i]) for i in range(h) if i != p[i])
        if moved:
            moves.append(moved)
    edges = [i for i in range(h*h) if any(s & (1 << i) for s in moves)]
    formula = Formula()
    assigned = dict(zip(edges, formula.variables(len(edges))))
    terms = {}
    for e in edges:
        # A witness placement for e must avoid all other assigned edges.
        # Inclusion-minimal sets of companion edges suffice for the disjunction.
        possible = {s ^ (1 << e) for s in moves if s & (1 << e)}
        minimal = []
        for s in sorted(possible, key=lambda x: (x.bit_count(), x)):
            if not any((t & s) == t for t in minimal):
                minimal.append(s)
        choices = [-assigned[e]]
        for s in minimal:
            if s not in terms:
                term, = formula.variables(1)
                terms[s] = term
                for a in edges:
                    if s & (1 << a):
                        formula.clauses.append([-term, -assigned[a]])
            choices.append(terms[s])
        formula.clauses.append(choices)
    formula.at_least(list(assigned.values()), target)
    return formula


def native_formula(masks):
    formula = Formula()
    cells = range(81)
    box = [3*(x//27) + (x%9)//3 for x in cells]
    units = [[9*r+c for c in BOXES] for r in BOXES]
    units += [[9*r+c for r in BOXES] for c in BOXES]
    units += [[x for x in cells if box[x] == b] for b in BOXES]
    grid = [formula.variables(81) for _ in masks]
    blank = formula.variables(81)
    for x in cells:
        formula.exactly_one([digit[x] for digit in grid])
    for mask, digit in zip(masks, grid):
        for unit in units:
            formula.exactly_one([digit[x] for x in unit])
        for x in cells:
            formula.clauses.append([-digit[x], blank[x] if mask & (1 << box[x]) else -blank[x]])
    # Within each band and each stack, independently permute rows/columns
    # to put digit zero at local coordinates (stack,band) in each box.
    for r in range(3):
        for s in range(3):
            formula.clauses.append([grid[0][9*(3*r+s) + (3*s+r)]])
    for mask, digit in zip(masks, grid):
        for removed in BOXES:
            if mask & (1 << removed):
                continue
            alternative = formula.variables(81)
            for unit in units:
                formula.exactly_one([alternative[x] for x in unit])
            for x in cells:
                free = box[x] == removed or mask & (1 << box[x])
                formula.clauses.append([-alternative[x], blank[x] if free else digit[x]])
    return formula


def check_proof(formula, stream):
    """Verify the deletion/RUP fragment of textual LRAT. Reject every other step."""
    clauses = {i: tuple(c) for i, c in enumerate(formula.clauses, 1)}
    last_id = len(clauses)
    for line in stream:
        parts = line.split()
        require(len(parts) >= 3, 'short LRAT line')
        if parts[1] == 'd':
            require(parts[-1] == '0', 'unterminated deletion')
            for reference in parts[2:-1]:
                del clauses[int(reference)]
            continue
        numbers = list(map(int, parts))
        mark = numbers.index(0, 1)
        number, clause, hints = numbers[0], numbers[1:mark], numbers[mark+1:-1]
        require(number > last_id and numbers[-1] == 0, 'invalid LRAT addition')
        last_id = number
        require(all(0 < abs(x) <= formula.size for x in clause), 'invalid literal')
        truth = {-x for x in clause}
        require(not any(-x in truth for x in truth), 'tautological addition is unsupported')
        conflict = False
        for hid in hints:
            require(hid > 0 and not conflict, 'invalid or unsupported LRAT hint')
            unit = [x for x in clauses[hid] if -x not in truth]
            require(len(unit) <= 1, 'hint is not unit or conflicting')
            if not unit:
                conflict = True
            else:
                truth.add(unit[0])
        require(conflict, 'addition has no contradiction')
        if not clause:
            return
        clauses[number] = tuple(clause)
    raise ValueError('proof ended before the empty clause')


def certify(name, formula, solver):
    path = ROOT / 'proofs' / (name + '.lrat.gz')
    if solver:
        path.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory() as tmp:
            cnf, proof = Path(tmp)/'input.cnf', Path(tmp)/'proof.lrat'
            formula.write(cnf)
            result = subprocess.run([solver, '-q', '--lrat', '--no-binary', str(cnf), str(proof)],
                                    stdout=subprocess.DEVNULL)
            require(result.returncode == 20, 'solver did not produce UNSAT for ' + name)
            with gzip.open(path, 'wb') as out:
                out.write(proof.read_bytes())
    with gzip.open(path, 'rt') as stream:
        check_proof(formula, stream)
    print('Verified', name, flush=True)


def shapes(solver):
    # An impossibility at target t bounds capacity by t-1 for its whole orbit.
    refinements = {}
    for mask, target in [(63, 22), (127, 28), (239, 26)]:
        certify(f'incoming-{mask}-{target}', incoming_formula(mask, target), solver)
        for m in orbit(mask):
            refinements[m] = target-1
    table = {}
    for m in range(512):
        coords = positions(m)
        h = len(coords)
        rows = [sum(a == i for a, b in coords) for i in range(3)]
        cols = [sum(b == j for a, b in coords) for j in range(3)]
        if 0 in rows and 0 in cols:
            continue
        extra = [rows[b//3]*cols[b%3]-1 if m & (1 << b) else 0 for b in BOXES]
        total = sum(extra)
        capacity = 0
        for t in range(total+1):
            n = min(t, h)
            capacity = max(capacity, min(total-t, n*n-max(0, 2*n-h)))
        table[m] = (min(capacity, refinements.get(m, capacity)), extra)
    return table


def local_rows_and_columns():
    table = set()
    for m in range(512):
        available = [b for b in BOXES if not m & (1 << b)]
        rows = {b for b in available if m & (7 << (3*(b//3)))}
        cols = {b for b in available if m & (73 << (b%3))}
        for r in range(len(rows)+1):
            for c in range(len(cols)+1):
                if r+c <= len(rows | cols):
                    table.add((m.bit_count(),r,c))
    return table


def plausible(masks, table, local):
    demand = [sum(not (m & (1 << b)) for m in masks) for b in BOXES]
    for b in BOXES:
        r = sum(not (m & (7 << (3*(b//3)))) for m in masks)
        c = sum(not (m & (73 << (b%3))) for m in masks)
        if (9-demand[b],r,c) not in local:
            return False
    for subset in range(1,512):
        boxes = [b for b in BOXES if subset & (1 << b)]
        needed = sum(demand[b] for b in boxes)
        supply = sum(min(table[m][0],sum(table[m][1][b] for b in boxes)) for m in masks)
        if needed > supply:
            return False
    return True


def verify(solver):
    table = shapes(solver)
    by_clues = {i: [m for m in table if m.bit_count() == 9-i] for i in range(7)}
    cap = [max(table[m][0] for m in by_clues[i]) for i in range(7)]
    profiles = [p for p in combinations_with_replacement(range(7),9)
                if sum(p) == 50 and sum(cap[i] for i in p) >= 50]
    require(profiles == [(2,6,6,6,6,6,6,6,6)], 'unexpected surviving digit profile')
    rare = {m for m in by_clues[2] if table[m][0]+8*cap[6] >= 50}
    common = [m for m in by_clues[6] if table[m][0]+7*cap[6]+cap[2] >= 50]
    require(rare == orbit(127), 'rarest mask has extra orbits')
    require(common == [7,56,73,146,292,448], 'expected six strips')
    local = local_rows_and_columns()
    survivors = [(127,)+rest for rest in combinations_with_replacement(common,8)
                 if plausible((127,)+rest, table, local)]
    require(len(survivors) == 8, 'expected eight cases')
    for masks in survivors:
        certify('grid-'+'-'.join(map(str,masks)), native_formula(masks), solver)
    print('All eight cases contradict a necessary condition for minimality. No 50-clue puzzle is minimal.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--solver', help='regenerate the bundled proofs with a CaDiCaL executable')
    verify(parser.parse_args().solver)
