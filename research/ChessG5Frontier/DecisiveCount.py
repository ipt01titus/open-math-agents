"""Lower bounds on forced White wins conditional on a decisive result at the root.
Counting uses piece placement alone to keep different outputs visibly distinct."""
from collections import defaultdict
from pathlib import Path
import json
import chess
import sys
w=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else Path(__file__).resolve().parent
files='abcdefgh'
source=defaultdict(set)
rows={f:{} for f in files}
b=chess.Board()
for f in files:
    for a in list(b.legal_moves):
        b.push(a);b.push_uci(f+'7'+f+'5')
        for m in list(b.legal_moves):
            b.push(m);out={}
            for r in list(b.legal_moves):
                zero=b.is_zeroing(r)
                b.push(r);state=b.board_fen();b.pop()
                assert state not in out
                out[state]=zero;source[state].add(f)
            b.pop()
            rows[f][a.uci()+' '+m.uci()]=out
        b.pop();b.pop()
report={}
for f in files:
    vals=rows[f]
    score=lambda states: (len(states),sum(states.values()),sum(source[k]=={f} for k in states),sum(source[k]=={f} and value for k,value in states.items()))
    obs={key:score(states) for key,states in vals.items()}
    report[f]={'prefixes':len(vals),'minimum':[min(v[j] for v in obs.values()) for j in range(4)]}
print(json.dumps(report))
totals=[sum(v['minimum'][j] for v in report.values()) for j in range(4)]
print('sums (all paths, zeroing paths, exclusive boards, exclusive zeroing boards)',totals)

# Allocate every physical board to the earliest eligible black first move in
# a fixed ordering. The resulting eight classes are disjoint even when the
# eight unknown winning prefixes happen to commute.
def disjoint_order(zero_only):
    from collections import Counter
    fs={f:1<<i for i,f in enumerate(files)}
    possible=defaultdict(int)
    for f in files:
        for states in rows[f].values():
            for k,z in states.items():
                if z or not zero_only:possible[k]|=fs[f]
    eligible={}
    for f in files:
        patterns={tuple(sorted(Counter(possible[k] for k,z in states.items() if z or not zero_only).items())) for states in rows[f].values()}
        eligible[f]={}
        for mask in range(256):
            if mask & fs[f]:continue
            eligible[f][mask]=min(sum(n for m,n in pattern if not m&mask) for pattern in patterns)
    best={0:(0,'')}
    for mask in range(256):
        if mask not in best:continue
        for f in files:
            if mask & fs[f]:continue
            new=mask|fs[f];value=best[mask][0]+eligible[f][mask]
            if new not in best or value>best[new][0]:best[new]=(value,best[mask][1]+f)
    number,order=best[255]
    # Independent pass: directly count the boards assigned to each first move
    # for every possible White prefix, using the selected order.
    owner={k:next(f for f in order if fs[f]&m) for k,m in possible.items()}
    minima=[min(sum(owner[k]==f for k,z in states.items() if not zero_only or z) for states in rows[f].values()) for f in order]
    assert sum(minima)==number
    return {'order':order,'minima':minima,'lower_bound':number}
details={'distinct_boards':disjoint_order(False),'distinct_reset_boards':disjoint_order(True)}
print(details)

# For each possible winning prefix count the replies known to rule out short
# forced mates. All candidate end boards in this calculation are file-disjoint.
positions=(w/'replies.fen').read_text().splitlines()
dists=list(map(int,(w/'replies-Probe.txt').read_text().splitlines()))
assert dists==list(map(int,(w/'replies-ProbeIndependent.txt').read_text().splitlines()))
long8=set(map(int,(w/'fallback-ids.txt').read_text().splitlines()))
assert len(long8)==1198
for impl in ('Probe','ProbeIndependent'):
    assert list(map(int,(w/f'fallback-{impl}.txt').read_text().splitlines()))==[0]*1198
floors={f:[] for f in files}
seen=defaultdict(set)
for row in (w/'prefixes.tsv').read_text().splitlines():
    seq,ids=row.split('\t')
    a,black,m=seq.split()
    f=black[0]
    if black!=f+'7'+f+'5':continue
    subset=[int(i) for i in ids.split() if i!='-' and not dists[int(i)]]
    def layouts(xs):return {positions[i].split()[0] for i in xs}
    bounds=[len(layouts(subset)),len(layouts([i for i in subset if i in long8]))]
    assert layouts(subset)<=rows[f][a+' '+m].keys()
    for key in layouts(subset):seen[key].add(f)
    floors[f].append(bounds)
assert all(len(fs)==1 for fs in seen.values())
for f in files:assert len(floors[f])==len(rows[f])
limited={f:[min(v[j] for v in floors[f]) for j in range(2)] for f in files}
res={'files':report,'totals':totals,'disjoint_assignment':details,'long_wins':limited}
print('minimum wins beyond horizons (White moves 7 and 8)',limited)
if (w/'decisive-boards.tsv').exists():
    independent=defaultdict(dict)
    for line in (w/'decisive-boards.tsv').read_text().splitlines():
        seq,placement,zero=line.split('\t')
        a,black,m,r=seq.split()
        bucket=independent[(black[0],a+' '+m)]
        assert placement not in bucket
        bucket[placement]=bool(int(zero))
    assert independent=={(f,seq):data for f in files for seq,data in rows[f].items()}
    print('Independent Disservin generator matched every continuation and zeroing flag.')
expected=json.dumps(res,indent=2)+'\n'
assert totals[:2]==[123,73] and details['distinct_boards']['lower_bound']==111 and details['distinct_reset_boards']['lower_bound']==61
assert sum(v[0] for v in limited.values())==19 and sum(v[1] for v in limited.values())==2
out=w/'decisive-counts.json'
if out.exists(): assert out.read_text()==expected
else: out.write_text(expected)
