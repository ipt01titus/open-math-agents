"""Cross-check move legality, check and zeroing flags against python-chess 1.11.2."""
from random import Random
import chess,subprocess
rng=Random(17072026)
positions=[]
flags=set()
def observe(b):
    pos=' '.join(m.uci() for m in b.move_stack)
    flags.update(
        name for name,method in [('ep',b.is_en_passant),('castle',b.is_castling),('promotion',lambda m:m.promotion)]
        if any(method(m) for m in b.legal_moves)
    )
    row=[m.uci()+str(int(b.is_zeroing(m))) for m in b.legal_moves]
    positions.append((pos,int(b.is_check()),sorted(row)))
for path in ['e4 g5 e5 f5','e4 e5 Nf3 Nc6 Bc4 Bc5','a4 b5 axb5 a5 b6 a4 b7 a3 bxa8=Q','f3 e5 g4 Qh4#']:
    b=chess.Board()
    for m in path.split():
        observe(b);b.push_san(m)
    observe(b)
for game in range(250):
    b=chess.Board()
    for t in range(135):
        observe(b)
        legal=list(b.legal_moves)
        if not legal:break
        if game<100 and t%2==game%2:legal=[m for m in legal if b.is_zeroing(m)] or legal
        b.push(rng.choice(legal))
res=subprocess.check_output(['./split','list'],input=''.join(pos+'\n' for pos,*_ in positions),text=True)
assert len(res.splitlines())==len(positions)
for (pos,check,row),line in zip(positions,res.splitlines()):
    seen,*moves=line.split()
    assert int(seen)==check and sorted(moves)==row,(pos,check,row,seen,sorted(moves))
assert len(flags)==3
print('python-chess',chess.__version__,len(positions),'positions all agree',sorted(flags))
