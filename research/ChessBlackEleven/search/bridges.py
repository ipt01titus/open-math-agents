"""Verify the earlier tables used after ...Nf6 against their manifest."""
from hashlib import sha256
from pathlib import Path
base=Path('../ChessBlackTen')
digest={l[66:]:l[:64] for l in (base/'SHA256SUMS').read_text().splitlines()}
def check(name,lines):
 p=f'logs/{name}.log'
 data=(base/p).read_bytes()
 assert sha256(data).hexdigest()==digest[p],p
 assert data.decode().splitlines()==lines,p
for t in (16,23,24,25,26,27,28,29,30,31):
 if t!=31:
    middle=t in (27,28,29)
    check(('off' if middle else 'pre')+str(t),
          ([f'{t} separate 20 9'] if middle else [])+[f'{t} Nf6, Qd7 on wait, PASS'])
 prefix='G6 ' if t==31 else ''
 check('late-alt23' if t==23 else f'late-{t}',
       [f'Core {0xffffffff^(1<<t)}, R{r}, {prefix}remaining 5/3, PASS' for r in ('a8','c8')])
check('h4upper',[f'4.h5 Nf6, immediate target {t} PASS' for t in (30,29,28,27,26,25,23,22,19,18)])
check('h5gate',[f'5.{k}h5 Qd7 6.Xe6 except B,Q paired with N,R, PASS' for k in 'PNBRQ']+
      ['5.h5 Qd7 changes except e6, PASS'])
print('Earlier wait and target tables agree.')
import chess
def opening(ply):
 b=chess.Board()
 for m in ply.split():b.push_uci(m)
 return b.fen(en_passant='fen').rsplit(' ',2)[0]
for first in ('e2e3','e2e4'):
 for bishop in ('f1a6','f1b5'):
    x=opening(f'{first} b8c6 d1h5 d7d6 {bishop} g8f6')
    y=opening(f'{first} b8c6 {bishop} d7d6 d1h5 g8f6')
    assert x==y
assert opening('e2e4 b8c6 d1h5 d7d6 e4e5')==opening('e2e4 b8c6 e4e5 d7d6 d1h5')
print('All five reversed pairs coincide.')
