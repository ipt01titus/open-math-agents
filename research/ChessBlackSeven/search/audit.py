"""Re-run the C++ tests and check every distinct bishopEscape diagram with python-chess.
Supply the path to ChessBlackSeven as an optional argument. No project file is edited.
"""
from pathlib import Path
import subprocess
import sys
import tempfile
import chess

root = Path(sys.argv[1]).resolve() if len(sys.argv)>1 else Path(__file__).resolve().parents[1]
src = root / 'search'
headers = root.parent / 'ChessBlackFive' / 'search'

# Add an observation immediately before the successful return, in a temporary copy.
dump = r"""
   if(core!=half || (s&64) || (o&b.o) || ((o|b.o)&~half))abort();
   string row(32,'.');
   for(int t=0;t<32;t++)if(b.o&bit(t))row.at(t)="pnbrqk"[b.at(t)];
   for(int j=0;j<n;j++)row.at(a[j].t)="PNBRQK"[a[j].k];
   cerr<<row<<" "<<s<<'\n';
"""

def replay(tmp):
    source = (src / 'cover.hpp').read_text()
    i = source.index('   return true;\n }\n bool lives(',source.index(' bool bishopEscape('))
    (tmp / 'cover.hpp').write_text(source[:i]+dump+source[i:])
    distinct = set()
    for test, args in [('early',('4','5')), ('late',('a8R','c8R','c8N'))]:
        (tmp / (test+'.cpp')).write_bytes((src / (test+'.cpp')).read_bytes())
        subprocess.run(['g++','-std=c++17','-O3','-march=native','-I'+str(headers),
                       test+'.cpp','-o',test],cwd=tmp,check=True)
        for arg in args:
            run = subprocess.run(['./'+test,arg],cwd=tmp,check=True,capture_output=True,text=True)
            assert 'PASS' in run.stdout
            lines = run.stderr.splitlines()
            for line in lines:
                row, supply = line.split()
                assert len(row)==32 and 0<=int(supply)<64
                distinct.add(row)
            print(test,arg,len(lines),'calls returning true')
    return distinct

def verify(row):
    # Partial board only. No assumption of reachability or a known outside king.
    p = chess.Board(None)
    p.turn = chess.BLACK
    for i,c in enumerate(row):
        if c!='.':
            p.set_piece_at(chess.square_mirror(i),chess.Piece.from_symbol(c))
    kings = p.pieces(chess.KING,chess.BLACK)
    assert len(kings)==1
    king = next(iter(kings))
    sources = []
    for target in (chess.D7,chess.F7):
        m = chess.Move(king,target)
        assert p.is_pseudo_legal(m) and p.piece_type_at(target)!=chess.KING
        q = p.copy(stack=False)
        q.push(m)
        assert q.king(chess.BLACK)==target
        assert not q.is_attacked_by(chess.WHITE,target)
        origins = []
        # Only one exterior man at a time. Removing every other blocker
        # can enlarge his attack set and cannot hide a genuine attack.
        for sq in range(32):
            for kind in (chess.PAWN,chess.KNIGHT,chess.BISHOP,chess.ROOK,chess.KING):
                q.set_piece_at(sq,chess.Piece(kind,chess.WHITE))
                if target in q.attacks(sq):
                    assert kind==chess.BISHOP and chess.BB_SQUARES[sq]&chess.BB_LIGHT_SQUARES
                    origins.append(chess.square_name(sq))
                q.remove_piece_at(sq)
        sources.append(origins)
    assert set(sources[0]).isdisjoint(sources[1])
    return p.board_fen(), p.is_check(), sources

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    with tempfile.TemporaryDirectory() as loc:
        rows = replay(Path(loc))
    assert rows
    cases = [verify(r) for r in sorted(rows)]
    print(len(rows),'distinct interior diagrams, both exits checked, PASS')
    fen, check, (a,b) = next(c for c in cases if c[1] and all(c[2]))
    print('Sample interior (outside unknown)',fen)
    print('Possible outside bishop origins for d7',*a,'and for f7',*b)
