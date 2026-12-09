from pathlib import Path
import hashlib,json
import chess
p=Path(__file__).resolve().parent
for line in (p/'Daten-SHA256.txt').read_text().splitlines():
    digest,name=line.split()
    assert hashlib.sha256((p/name).read_bytes()).hexdigest()==digest, name
for key,r in json.loads((p/'rook-wins.json').read_text()).items():
    b=chess.Board()
    for i in range(0,len(key),4): b.push_uci(key[i:i+4])
    assert len(r['branches'])==1
    for m in r['branches'][0]:
        assert b.outcome(claim_draw=True) is None
        if b.turn==chess.BLACK:assert [x.uci() for x in b.legal_moves]==[m]
        b.push_uci(m)
    assert b.is_checkmate() and b.turn==chess.BLACK
print('Both material tables and the two forced mates match.')
