"""One complete check from both initial turns, without invoking the solver."""
import json
import chess
import opening
import audit
import f2

if __name__ == '__main__':
    print("python-chess package chess", chess.__version__)
    roots, royal = opening.opening()
    assert opening.used == {(k,t) for k,v in opening.BOOK.items() for t in v}
    for position in royal.values():
        roots.update(f2.handle(position))
    print("After Kxf2", dict(f2.STATS), flush=True)
    required = sorted(str(n)+b for b,n in roots)
    assert required == json.loads((opening.HERE/'roots.json').read_text())
    print("Verified handoffs to", len(required), "layouts with budgets", flush=True)
    audit.verify(json.loads((opening.HERE/'cert.json').read_text()),required)
    print("Both colors passed through and including capture 3.")
