"""Find or replay exact rational Sudoku upper-bound certificates."""

import argparse
import importlib.util
import json
import sys
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=Path)
    parser.add_argument("tables", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--search", action="store_true")
    parser.add_argument("--interval", nargs=2, type=int, default=[0, 81])
    parser.add_argument("--propose", type=Path)
    parser.add_argument("--seed", type=Path, action="append", default=[])
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    base, tables, out = (p.resolve() for p in (args.base, args.tables, args.output))
    out.mkdir(exist_ok=True, parents=True)
    src = base / "research"
    spec = importlib.util.spec_from_file_location(
        "chain_dual", src / "sudoku-chain-threshold/dual.py"
    )
    chain = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(chain)
    old = chain.load(base)
    make, v, _, _, _, _ = old.setup(base, tables)
    if (tables / "boolean-lift").exists():
        from boolean_paths import full_payment
        import path_prices

        path_prices.restored = full_payment
    lo, hi = args.interval
    name = f"dual-{lo}-{hi}.b85"
    if args.search:
        sys.path.insert(0, str(src / "sudoku-two-way"))
        from discover import optimize, save

        banks = [
            old.read(p)
            for p in sorted((src / "sudoku-chain-threshold").glob("dual-*.b85"))
        ]
        banks.extend(old.read(p / name) for p in args.seed if (p / name).exists())
        keys = {old.tup(k) for e in banks for k, n, d in e}
        from flow import SHAPES

        keys.update((d, j) for d in ("link-", "link+") for j in range(len(SHAPES)))
        for r, i, w, p, _ in json.loads((tables / "priced.json").read_text()):
            if len(w) > 1 or p:
                keys.add(("kk", r, i, tuple(map(tuple, w)), tuple(map(tuple, p))))
        keys.update(k for e in banks for k in chain.fused(e))
        s = make(lo, hi, keys, args.full)
        e, _, _ = optimize(s)
        bank = [e]
        print("first dual located", lo, hi, flush=True)
        for _ in range(2):
            new = set(chain.fused(e)) - keys
            if not new:
                break
            extra = make(lo, hi, new, False)
            s.rows.update({k: extra.rows[k] for k in new if k in extra.rows})
            keys.update(new)
            e, _, _ = optimize(s)
            bank.append(e)
        for e in banks:
            bank.append([entry for entry in e if old.tup(entry[0]) in s.rows])
        e = min(bank, key=lambda t: v.prior.previous.evaluate(s, t))
        save(out / name, e)
    else:
        e = old.read(out / name)
        s = make(lo, hi, {old.tup(k) for k, n, d in e}, False)
    if args.propose:
        from propose import propose

        propose(s, e, args.propose)
    bound = v.prior.previous.evaluate(s, e)
    assert bound == v.common_denominator_bound(s, e)
    print(lo, hi, bound, flush=True)
    result = out / f"result-{lo}-{hi}.txt"
    if args.search:
        result.write_text(str(bound) + "\n")
    else:
        assert int(result.read_text()) == bound


if __name__ == "__main__":
    main()
