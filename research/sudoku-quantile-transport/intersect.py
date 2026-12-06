"""Round up the conditional class totals and intersect probability tables."""

from pathlib import Path
import array
import gzip
import sys


def normalize(raw, base, out):
    normalizers = [int(line.split(maxsplit=2)[1]) for line in base.open()]
    assert len(normalizers) == 352
    with out.open("w") as dest:
        for record in raw.open():
            r, f, k, *v = map(int, record.split())
            n = normalizers[k]
            assert n or not any(v)
            print(r, f, k, *[(-(-x // n) if n else 0) for x in v], file=dest)


def intersect(base, raw, out):
    raw_size = 0
    moved = 0
    with gzip.open(base, "rb") as previous, raw.open("rb") as new, gzip.GzipFile(
        filename=str(out), mode="wb", mtime=0
    ) as dest:
        while a := previous.read(440 * 100):
            b = new.read(len(a))
            assert len(a) == len(b)
            A = array.array("I", a)
            B = array.array("I", b)
            if sys.byteorder != "little":
                A.byteswap()
                B.byteswap()
            for i, v in enumerate(B):
                if v < A[i]:
                    A[i] = v
                    moved += 1
            if sys.byteorder != "little":
                A.byteswap()
            dest.write(A.tobytes())
            raw_size += len(a)
        assert not new.read(1) and raw_size == 45359 * 440
    print("improved entries", moved, flush=True)


if __name__ == "__main__":
    {"normalize": normalize, "intersect": intersect}[sys.argv[1]](
        *map(Path, sys.argv[2:])
    )
