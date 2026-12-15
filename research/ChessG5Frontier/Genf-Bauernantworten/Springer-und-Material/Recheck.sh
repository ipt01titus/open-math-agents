#!/bin/sh
# Usage: sh Recheck.sh "$BELEGE" [--engines "$BELEGE/bin" --jobs 4]
set -eu
belege=$(cd "$1" && pwd)
shift
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cd "$out"
"${CXX:-c++}" -std=c++17 -O3 -I"$belege/vendor/disservin" "$here/Seven.cpp" -o Seven
for cap in e8e7 f8e7 g8e7; do
  ./Seven "$cap" > "$cap.txt"
done
cp "$here/AuditSeven.cpp" "$here/BuildAudit.sh" .
sh BuildAudit.sh "$belege/vendor/stockfish/src"
./AuditSeven . > observed.txt
diff -u "$here/AuditSeven.txt" observed.txt
tail -n 1 observed.txt
python3 "$here/Examples.py" > examples.txt
diff -u "$here/Examples.txt" examples.txt
python3 "$here/Check.py" . "$@"
