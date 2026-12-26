import CertificateIO
open ChessB7Rules ChessStaticThreshold
set_option maxHeartbeats 0
set_option maxRecDepth 100000

-- Independent root obtained from the archived legal history, not the
-- certificate producer. Row indices are not proof assumptions.
def expectedRoot : Position :=
  positionN #[
  none, none, none, none, none, none, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .knight⟩, none, some ⟨.white, .pawn⟩, none, none,
  none, some ⟨.white, .rook⟩, some ⟨.white, .knight⟩, none, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .king⟩,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .bishop⟩, some ⟨.white, .queen⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, some ⟨.black, .knight⟩, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.white, .rook⟩, none, some ⟨.black, .queen⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
def main (args : List String) : IO UInt32 := do
  let path := args.headD "logs/PositiveCertificate.txt"
  let s ← IO.FS.readFile path
  match parseCertificate s with
  | none => IO.println "parse failed"; return 1
  | some (id,rows,d,q,w) =>
    if id ≠ 375 || d ≠ 4 || q ≠ 2 || w ≠ 0 then
      IO.println "wrong root or budgets"; return 1
    let root := finCoverAtB rows 0 expectedRoot 4 2 0
    IO.println s!"root={root} rows={rows.size}"
    if !root then return 1
    for i in [0:rows.size] do
      if !finRowB rows (rows[i]?.getD ⟨expectedRoot,0,0,0,[]⟩) then
        IO.println s!"FAILED row {i}"; return 2
      if (i+1)%50 = 0 then IO.println s!"checked {i+1} rows"
    IO.println s!"ALL {rows.size} ROWS VERIFIED"
    return 0
