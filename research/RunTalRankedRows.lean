import ChessRankedTactics
import ChessDefenseAdvance

open OMA.S_wp_first_move_advantage_in_chess ChessRankedTactics
private def squareFromIndex (n : Nat) : Square := (Fin.ofNat 8 (n%8),Fin.ofNat 8 (n/8))
private def edges : List Nat → Except String (List Edge)
  | [] => .ok []
  | a::b::prom::t::xs => do
    if a ≥ 64 || b ≥ 64 then throw "square out of range"
    let tail ← edges xs
    let promotion : Option Kind ← match prom with
      | 0 => pure none | 2 => pure (some .knight) | 3 => pure (some .bishop)
      | 4 => pure (some .rook) | 5 => pure (some .queen) | _ => throw "invalid promotion"
    pure ((⟨squareFromIndex a,squareFromIndex b,promotion⟩,t)::tail)
  | _ => .error "edge missing a field"
private def readRow (s : String) : Except String Row := do
  let ns ← (s.splitOn " ").mapM fun token => match token.toNat? with | some n => .ok n | none => .error "invalid natural"
  match ns with
  | word::turn::ep::depth::k::a::xs =>
    if turn ≥ 2 || ep > 64 || k ≥ 64 || a ≥ 64 then throw "invalid row header"
    let es ← edges xs
    return ⟨ChessDefenseAdvance.packed word (if turn = 1 then .white else .black) false false false false
      (if ep = 0 then none else some (squareFromIndex (ep-1))),depth,squareFromIndex k,squareFromIndex a,es⟩
  | _ => throw "short row"

def main (args : List String) : IO Unit := do
  let [file,start,stop] := args | throw (IO.userError "expected row-file, start, stop")
  let txt ← IO.FS.readFile file
  let lines := (txt.splitOn "\n").filter (· != "")
  let arr ← match lines.mapM readRow with
    | .error msg => throw (IO.userError msg)
    | .ok xs => pure xs.toArray
  let some root := arr[0]? | throw (IO.userError "empty table")
  let get := fun (i : Nat) => arr[i]?.getD root
  let some s := start.toNat? | throw (IO.userError "invalid start")
  let some t := stop.toNat? | throw (IO.userError "invalid stop")
  if s > t || t > arr.size then throw (IO.userError "bad interval")
  let mut edges := 0
  for i in [s:t] do
    let r := get i
    if !rowOK get arr.size r then throw (IO.userError s!"row {i} failed")
    edges := edges+r.edges.length
  IO.println s!"valid [{s},{t}) / {arr.size} rows, {edges} edges"
