import FiniteCertificates

/-! Untrusted compact certificate decoding. Soundness does not depend
on the producer's encoding: the independent root is compared exactly,
and every subsequent edge is rechecked by FiniteCertificates. -/
namespace ChessStaticThreshold
open ChessB7Rules ChessB7Decisions
def wireKinds : Array Kind := #[.pawn,.knight,.bishop,.rook,.queen,.king]
def flipRank (i : Nat) : Nat := (7-(i/8)%8)*8+i%8
def wireMove (a b k : Nat) : Move :=
  moveN (flipRank a) (flipRank b) (if k = 0 then none else wireKinds[k-1]?)
def packedPos (v : Array Nat) : Position := Id.run do
  let mut board := #[]
  for j in [0:64] do
    let i := flipRank j
    let c := if v[3]!.testBit i then some Color.black else
       if v[4]!.testBit i then some Color.white else none
    let mut pc : Option Piece := none
    if let some co := c then
      for k in [0:6] do
        if v[5+k]!.testBit i then pc := some ⟨co,(wireKinds[k]?.getD .pawn)⟩
    board := board.push pc
  let r := v[12]!
  let ep := v[11]!
  return positionN board .white (r.testBit 3) (r.testBit 2)
    (r.testBit 1) (r.testBit 0) (if ep = 0 then none else some (squareN (flipRank (ep-1))))

def numRow (s : String) : Option (List Nat) := (s.splitOn " ").mapM String.toNat?
def parseEdge (s : String) : Option ReplyEdge := do
  let v ← numRow s
  match v with
  | [a,b,k,c,d,l,i] => some ⟨wireMove a b k,wireMove c d l,i⟩
  | _ => none

def parseRows : Nat → List String → Option (List FinRow × List String)
  | 0, ls => some ([],ls)
  | n+1, line::ls => do
    let v ← numRow line
    let a := v.toArray
    if a.size ≠ 14 then none else
    let c := a[13]!
    if c > ls.length then none else
    let es ← (ls.take c).mapM parseEdge
    let (tail,rest) ← parseRows n (ls.drop c)
    some (⟨packedPos a,a[0]!,a[1]!,a[2]!,es⟩ :: tail,rest)
  | _+1, [] => none

def parseCertificate (s : String) : Option (Nat × Array FinRow × Nat × Nat × Nat) := do
  match (s.splitOn "\n").filter (!·.isEmpty) with
  | line::ls =>
    let rec ← numRow line
    match rec with
    | [id,n,d,q,w] =>
      let (rs,tail) ← parseRows n ls
      if tail.isEmpty then some (id,rs.toArray,d,q,w) else none
    | _ => none
  | _ => none
end ChessStaticThreshold
