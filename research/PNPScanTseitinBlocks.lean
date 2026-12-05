import PNPScanResolutionMap

/-! All one-hot and transition clauses on vertices and edge-copy blocks of the
unchanged three-state trace encoding, after signed projection. -/
namespace ScanTseitinBlocks
open ScanResolutionMap
open Atom
abbrev Bit := Atom (Fin 3)
abbrev Row := List Bit

def bools := [false,true]
def states : List (Fin 3) := [0,1,2]

def forbidden (x y z : Bool) : Row := [lit 0 (!x),lit 1 (!y),lit 2 (!z)]
def parityCNF (c : Bool) : List Row := do
  let x ← bools
  let y ← bools
  let z ← bools
  guard (xor (xor x y) z != c)
  pure (forbidden x y z)

def boundary (s : Fin 3) : Bit := fixed (decide (s=0))
def flags (v : Fin 3) (whenOdd : Bool) (s : Fin 3) : Bit :=
  if s=2 then fixed false else lit v (if s=1 then whenOdd else !whenOdd)
def onehot (f : Fin 3 → Bit) : List Row :=
  [[f 0,f 1,f 2],[opp (f 0),opp (f 1)],[opp (f 0),opp (f 2)],[opp (f 1),opp (f 2)]]

def next (last charge : Bool) (q : Fin 3) (bit : Bool) : Fin 3 :=
  if q=2 then 2 else
  let odd := xor (decide (q=1)) bit
  if last then (if odd=charge then 0 else 2) else (if odd then 1 else 0)

def transitions (v : Fin 3) (f g : Fin 3 → Bit) (last c : Bool) : List Row := do
  let q ← states
  let b ← bools
  pure [opp (f q),lit v (!b),g (next last c q b)]

def vertexRows (c : Bool) :=
  let f := flags 0 true
  let g := flags 2 (!c)
  onehot boundary ++ onehot f ++ onehot g ++
  transitions 0 boundary f false c ++ transitions 1 f g false c ++ transitions 2 g boundary true c

def edgeRows :=
  let f := flags 0 true
  onehot boundary ++ onehot f ++ transitions 0 boundary f false false ++ transitions 0 f boundary true false

def endRows : List Row := [[boundary 0],[opp (boundary 1)],[opp (boundary 2)],
  [boundary 0,opp (boundary 0)]]

def taut (c : Row) := c.contains (fixed true) || c.any (fun a => isLit a && c.contains (opp a))
def fits (F : List Row) (c : Row) := taut c || F.any (fun d => d.all (fun a => isLit a && c.contains a))

theorem vertex_check : ∀ c : Bool, (vertexRows c).all (fits (parityCNF c)) = true := by decide
theorem all_base_clauses : ∀ c : Bool, (parityCNF c).all (fun d =>
    (vertexRows c).any (fun r => d.all (fun a => r.contains a) &&
      r.all (fun a => a == fixed false || d.contains a))) = true := by decide
theorem edge_check : edgeRows.all taut = true := by decide
theorem ends_check : endRows.all taut = true := by decide

def rename {V} (g : Fin 3 → V) : Bit → Atom V
  | fixed b => fixed b
  | lit i b => lit (g i) b

theorem fits_cover {V} [DecidableEq V] (g : Fin 3 → V) (F : List Row) (c : Row) (ok : fits F c = true) :
    Cover ((F.map (fun d => (d.map (rename g)).toFinset)).toFinset) (c.map (rename g)).toFinset := by
  intro clean
  obtain ⟨s,hs⟩ := clean
  have quiet (a : Bit) (h : a ∈ c) : eval s (rename g a) = false :=
    hs _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,h,rfl⟩))
  simp only [fits,Bool.or_eq_true] at ok
  rcases ok with t|h
  · simp only [taut,Bool.or_eq_true,List.contains_iff_mem,List.any_eq_true,
      Bool.and_eq_true] at t
    rcases t with ht|⟨a,ha,live,neg⟩
    · have h := quiet _ ht; simp [rename,eval] at h
    · have a1 := quiet _ ha
      have a2 := quiet _ neg
      cases a with
      | fixed b => simp [isLit] at live
      | lit i b => cases b <;> simp [eval,rename,opp] at a1 a2 <;> simp_all
  · obtain ⟨d,hd,sub⟩ := List.any_eq_true.mp h
    refine ⟨(d.map (rename g)).toFinset,List.mem_toFinset.mpr (List.mem_map.mpr ⟨d,hd,rfl⟩),?_⟩
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp sub a ha)
    apply Finset.mem_filter.mpr
    refine ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,List.contains_iff_mem.mp h.2,rfl⟩),?_⟩
    cases a with
    | fixed b => exact h.1
    | lit i b => rfl

theorem row_invariant (last c b : Bool) (q : Fin 3) (hq : q ≠ 2) (hn : next last c q b ≠ 2) :
    xor (xor (decide (q=1)) b) (decide (next last c q b = 1)) = (last && c) := by
  revert last c b q; decide

#print axioms vertex_check
#print axioms all_base_clauses
#print axioms edge_check
#print axioms fits_cover
#print axioms row_invariant
end ScanTseitinBlocks
