import PNPScanTseitinBlocks
/-! Global resolution transfer for a graph presented by its three incidence
ports at each vertex. The raw block schema includes endpoint clauses at every
block, hence also covers a trace with endpoint tests only at the two ends. -/
namespace ScanTseitinGraph
open ScanResolutionMap ScanTseitinBlocks Atom
inductive Slot where
 | word (j : Fin 3)
 | flag (phase : Fin 4) (q : Fin 3)
deriving DecidableEq
inductive Kind where | vertex (charge : Bool) | edge
deriving DecidableEq, Fintype
abbrev Local := Atom Slot
abbrev LRow := List Local

def arity : Kind → Nat | .vertex _ => 3 | .edge => 2
def charge : Kind → Bool | .vertex c => c | .edge => false
def word (j : Fin 3) (b : Bool) : Local := lit (.word j) b
def flag (i : Fin 4) (q : Fin 3) (b : Bool := true) : Local := lit (.flag i q) b

def raw (k : Kind) : List LRow := Id.run do
  let mut out : List LRow := []
  for i in List.range (arity k+1) do
    let j : Fin 4 := Fin.ofNat 4 i
    out := out ++ [[flag j 0,flag j 1,flag j 2],[flag j 0 false,flag j 1 false],
      [flag j 0 false,flag j 2 false],[flag j 1 false,flag j 2 false]]
    if i < arity k then
      for q in states do
        for b in bools do
          out := out ++ [[flag j q false,word (Fin.ofNat 3 i) (!b),
            flag (Fin.ofNat 4 (i+1)) (next (i+1==arity k) (charge k) q b)]]
  let endPhase : Fin 4 := Fin.ofNat 4 (arity k)
  return out ++ [[flag 0 0],[flag endPhase 1 false],[flag endPhase 2 false],
                     [flag endPhase 0,flag endPhase 0 false]]

def signed {V} (a : Atom V) (b : Bool) := if b then a else opp a

def localImage (k : Kind) : Local → Bit
  | fixed b => fixed b
  | lit (.word j) b => lit (match k with | .vertex _ => j | .edge => 0) b
  | lit (.flag i q) b =>
    signed (if i=1 then flags 0 true q else
      match k with
      | .vertex c => if i=2 then flags 2 (!c) q else boundary q
      | .edge => boundary q) b

def target : Kind → List Row | .vertex c => parityCNF c | .edge => []
theorem raw_check : ∀ k : Kind, (raw k).all (fun r => fits (target k) (r.map (localImage k))) = true := by
  intro k; cases k with
  | vertex c => cases c <;> decide
  | edge => decide

inductive Name (n e : Nat) where
  | incidence (e : Fin e) (side : Bool)
  | boundary (right : Bool) (slot : Nat) (q : Fin 3)
  | vertexFlag (v : Fin n) (second : Bool) (q : Fin 3)
  | edgeFlag (e : Fin e) (q : Fin 3)
deriving DecidableEq

variable {n e : Nat}
abbrev Block (n e : Nat) := Sum (Fin n) (Fin e)
variable (ports : Fin n → Fin 3 → Fin e × Bool) (chg : Fin n → Bool)

def kind (b : Block n e) : Kind := b.elim (fun v => .vertex (chg v)) (fun _ => .edge)
def edgeAt (b : Block n e) (j : Fin 3) : Fin e := b.elim (fun v => (ports v j).1) id

def slotName (b : Block n e) : Slot → Name n e
  | .word j => b.elim (fun v => .incidence (ports v j).1 (ports v j).2) (fun u => .incidence u (decide (j≠0)))
  | .flag i q =>
    b.elim (fun v => if i=1 then .vertexFlag v false q else if i=2 then .vertexFlag v true q else
                     .boundary false (v.val+(if i=0 then 0 else 1)) q)
           (fun u => if i=1 then .edgeFlag u q else .boundary true (u.val+(if i=0 then 0 else 1)) q)

def liftAtom {A B} (f : A → B) : Atom A → Atom B
  | fixed b => fixed b
  | lit v b => lit (f v) b

def sigma : Atom (Name n e) → Atom (Fin e)
  | fixed b => fixed b
  | lit (.incidence u _) b => lit u b
  | lit (.boundary _ _ q) b => signed (fixed (decide (q=0))) b
  | lit (.edgeFlag u q) b => signed (rename (fun _ => u) (flags 0 true q)) b
  | lit (.vertexFlag v second q) b =>
    signed (rename (fun j => (ports v j).1) (if second then flags 2 (!(chg v)) q else flags 0 true q)) b

theorem signed_neg {A} (a : Atom A) (b : Bool) : signed a (!b) = opp (signed a b) := by
  cases a <;> cases b <;> simp [signed,opp]

theorem sigma_neg (v : Name n e) (b : Bool) :
    sigma ports chg (lit v (!b)) = opp (sigma ports chg (lit v b)) := by
  cases v <;> simp [sigma,signed_neg,opp]

theorem rename_signed {A} (f : Fin 3 → A) (a : Bit) (b : Bool) :
    rename f (signed a b) = signed (rename f a) b := by
  cases a <;> cases b <;> rfl

theorem agree (blk : Block n e) (a : Local) :
    sigma ports chg (liftAtom (slotName ports blk) a) = rename (edgeAt ports blk) (localImage (kind chg blk) a) := by
  cases a with
  | fixed b => rfl
  | lit s b =>
    cases s with
    | word j => cases blk <;> rfl
    | flag i q =>
      cases blk <;> fin_cases i <;> fin_cases q <;> cases b <;> rfl


def blockSet {A B} [DecidableEq B] (f : A → B) (rs : List (List A)) : Finset (Finset B) :=
  (rs.map (fun r => (r.map f).toFinset)).toFinset

def source : Supply (Name n e) := Finset.univ.biUnion (fun b : Block n e =>
  blockSet (liftAtom (slotName ports b)) (raw (kind chg b)))

def tseitin : Supply (Fin e) := Finset.univ.biUnion (fun b : Block n e =>
  blockSet (rename (edgeAt ports b)) (target (kind chg b)))

theorem global_inputs (c) (hc : c ∈ source ports chg) :
    Cover (tseitin ports chg) (c.image (sigma ports chg)) := by
  obtain ⟨blk,_,hm⟩ := Finset.mem_biUnion.mp hc
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  have hc := List.all_eq_true.mp (raw_check (kind chg blk)) r hr
  have cov := fits_cover (edgeAt ports blk) _ _ hc
  have eqn : ((r.map (liftAtom (slotName ports blk))).toFinset.image (sigma ports chg)) =
      ((r.map (localImage (kind chg blk))).map (rename (edgeAt ports blk))).toFinset := by
    ext x; simp [List.mem_toFinset,List.mem_map,Finset.mem_image,agree,Function.comp_def]
  rw [eqn]
  intro clean
  obtain ⟨d,hd,hs⟩ := cov clean
  exact ⟨d,Finset.mem_biUnion.mpr ⟨blk,Finset.mem_univ _,hd⟩,hs⟩

theorem canonical_refutation {F : Supply (Name n e)} (subset : F ⊆ source ports chg)
    {size S} (D : Deriv F size S) (done : ∅ ∈ S) :
    ∃ k T, k ≤ size ∧ Deriv (tseitin ports chg) k T ∧ ∅ ∈ T :=
  refutation (sigma ports chg) (sigma_neg ports chg) F (tseitin ports chg)
    (fun c h => global_inputs ports chg c (subset h)) D done

#print axioms raw_check
#print axioms canonical_refutation
end ScanTseitinGraph
