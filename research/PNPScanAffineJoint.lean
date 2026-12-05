import PNPScanAffine
import PNPScanSpan

/-! Composition of the affine expansion and the span test for an arbitrary
second scanner whose coordinate order is any permutation of the whole domain. -/
namespace ScanAffineJoint
open ScanAffine
variable {V Q : Type*} [DecidableEq V]

def coeff (fs : List (Factor V)) (i : V) (b : Bool) : K :=
  (fs.map (fun p => if p.1=i then p.2 b else 1)).prod

theorem regroup [Fintype V] (fs : List (Factor V)) (x : V → Bool) :
    (∏ i : V, coeff fs i (x i)) = (fs.map (fun p => p.2 (x p.1))).prod := by
  induction fs with
  | nil => simp [coeff]
  | cons p fs ih =>
    simp only [coeff, List.map_cons, List.prod_cons] at ih ⊢
    rw [Finset.prod_mul_distrib, ih, Fintype.prod_ite_eq]

abbrev Vec (ts : Expansion V) := Fin ts.length → K
def diag (ts : Expansion V) (i : V) (b : Bool) : Vec ts →ₗ[K] Vec ts where
  toFun v j := v j * coeff ts[j].2 i b
  map_add' u v := by ext j; simp [add_mul]
  map_smul' c v := by ext j; simp [mul_assoc]

def layer (ts : Expansion V) (step : V → Q → Bool → Q) (i : V) : ScanSpan.Layer K (Vec ts) Q :=
  ⟨step i, diag ts i⟩

def exec (ts : Expansion V) (step : V → Q → Bool → Q) (x : V → Bool) :
    List V → Q → Vec ts → Q × Vec ts
  | [], q, v => (q,v)
  | i::ls, q, v => exec ts step x ls (step i q (x i)) (diag ts i (x i) v)

theorem agree (ts : Expansion V) (step : V → Q → Bool → Q) (ls : List V) (x y : V → Bool)
    (h : ∀ i ∈ ls, x i = y i) (q : Q) (v : Vec ts) :
    exec ts step x ls q v = exec ts step y ls q v := by
  induction ls generalizing q v with
  | nil => rfl
  | cons i ls ih =>
    simp only [exec, h i (by simp)]
    exact ih (fun j hj => h j (by simp [hj])) _ _

theorem path_word (ts : Expansion V) (step : V → Q → Bool → Q) (ls : List V) (nd : ls.Nodup)
    (s q : Q) (v w : Vec ts) :
    ScanSpan.paths (ls.map (layer ts step)) s v q w ↔ ∃ x, exec ts step x ls s v = (q,w) := by
  induction ls generalizing s v with
  | nil => simp [ScanSpan.paths,exec]
  | cons i ls ih =>
    obtain ⟨fresh,tailnd⟩ := List.nodup_cons.mp nd
    change (∃ b, ScanSpan.paths (ls.map (layer ts step)) (step i s b) (diag ts i b v) q w) ↔ _
    constructor
    · rintro ⟨b,hb⟩
      obtain ⟨x,hx⟩ := (ih tailnd _ _).mp hb
      refine ⟨Function.update x i b, ?_⟩
      simp only [exec,Function.update_self]
      rw [← hx]
      apply agree
      intro j hj
      apply Function.update_of_ne
      exact fun he => fresh (he ▸ hj)
    · rintro ⟨x,hx⟩
      exact ⟨x i, (ih tailnd _ _).mpr ⟨x,hx⟩⟩

def startVec (ts : Expansion V) : Vec ts := fun j => ts[j].1

def sumVec (ts : Expansion V) : Vec ts →ₗ[K] K where
  toFun v := ∑ j, v j
  map_add' u v := by simp [Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.mul_sum]

def readState (step : V → Q → Bool → Q) (x : V → Bool) (ls : List V) (s : Q) :=
  ls.foldl (fun q i => step i q (x i)) s

theorem exec_state (ts : Expansion V) (step : V → Q → Bool → Q) (x : V → Bool)
    (ls : List V) (s : Q) (v : Vec ts) : (exec ts step x ls s v).1 = readState step x ls s := by
  induction ls generalizing s v with
  | nil => rfl
  | cons i ls ih => exact ih _ _

theorem exec_weight (ts : Expansion V) (step : V → Q → Bool → Q) (x : V → Bool)
    (ls : List V) (s : Q) (v : Vec ts) (j : Fin ts.length) :
    (exec ts step x ls s v).2 j = v j * (ls.map (fun i => coeff ts[j].2 i (x i))).prod := by
  induction ls generalizing s v with
  | nil => simp [exec]
  | cons i ls ih =>
    rw [exec, ih]
    simp [diag, mul_assoc]

theorem exec_value [Fintype V] (ts : Expansion V) (step : V → Q → Bool → Q) (x : V → Bool)
    (ls : List V) (nd : ls.Nodup) (all : ls.toFinset = Finset.univ) (s : Q) :
    sumVec ts (exec ts step x ls s (startVec ts)).2 = value x ts := by
  change (∑ j : Fin ts.length, (exec ts step x ls s (startVec ts)).2 j) = value x ts
  calc
    _ = ∑ j : Fin ts.length, weight x ts[j] := by
      apply Finset.sum_congr rfl
      intro j _
      rw [exec_weight, ← List.prod_toFinset _ nd, all, regroup]
      rfl
    _ = value x ts := by
      rw [← Fin.sum_ofFn]
      simp [value, -List.map_ofFn]

def initial (ts : Expansion V) (s : Q) (q : Q) : Set (Vec ts) :=
  {v | q = s ∧ v = startVec ts}

theorem joint [Fintype V] (start : K) (first : List (Layer V)) (accept : K → K)
    (step : V → Q → Bool → Q) (order : List V) (nd : order.Nodup)
    (all : order.toFinset = Finset.univ) (s q : Q) :
    let ts := detect accept (compile start first)
    (∃ w ∈ ScanSpan.spaces (order.map (layer ts step)) (fun r => Submodule.span K (initial ts s r)) q,
      sumVec ts w ≠ 0) ↔ ∃ x, readState step x order s = q ∧ accept (run x start first) ≠ 0 := by
  dsimp only
  let ts := detect accept (compile start first)
  have he (x : V → Bool) : sumVec ts (exec ts step x order s (startVec ts)).2 =
      accept (run x start first) := by
    rw [exec_value ts step x order nd all s, detect_correct, compile_correct]
  rw [ScanSpan.decide_nonzero]
  constructor
  · rintro ⟨r,v,w,⟨rfl,rfl⟩,hp,hw⟩
    obtain ⟨x,hx⟩ := (path_word ts step order nd r q _ w).mp hp
    refine ⟨x, ?_, ?_⟩
    · rw [← exec_state ts step x order r (startVec ts), hx]
    · rw [← he x]
      rw [hx]
      exact hw
  · rintro ⟨x,hq,hv⟩
    let out := exec ts step x order s (startVec ts)
    have h : out.1 = q := (exec_state ts step x order s _).trans hq
    refine ⟨s,startVec ts,out.2,⟨rfl,rfl⟩,(path_word ts step order nd s q _ _).mpr ?_,?_⟩
    · exact ⟨x, Prod.ext h rfl⟩
    · change sumVec ts (exec ts step x order s (startVec ts)).2 ≠ 0
      rw [he x]
      exact hv

#print axioms joint
end ScanAffineJoint
