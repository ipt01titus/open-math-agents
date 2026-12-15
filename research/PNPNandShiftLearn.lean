import PNPNandShift

/-!
# Learning the marker with hidden ports from a single ordered scan

Research with @ipt01titus. Positive addresses on the switch side are
characterized by their small positive subsets. No matching, group law or
layout is an input to the learner. All possible switch positions can be
tracked simultaneously. The statements are finite, not TM2 time claims.
-/

namespace ResetScan.Shift.Learn
open Finset Synthesis Erasure

variable {R r : ℕ}

abbrev Addr (R : ℕ) := Finset (Fin R)
def bits (S : Addr R) : Bits R := fun i => decide (i ∈ S)
def atSet (X : Block R) (S : Addr R) := X (bits S)

/-- Every pair in S is covered by a positive subset of size at most four.
Repetitions are permitted. -/
def Cover (w : Fin R) (D : Addr R → Bool) (S : Addr R) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∃ d ∈ S, D {w,a,b,d} = true

section Characterization

variable {I : Type} [Fintype I] [AddCommGroup I] (e : Ports I R r)

def Closed (T : Addr R) : Prop :=
  ∀ s i, flag e s ∈ T → (left e i ∈ T ↔ right e (i+s) ∈ T)

lemma onSwitch (z : Block r) (S : Addr R) (hw : sw e ∈ S) :
    atSet ((liftTable e).fill z) S = true ↔ Closed e S := by
  simp only [atSet, Sub.fill, liftTable, show bits S (sw e) = true by simp [bits,hw],
    cond_true, mark, List.all_eq_true, mem_toList, mem_univ, forall_const, Prod.forall]
  unfold Closed
  apply forall_congr'
  intro s
  apply forall_congr'
  intro i
  by_cases a : flag e s ∈ S <;> by_cases b : left e i ∈ S <;>
    by_cases c : right e (i+s) ∈ S <;> simp [ok,bits,a,b,c]

omit [Fintype I] in
lemma triple (s i : I) : Closed e {sw e, flag e s, left e i, right e (i+s)} := by
  intro t j ht
  have ts : t = s := by simpa [flag, sw, left, right] using ht
  subst t
  simp [flag, sw, left, right]

lemma pair {w a b f i : Fin R} (fw : f ≠ w) (iw : i ≠ w) (fi : f ≠ i)
    (hf : f ∈ ({w,a,b} : Addr R)) (hi : i ∈ ({w,a,b} : Addr R)) :
    ({w,a,b} : Addr R) = {w,f,i} := by
  simp only [mem_insert, mem_singleton] at hf hi
  ext j
  simp only [mem_insert, mem_singleton]
  grind

omit [Fintype I] in
lemma coverClosed (S : Addr R) (hw : sw e ∈ S) (cl : Closed e S)
    (a b : Fin R) (ha : a ∈ S) (hb : b ∈ S) :
    ∃ d ∈ S, Closed e {sw e,a,b,d} := by
  by_cases good : Closed e {sw e,a,b}
  · refine ⟨b,hb,?_⟩
    simpa using good
  unfold Closed at good
  push Not at good
  obtain ⟨s,i,hs,bad⟩ := good
  have sub : ({sw e,a,b} : Addr R) ⊆ S := by simp [insert_subset_iff, singleton_subset_iff, hw,ha,hb]
  have ok := cl s i (sub hs)
  have fw : flag e s ≠ sw e := by simp [flag,sw]
  by_cases hi : left e i ∈ ({sw e,a,b} : Addr R)
  · have eq := pair fw (by simp [left,sw] : left e i ≠ sw e)
      (by simp [flag,left]) hs hi
    refine ⟨right e (i+s), ok.mp (sub hi), ?_⟩
    have eq' : ({sw e,a,b,right e (i+s)} : Addr R) =
        {sw e,flag e s,left e i,right e (i+s)} := by
      have aux := congrArg (insert (right e (i+s))) eq
      rw [insert_comm _ (sw e), insert_comm _ a, pair_comm _ b, insert_comm (right e (i+s)) (sw e),
        insert_comm (right e (i+s)) (flag e s), pair_comm _ (left e i)] at aux
      exact aux
    rw [eq']
    exact triple e s i
  · have hj : right e (i+s) ∈ ({sw e,a,b} : Addr R) := by tauto
    have eq := pair fw (by simp [right,sw] : right e (i+s) ≠ sw e)
      (by simp [flag,right]) hs hj
    refine ⟨left e i, ok.mpr (sub hj), ?_⟩
    have eq' : ({sw e,a,b,left e i} : Addr R) =
        {sw e,flag e s,left e i,right e (i+s)} := by
      have aux := congrArg (insert (left e i)) eq
      simp only [insert_comm (left e i) (sw e), insert_comm (left e i) a,
        insert_comm (left e i) (flag e s), pair_comm (left e i) b] at aux
      exact aux
    rw [eq']
    exact triple e s i

theorem cover_iff (z : Block r) (S : Addr R) (hw : sw e ∈ S) :
    Cover (sw e) (atSet ((liftTable e).fill z)) S ↔
      atSet ((liftTable e).fill z) S = true := by
  rw [onSwitch e z S hw]
  constructor
  · intro h s i hs
    have close (k : Fin R) (hk : k ∈ S) :
        ∃ T : Addr R, T ⊆ S ∧ flag e s ∈ T ∧ k ∈ T ∧ Closed e T := by
      obtain ⟨d,hd,hT⟩ := h _ hs _ hk
      exact ⟨{sw e,flag e s,k,d}, by simp [insert_subset_iff, singleton_subset_iff, hw,hs,hk,hd], by simp, by simp,
        (onSwitch e z _ (by simp)).mp hT⟩
    constructor
    · intro hi
      obtain ⟨T,sub,ht,hl,cl⟩ := close _ hi
      exact sub ((cl s i ht).mp hl)
    · intro hi
      obtain ⟨T,sub,ht,hr,cl⟩ := close _ hi
      exact sub ((cl s i ht).mpr hr)
  · intro cl a ha b hb
    obtain ⟨d,hd,good⟩ := coverClosed e S hw cl a b ha hb
    exact ⟨d,hd,(onSwitch e z _ (by simp)).mpr good⟩

end Characterization

open SparseMask
variable {N : ℕ} (o : SparseMask.Order (Fin R) N) (w : Fin R)

abbrev Cache (R : ℕ) := Fin R → Fin R → Fin R → Bool

def cache (X : Block R) (k : ℕ) : Cache R := fun a b d =>
  let T := ({w,a,b,d} : Addr R)
  if rank o T < k then atSet X T else false

def update (S : Addr R) (bit : Bool) (C : Cache R) : Cache R := fun a b d =>
  if ({w,a,b,d} : Addr R) = S then bit else C a b d

lemma online (X : Block R) (S : Addr R) :
    cache o w X (rank o S + 1) = update w S (atSet X S) (cache o w X (rank o S)) := by
  funext a b d
  let T := ({w,a,b,d} : Addr R)
  by_cases eq : T = S
  · simp [cache,update,← eq,T]
  · have ne : rank o T ≠ rank o S := fun h => eq (o.injective (Fin.ext h))
    have same : rank o T < rank o S + 1 ↔ rank o T < rank o S := by omega
    change (if rank o T < rank o S + 1 then atSet X T else false) =
      if T = S then atSet X S else if rank o T < rank o S then atSet X T else false
    rw [if_neg eq]
    exact if_congr same rfl rfl

def test (C : Cache R) (S : Addr R) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∃ d ∈ S, C a b d = true

lemma exactTest (ord : Ordered (rank o)) (X : Block R) (S : Addr R) (hw : w ∈ S) :
    test (cache o w X (rank o S + 1)) S ↔ Cover w (atSet X) S := by
  have known (a b d : Fin R) (ha : a ∈ S) (hb : b ∈ S) (hd : d ∈ S) :
      cache o w X (rank o S + 1) a b d = atSet X {w,a,b,d} := by
    have le : ({w,a,b,d} : Addr R) ⊆ S := by
      simp [insert_subset_iff, singleton_subset_iff, hw,ha,hb,hd]
    exact if_pos (Nat.lt_succ_of_le (ord.weak le))
  constructor
  · intro h a ha b hb
    obtain ⟨d,hd,pos⟩ := h a ha b hb
    exact ⟨d,hd,(known _ _ _ ha hb hd).symm.trans pos⟩
  · intro h a ha b hb
    obtain ⟨d,hd,pos⟩ := h a ha b hb
    exact ⟨d,hd,(known _ _ _ ha hb hd).trans pos⟩

/-- All tests are made just after updating the cache with the current bit. -/
def Pass (X : Block R) : Prop :=
  ∀ S, w ∈ S → (test (cache o w X (rank o S + 1)) S ↔ atSet X S = true)

def off (X : Block R) : SparseMask.Table (Fin R) :=
  fun S => if w ∈ S then 0 else bitF (atSet X S)

noncomputable def summary (budget : ℕ) (X : Block R) :=
  (cache o w X N, Pass o w X, capped o budget (off w X))

theorem recoverOne (ord : Ordered (rank o)) (budget : ℕ) {X Y : Block R}
    (pass : Pass o w X) {U : Addr R} {Q : Terms (Fin R)}
    (model : Masked (off w X) U Q) (short : Q.card ≤ budget)
    (same : summary o w budget Y = summary o w budget X) : Y = X := by
  have equal := congrArg Prod.fst same
  have samePass : Pass o w Y = Pass o w X := congrArg (fun t => t.2.1) same
  have sameCap := congrArg (fun t => t.2.2) same
  have outside := isolate o ord model short (off w Y) sameCap
  have good : Pass o w Y := samePass.symm ▸ pass
  have bySet (S : Addr R) : atSet Y S = atSet X S := by
    by_cases hw : w ∈ S
    · have done (W : Block R) : test (cache o w W N) S ↔ Cover w (atSet W) S := by
        have small (T : Addr R) : rank o T < N := (o T).isLt
        simp [test,cache,Cover,small]
      have result (W : Block R) (h : Pass o w W) :
          test (cache o w W N) S ↔ atSet W S = true :=
        (done W).trans ((exactTest o w ord W S hw).symm.trans (h S hw))
      change cache o w Y N = cache o w X N at equal
      apply Bool.eq_iff_iff.mpr
      rw [← result Y good, ← result X pass, equal]
    · have eq := congrFun outside S
      simp only [off, if_neg hw] at eq
      revert eq
      cases atSet Y S <;> cases atSet X S <;> decide
  funext x
  have rep : bits (univ.filter (fun i => x i = true)) = x := by
    funext i
    simp [bits]
  simpa only [atSet,rep] using bySet (univ.filter (fun i => x i = true))

/-- No switch position, layout or group operation is an input to this summary. -/
noncomputable def allSwitches (budget : ℕ) (X : Block R) :=
  fun v : Fin R => summary o v budget X

variable {I : Type} [Fintype I] [AddCommGroup I] (e : Ports I R r)

theorem hidden (ord : Ordered (rank o)) (z : Block r)
    {U : Addr R} {Q : Terms (Fin R)} {budget : ℕ}
    (model : Masked (off (sw e) ((liftTable e).fill z)) U Q) (short : Q.card ≤ budget)
    (Y : Block R)
    (same : allSwitches o budget Y = allSwitches o budget ((liftTable e).fill z)) :
    Y = (liftTable e).fill z := by
  apply recoverOne o (sw e) ord budget _ model short (congrFun same (sw e))
  intro S hw
  exact (exactTest o _ ord _ _ hw).trans (cover_iff e z S hw)

end ResetScan.Shift.Learn

