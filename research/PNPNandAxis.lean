import PNPNandSynthesis

/-!
# An online obstruction to small lists of reset programs

Research with @ipt01titus. A deterministic state map can isolate every grouped
table by remembering only axis values and a validity bit. Each input bit is
read once, in increasing order of its address. The map is outside the small
list model even though it does not solve the full NAND recognition problem.
-/

namespace ResetScan.Axis

section Online
variable {I J : Type} {M : ℕ} [DecidableEq I]

abbrev Memory (J : Type) := (J → Bool) × Bool

/-- Only anchors at or before the current address may affect a prediction. -/
def Causal (order : I ≃ Fin M) (anchor : J → I) (test : I → (J → Bool) → Bool) : Prop :=
  ∀ i v w, (∀ j, order (anchor j) ≤ order i → v j = w j) → test i v = test i w

def write (anchor : J → I) (v : J → Bool) (i : I) (b : Bool) : J → Bool :=
  fun j => if anchor j = i then b else v j

def update (anchor : J → I) (test : I → (J → Bool) → Bool)
    (m : Memory J) (i : I) (b : Bool) : Memory J :=
  let v := write anchor m.1 i b
  (v, m.2 && (test i v == b))

/-- The recurrence passes only the current address, its bit and the old state
to update. The clock is the number of bits already processed. -/
def scan (order : I ≃ Fin M) (anchor : J → I) (test : I → (J → Bool) → Bool)
    (x : I → Bool) : ℕ → Memory J
  | 0 => (fun _ => false, true)
  | k+1 =>
    let m := scan order anchor test x k
    if h : k < M then
      let i := order.symm ⟨k,h⟩
      update anchor test m i (x i)
    else m

variable {order : I ≃ Fin M} {anchor : J → I} {test : I → (J → Bool) → Bool}

theorem invariant (causal : Causal order anchor test) (x : I → Bool) (k : ℕ) (hk : k ≤ M) :
    (∀ j, (order (anchor j)).val < k → (scan order anchor test x k).1 j = x (anchor j)) ∧
    ((scan order anchor test x k).2 = true ↔
      ∀ i, (order i).val < k → test i (x ∘ anchor) = x i) := by
  induction k with
  | zero => simp [scan]
  | succ k ih =>
    have lt : k < M := hk
    let i := order.symm ⟨k,lt⟩
    have oi : (order i).val = k := by simp [i]
    let m := scan order anchor test x k
    obtain ⟨old,good⟩ := ih (by omega)
    let v := write anchor m.1 i (x i)
    have saved (j) (hj : (order (anchor j)).val < k+1) : v j = x (anchor j) := by
      by_cases e : anchor j = i
      · simp [v,write,e]
      have ne : (order (anchor j)).val ≠ k :=
        fun eq => e (order.injective (Fin.ext (eq.trans oi.symm)))
      simp only [v,write,if_neg e]
      exact old j (by omega)
    have check : test i v = test i (x ∘ anchor) := by
      apply causal
      intro j hj
      exact saved j (Nat.lt_succ_of_le ((Fin.le_def.mp hj).trans (le_of_eq oi)))
    rw [scan, dif_pos lt]
    refine ⟨saved, ?_⟩
    change (m.2 && (test i v == x i)) = true ↔ _
    rw [Bool.and_eq_true, beq_iff_eq, check]
    change m.2 = true ↔ _ at good
    rw [good]
    constructor
    · rintro ⟨prev,now⟩ p hp
      by_cases e : (order p).val = k
      · have ep : p = i := order.injective (Fin.ext (e.trans oi.symm))
        exact ep.symm ▸ now
      exact prev p (by omega)
    · intro h
      exact ⟨fun p hp => h p (by omega),h i (by omega)⟩

theorem isolate (causal : Causal order anchor test) (x : I → Bool)
    (valid : ∀ i, test i (x ∘ anchor) = x i) (y : I → Bool)
    (same : scan order anchor test y M = scan order anchor test x M) : y = x := by
  obtain ⟨sx,vx⟩ := invariant causal x M le_rfl
  obtain ⟨sy,vy⟩ := invariant causal y M le_rfl
  rw [same] at sy vy
  have eq : y ∘ anchor = x ∘ anchor := by
    funext j
    exact (sy j (order _).isLt).symm.trans (sx j (order _).isLt)
  have vy' := vy.mp (vx.mpr fun i _ => valid i)
  rw [eq] at vy'
  funext i
  exact (vy' i (order i).isLt).symm.trans (valid i)

end Online

open Synthesis NandCube

section Algebra
variable {A : Type} {g : ℕ}

private lemma head (u : Fin (g+1) → A → Bool) (v : Fin (g+1) → A) :
    lookupXor u v =
      (u 0 (v 0) ^^ lookupXor (fun j : Fin g => u j.succ) (fun j => v j.succ)) := by
  simp [lookupXor,List.ofFn_succ]

/-- The difference between an axis value and the origin is one summand's
difference. This identity needs no parity assumption on the group count. -/
lemma axisDiff (u : Fin g → A → Bool) (o v : A) (j : Fin g) :
    (lookupXor u (fun i => if i = j then v else o) ^^ lookupXor u (fun _ => o)) =
      (u j v ^^ u j o) := by
  induction g with
  | zero => exact Fin.elim0 j
  | succ g ih =>
    rw [head,head u (fun _ => o)]
    cases j using Fin.cases with
    | zero =>
      simp only [if_true, Fin.succ_ne_zero, if_false]
      generalize lookupXor _ _ = t
      cases u 0 v <;> cases u 0 o <;> cases t <;> rfl
    | succ j =>
      simp only [if_neg (Ne.symm (Fin.succ_ne_zero j)), Fin.succ_inj]
      rw [← ih (fun j => u j.succ) j]
      exact (show ∀ a b c : Bool, ((a ^^ b) ^^ (a ^^ c)) = (b ^^ c) by
        decide) _ _ _

lemma reconstruct (u : Fin g → A → Bool) (o : A) (v : Fin g → A) :
    (lookupXor u (fun _ => o) ^^ lookupXor (fun j y => u j y ^^ u j o) v) = lookupXor u v := by
  induction g with
  | zero => simp [lookupXor]
  | succ g ih =>
    rw [head, head (fun j y => u j y ^^ u j o), head u v]
    have e := ih (fun j => u j.succ) (fun j => v j.succ)
    rw [← e]
    generalize lookupXor (fun j : Fin g => u j.succ) (fun _ => o) = p
    generalize lookupXor (fun j : Fin g => fun y => u j.succ y ^^ u j.succ o)
      (fun j => v j.succ) = q
    cases u 0 o <;> cases u 0 (v 0) <;> cases p <;> cases q <;> rfl

end Algebra


section Order
variable {r a b g z : ℕ}

noncomputable def number (r : ℕ) : Bits r ≃ Fin (2^r) :=
  Equiv.ofBijective _ (addrBij r)

lemma number_mono {x y : Bits r} (h : ∀ i, x i = true → y i = true) :
    number r x ≤ number r y := by
  change num (List.ofFn x) ≤ num (List.ofFn y)
  induction r with
  | zero => simp
  | succ r ih =>
    rw [addrHead, addrHead y]
    apply Nat.add_le_add _ (ih (x := fun i => x i.succ) (y := fun i => y i.succ)
      (fun i => h i.succ))
    apply Nat.mul_le_mul_right
    cases e : x 0
    · exact Nat.zero_le _
    · rw [h 0 e]

abbrev Point (a b : ℕ) := Bits a × Bits b
abbrev Slot (g a b : ℕ) := Option (Fin g × Point a b)
def zero (a b : ℕ) : Point a b := (fun _ => false, fun _ => false)
variable (e : Layout r g a b z)

/-- One slot for the origin and one per axis entry. Some slots coincide. -/
def anchor : Slot g a b → Bits r
  | none => fun _ => false
  | some (j,v) => (splitBits e).symm ((fun k => if k = j then v else zero a b), fun _ => false)

def predict (i : Bits r) (v : Slot g a b → Bool) : Bool :=
  v none ^^ lookupXor (fun j y => v (some (j,y)) ^^ v none) ((splitBits e) i).1

lemma earlier (i : Bits r) (j : Fin g) :
    number r (anchor e (some (j,(splitBits e i).1 j))) ≤ number r i := by
  apply number_mono
  intro l
  have h := (splitBits e).apply_symm_apply
    ((fun k => if k = j then (splitBits e i).1 j else zero a b), fun _ => false)
  obtain ⟨(⟨k,t|t⟩|d), rfl⟩ := e.surjective l
  · have bit := congrArg (fun v => (v.1 k).1 t) h
    change ((splitBits e (anchor e (some (j,(splitBits e i).1 j)))).1 k).1 t = true →
      ((splitBits e i).1 k).1 t = true
    rw [show ((splitBits e (anchor e (some (j,(splitBits e i).1 j)))).1 k).1 t =
      (if k = j then (splitBits e i).1 j else zero a b).1 t from bit]
    by_cases hk : k = j <;> simp [hk, zero]
  · have bit := congrArg (fun v => (v.1 k).2 t) h
    change ((splitBits e (anchor e (some (j,(splitBits e i).1 j)))).1 k).2 t = true →
      ((splitBits e i).1 k).2 t = true
    rw [show ((splitBits e (anchor e (some (j,(splitBits e i).1 j)))).1 k).2 t =
      (if k = j then (splitBits e i).1 j else zero a b).2 t from bit]
    by_cases hk : k = j <;> simp [hk, zero]
  · have bit := congrArg (fun v => v.2 d) h
    intro ht
    exact absurd (bit.symm.trans ht) (by decide : false ≠ true)

lemma predict_causal : Causal (number r) (anchor e) (predict e) := by
  intro i v w eq
  have origin : v none = w none := eq none (number_mono (fun _ h => by cases h))
  have axis (j : Fin g) : v (some (j,(splitBits e i).1 j)) = w (some (j,(splitBits e i).1 j)) :=
    eq _ (earlier e i j)
  simp only [predict, lookupXor, axis, origin]

lemma predict_grouped (u : Fin g → Point a b → Bool) (i : Bits r) :
    predict e i (grouped (splitBits e) u ∘ anchor e) = grouped (splitBits e) u i := by
  have origin : (splitBits e (anchor e none)).1 = fun _ => zero a b := rfl
  have eq : (fun j y => grouped (splitBits e) u (anchor e (some (j,y))) ^^
      grouped (splitBits e) u (anchor e none)) = (fun j y => u j y ^^ u j (zero a b)) := by
    funext j y
    simp only [grouped, anchor, Equiv.apply_symm_apply]
    exact axisDiff u (zero a b) y j
  unfold predict
  simp only [Function.comp_apply, eq]
  unfold grouped
  rw [origin]
  exact reconstruct _ _ _

noncomputable def finalState (x : Block r) : Memory (Slot g a b) :=
  scan (number r) (anchor e) (predict e) x (2^r)

theorem axisIsolation (u : Fin g → Point a b → Bool) (y : Block r)
    (same : finalState e y = finalState e (grouped (splitBits e) u)) :
    y = grouped (splitBits e) u :=
  isolate (predict_causal e) _ (predict_grouped e u) y same

theorem memorySize : Fintype.card (Memory (Slot g a b)) = 2^(g*(2^a*2^b) + 2) := by
  simp [Memory, Slot, Point, Bits, pow_succ]

open FreeScan

/-- Separating a concrete small-memory scan from all the indicated protocols
does not require any circuit-size or encoding premise. -/
theorem outside {m p L d t h w K : ℕ}
    (menu : Fin m → Tape (Fin r → Bool))
    (hg : 0 < g) (density : 2^r ≤ 2^w * h)
    (rate : K + (2^a*2^b)*w ≤ 1 + g*(2^a*2^b - 1))
    (few : m < 2^K) (cheap : 2 ^ (p*(h+1)) * (charge L ^ d * 2 ^ t) < 2 ^ (2 ^ r)) :
    ¬ Interleaved menu p L d t (finalState e) := by
  intro proto
  obtain ⟨u,low⟩ := rarePath (grouped (splitBits e)) menu p h (2^K)
    (groupedRarity (splitBits e) hg density (by simpa [Bits] using rate)) few
  obtain ⟨y,ne,same⟩ := proto.controlled.partner _ low
    (by simpa [Bits] using cheap)
  exact ne (axisIsolation e u y same)

end Order
end ResetScan.Axis

