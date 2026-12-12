import Mathlib

/-!
Semantic and counting lemmas for the packed NAND lookup and adaptive
read-once lower bound in PNPNandMemory.md.
-/
namespace NandMemory

open Finset

/-- Each row owns an arbitrary Boolean pattern on the column wires.
For the selected row the accumulator starts true at its active gate. -/
def toggle : ℕ → Bool → Bool
  | 0, b => b
  | j + 1, b => !toggle j b

theorem toggle_cancel (n : ℕ) (b : Bool) : toggle n (toggle n b) = b := by
  have commute (i : ℕ) (a : Bool) : toggle i (!a) = !toggle i a := by
    induction i with
    | zero => rfl
    | succ i ih => simp only [toggle, ih]
  induction n with
  | zero => rfl
  | succ n ih => simp [toggle, commute, ih]

/-- At step i the selected pattern bit p i is gated by the row indicator.
The outer negated conjunction is one new NAND gate per stored word. -/
def lookupChain (p : ℕ → Bool) (row : ℕ) : ℕ → Bool
  | 0 => toggle row true
  | i + 1 => !(lookupChain p row i && !(decide (row = i) && p i))

theorem beforeRow (p : ℕ → Bool) (row n : ℕ) (h : n ≤ row) :
    lookupChain p row n = toggle n (toggle row true) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [lookupChain, ih (by omega), show row ≠ n by omega, toggle]

theorem afterRow (p : ℕ → Bool) (row n : ℕ) (h : row < n) :
    lookupChain p row n = toggle (n - 1 - row) (p row) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : row = n
    · subst n
      simp [lookupChain, beforeRow p row row le_rfl, toggle_cancel, toggle]
    · have hlt : row < n := by omega
      rw [lookupChain, ih hlt, show n+1-1-row = n-1-row+1 by omega]
      simp [he, toggle]

theorem recoverBit (payload : ℕ → Bool) (row n : ℕ) (h : row < n) :
    lookupChain (fun i => toggle (n - 1 - i) (payload i)) row n = payload row := by
  rw [afterRow _ _ _ h, toggle_cancel]

/-- A common set of coordinates on which all sign vectors agree gives a lower
bound on the sum of their pairwise correlations, including the diagonal. -/
theorem projectionLower {X I : Type*} [Fintype X] [Fintype I] (v : X → I → ℤ)
    (J : Finset I) (signs : ∀ i ∈ J, (∀ x, v x i = 1) ∨ (∀ x, v x i = -1)) :
    (J.card : ℤ) * (Fintype.card X : ℤ) ^ 2 ≤ ∑ x, ∑ y, ∑ i, v x i * v y i := by
  classical
  calc
    _ = ∑ _i ∈ J, (Fintype.card X : ℤ)^2 := by simp
    _ = ∑ i ∈ J, (∑ x, v x i)^2 := by
      apply sum_congr rfl
      intro i hi
      rcases signs i hi with hp | hm
      · simp [hp]
      · simp [hm]
    _ ≤ ∑ i, (∑ x, v x i)^2 := sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
    _ = _ := by
      simp only [sq, sum_mul, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
      simp only [mul_comm]

/-- Common energy upper bound for the two list estimates. -/
theorem energyUpper {X I : Type*} [Fintype X] [Fintype I] (v : X → I → ℤ)
    (q : ℤ) (hN : 0 < (Fintype.card I : ℤ))
    (diag : ∀ x, (∑ i, v x i * v x i) = (Fintype.card I : ℤ))
    (corr : ∀ x y, x ≠ y → 4*q*(∑ i, v x i * v y i) ≤ (Fintype.card I : ℤ)) :
    4*q*(∑ x, ∑ y, ∑ i, v x i * v y i) ≤
      (Fintype.card X : ℤ)*(Fintype.card X * (Fintype.card I : ℤ) + 4*q*Fintype.card I) := by
  classical
  let N := (Fintype.card I : ℤ)
  let t := (Fintype.card X : ℤ)
  have upper : 4*q*(∑ x, ∑ y, ∑ i, v x i * v y i) ≤ t*(t*N + 4*q*N) := by
    calc
      _ = ∑ x, ∑ y, 4*q*(∑ i, v x i * v y i) := by simp only [mul_sum]
      _ ≤ ∑ x : X, ∑ y : X, (N + if x = y then 4*q*N else 0) := by
        apply sum_le_sum
        intro x _
        apply sum_le_sum
        intro y _
        by_cases he : x = y
        · subst y
          simp only [diag, if_true]
          unfold N
          omega
        · simpa [he, N] using corr x y he
      _ = _ := by simp [sum_add_distrib, t]
  exact upper

/-- Here v is normalized by multiplying every coordinate by the centre's sign.
Distance at most 3N/10 then gives signed sum at least 2N/5. -/
theorem nearList {X I : Type*} [Fintype X] [Fintype I] (v : X → I → ℤ)
    (hN : 0 < (Fintype.card I : ℤ))
    (diag : ∀ x, (∑ i, v x i * v x i) = (Fintype.card I : ℤ))
    (corr : ∀ x y, x ≠ y → 4*8*(∑ i, v x i * v y i) ≤ (Fintype.card I : ℤ))
    (near : ∀ x, 2*(Fintype.card I : ℤ) ≤ 5*∑ i, v x i) :
    (Fintype.card X : ℤ) ≤ 8 := by
  classical
  let N := (Fintype.card I : ℤ)
  let t := (Fintype.card X : ℤ)
  let a := fun i => ∑ x, v x i
  have large : 2*t*N ≤ 5*∑ i, a i := by
    have hh := sum_le_sum (s := (univ : Finset X)) (fun x _ => near x)
    rw [← mul_sum, ← mul_sum, sum_comm] at hh
    simp only [sum_const, card_univ, nsmul_eq_mul] at hh
    unfold a N t
    linarith
  have total : (∑ i, (a i)^2) = ∑ x, ∑ y, ∑ i, v x i * v y i := by
    simp only [a, sq, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
    simp only [mul_comm]
  have upper := energyUpper v 8 hN diag corr
  rw [← total] at upper
  change 4*8*(∑ i, (a i)^2) ≤ t*(t*N + 4*8*N) at upper
  have low : 4*t^2*N ≤ 25*∑ i, (a i)^2 := by
    have hh : 0 ≤ ∑ i, (5*a i - 2*t)^2 := sum_nonneg (fun _ _ => sq_nonneg _)
    simp only [sub_sq, mul_pow, sum_add_distrib, sum_sub_distrib,
      ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at hh
    have hmul := mul_le_mul_of_nonneg_left large (show 0 ≤ t by unfold t; positivity)
    have ht : ∑ i, 2 * (5 * a i) * (2 * t) = 2 * (5 * ∑ i, a i) * (2*t) := by
      simp only [mul_sum, sum_mul]
    unfold N at *
    linarith
  change t ≤ 8
  by_contra! hbig
  have pos : 0 < (103*t-800)*t*N := by
    have hn : 0 < N := hN
    exact mul_pos (mul_pos (by omega) (by omega)) hn
  linarith

/-- A projection list bound in a scaled, integral form. -/
theorem plotkin {X I : Type*} [Fintype X] [Fintype I] (v : X → I → ℤ)
    (J : Finset I) (signs : ∀ i ∈ J, (∀ x, v x i = 1) ∨ (∀ x, v x i = -1))
    (q : ℤ) (hq : 0 < q) (hN : 0 < (Fintype.card I : ℤ))
    (size : (Fintype.card I : ℤ) ≤ 2*q*J.card)
    (diag : ∀ x, (∑ i, v x i * v x i) = (Fintype.card I : ℤ))
    (corr : ∀ x y, x ≠ y → 4*q*(∑ i, v x i * v y i) ≤ (Fintype.card I : ℤ)) :
    (Fintype.card X : ℤ) ≤ 4*q := by
  classical
  let N := (Fintype.card I : ℤ)
  let t := (Fintype.card X : ℤ)
  have lower := mul_le_mul_of_nonneg_left (projectionLower v J signs) (by positivity : 0 ≤ 4*q)
  have upper := energyUpper v q hN diag corr
  have h : 2*N*t^2 ≤ t*(t*N + 4*q*N) := by
    apply le_trans _ (lower.trans upper)
    have hh := mul_le_mul_of_nonneg_right size (sq_nonneg t)
    unfold N
    linarith
  change t ≤ 4*q
  by_contra! hbig
  have pos : 0 < (t-4*q)*t*N := by
    have hn : 0 < N := hN
    have ht : 0 < t := by omega
    exact mul_pos (mul_pos (by omega) ht) hn
  linarith

section Traces

variable {S I : Type*}

/-- A syntactic path records the queries made just before each answer.
The terminal state may be a checkpoint or a halt. -/
inductive Trace (ask : S → Option I) (step : S → Bool → S) :
    S → List (I × Bool) → S → Prop
  | nil (s : S) : Trace ask step s [] s
  | cons {s t : S} {i : I} {b : Bool} {w : List (I × Bool)} :
      ask s = some i → Trace ask step (step s b) w t → Trace ask step s ((i,b) :: w) t

variable {ask : S → Option I} {step : S → Bool → S}
variable {s t u : S} {a b : List (I × Bool)}

theorem Trace.append (ha : Trace ask step s a t) (hb : Trace ask step t b u) :
    Trace ask step s (a ++ b) u := by
  induction ha with
  | nil => exact hb
  | cons hi _ ih => exact .cons hi (ih hb)

/-- A list of probes can be supplied by an actual Boolean table. -/
def Supplies (f : I → Bool) (w : List (I × Bool)) : Prop :=
  ∀ p ∈ w, f p.1 = p.2

theorem Trace.replay (ha : Trace ask step s a t) (hb : Trace ask step s b u)
    (ht : ask t = none) (hu : ask u = none) (f : I → Bool)
    (fa : Supplies f a) (fb : Supplies f b) : a = b := by
  induction ha generalizing b with
  | nil =>
    cases hb with
    | nil => rfl
    | cons h _ => simp [ht] at h
  | @cons s t i c w hi _ ih =>
    cases hb with
    | nil => simp [hu] at hi
    | @cons _ _ j d v hj hv =>
      have he := Option.some.inj (hi.symm.trans hj)
      subst j
      have hc : f i = c := fa (i,c) (by simp)
      have hd : f i = d := fb (i,d) (by simp)
      have hcd := hc.symm.trans hd
      clear hd
      subst d
      have hw : Supplies f w := fun p hp => fa p (List.mem_cons_of_mem _ hp)
      have hv' : Supplies f v := fun p hp => fb p (List.mem_cons_of_mem _ hp)
      rw [ih hv ht hw hv']

theorem realize {w : List (I × Bool)} (hd : (w.map Prod.fst).Nodup) :
    ∃ f : I → Bool, Supplies f w := by
  classical
  induction w with
  | nil => exact ⟨fun _ => false, by simp [Supplies]⟩
  | cons z w ih =>
    rw [List.map_cons, List.nodup_cons] at hd
    obtain ⟨f, hf⟩ := ih hd.2
    refine ⟨Function.update f z.1 z.2, ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with he | hm
    · subst p
      simp
    · have hne : p.1 ≠ z.1 := fun e => hd.1 (List.mem_map.mpr ⟨p, hm, e⟩)
      simpa [Function.update_of_ne hne] using hf p hm

/-- Splicing at the same state yields a realizable path for a read-once program. -/
theorem splicePath (ha : Trace ask step s a t) (hb : Trace ask step t b u)
    (once : ∀ w v, Trace ask step s w v → (w.map Prod.fst).Nodup) :
    Trace ask step s (a ++ b) u ∧ ∃ f : I → Bool, Supplies f (a ++ b) :=
  ⟨ha.append hb, realize (once _ _ (ha.append hb))⟩

end Traces

section Counting
variable {X S : Type*} [Fintype X] [DecidableEq S]

/-- Count mixed accepting transcripts. The bound allows a bounded
number of source pairs per accepted object. -/
theorem boundedMix {W : Type*} [DecidableEq W] (state : X → S) (short : Finset S)
    (L : Finset W) (mix : X × X → W) (cap : ℕ)
    (splice : ∀ x y, state x = state y → mix (x,y) ∈ L)
    (few : ∀ w ∈ L, ∃ U : Finset (X × X), U.card ≤ cap ∧
      ∀ x y, state x = state y → mix (x,y) = w → (x,y) ∈ U) :
    (univ.filter (fun x => state x ∈ short)).card ^ 2 ≤ short.card * (cap * L.card) := by
  classical
  let fiber := fun s => univ.filter (fun x => state x = s)
  let pairs := fun s => fiber s ×ˢ fiber s
  have disjoint : (short : Set S).PairwiseDisjoint pairs := by
    intro s _ t _ hne
    apply Finset.disjoint_left.mpr
    intro z hs ht
    have hs' := (mem_filter.mp (mem_product.mp hs).1).2
    have ht' := (mem_filter.mp (mem_product.mp ht).1).2
    exact hne (hs'.symm.trans ht')
  let P := short.biUnion pairs
  have same (z : X × X) (hz : z ∈ P) : state z.1 = state z.2 := by
    obtain ⟨s, _, hs⟩ := mem_biUnion.mp hz
    have hxy := mem_product.mp hs
    exact (mem_filter.mp hxy.1).2.trans (mem_filter.mp hxy.2).2.symm
  have count : (short.biUnion pairs).card ≤ cap * L.card := by
    have hm : P.filter (fun z => mix z ∈ L) = P :=
      filter_true_of_mem (fun z hz => splice _ _ (same z hz))
    change P.card ≤ _
    calc
      _ = ∑ w ∈ L, (P.filter (fun z => mix z = w)).card := by
        rw [sum_card_fiberwise_eq_card_filter P L mix, hm]
      _ ≤ ∑ _w ∈ L, cap := by
        apply sum_le_sum
        intro w hw
        obtain ⟨U,hu,hfew⟩ := few w hw
        have sub : P.filter (fun z => mix z = w) ⊆ U := by
          intro z hz
          have hh := mem_filter.mp hz
          exact hfew z.1 z.2 (same z hh.1) hh.2
        apply le_trans (card_le_card sub)
        exact hu
      _ = _ := by simp [Nat.mul_comm]
  rw [card_biUnion disjoint] at count
  have bound : (∑ s ∈ short, (fiber s).card ^ 2) ≤ cap * L.card := by
    simpa only [pairs, card_product, sq] using count
  have cs := sum_mul_sq_le_sq_mul_sq short (fun _ => 1 : S → ℕ) (fun s => (fiber s).card)
  simp only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one] at cs
  rw [← sum_card_fiberwise_eq_card_filter univ short state]
  exact cs.trans (Nat.mul_le_mul_left _ bound)

/-- Apply the collision bound at any common query count. Probes include
their indices, so each fixed prefix or suffix directly specifies a projection. -/
theorem adaptiveCut {I : Type*} [DecidableEq I] (ask : S → Option I)
    (step : S → Bool → S) (start : S) (state stop : X → S)
    (left right : X → List (I × Bool)) (j : ℕ)
    (lengths : ∀ x, (left x).length = j)
    (first : ∀ x, Trace ask step start (left x) (state x))
    (last : ∀ x, Trace ask step (state x) (right x) (stop x))
    (L : Finset (List (I × Bool)))
    (legal : ∀ w y, Trace ask step start w (stop y) → w ∈ L)
    (short : Finset S) (R : ℕ)
    (lp : ∀ a, (univ.filter (fun x => left x = a)).card ≤ R)
    (rp : ∀ b, (univ.filter (fun y => right y = b)).card ≤ R) :
    (univ.filter (fun x => state x ∈ short)).card ^ 2 ≤ short.card * (R^2 * L.card) := by
  apply boundedMix state short L (fun z => left z.1 ++ right z.2) (R^2)
  · intro x y he
    apply legal _ y
    have h := first x
    rw [he] at h
    exact h.append (last y)
  · intro w _
    let A := univ.filter (fun x => left x = w.take j)
    let B := univ.filter (fun y => right y = w.drop j)
    refine ⟨A ×ˢ B, ?_, ?_⟩
    · rw [card_product, sq]
      exact Nat.mul_le_mul (lp _) (rp _)
    dsimp only [A, B]
    intro x y _ hw
    change left x ++ right y = w at hw
    subst w
    have hl := lengths x
    simp [← hl]

/-- A near endpoint determines its chosen cut node. The other endpoint
then belongs to one of the node's two projection lists. This bound counts
across all nodes even when accepting paths are ambiguous. -/
theorem ambiguousCut {W : Type*} [DecidableEq W] [DecidableEq X]
    (state : X → S) (short : Finset S) (L : Finset W) (mix : X × X → W)
    (near : W → Finset X) (left right : W → S → Finset X) (q : ℕ)
    (nr : ∀ w, (near w).card ≤ 8)
    (lp : ∀ w s, (left w s).card ≤ 4*q) (rp : ∀ w s, (right w s).card ≤ 4*q)
    (legal : ∀ x y, state x = state y → mix (x,y) ∈ L)
    (lists : ∀ x y, state x = state y → ∀ w, mix (x,y) = w →
      (x ∈ near w ∨ y ∈ near w) ∧ x ∈ left w (state x) ∧ y ∈ right w (state y)) :
    (univ.filter (fun x => state x ∈ short)).card ^ 2 ≤ short.card * (64*q * L.card) := by
  apply boundedMix state short L mix (64*q) legal
  intro w _
  let boxes := fun x => ({x} ×ˢ right w (state x)) ∪ (left w (state x) ×ˢ {x})
  refine ⟨(near w).biUnion boxes, ?_, ?_⟩
  · apply le_trans card_biUnion_le
    calc
      _ ≤ ∑ _x ∈ near w, 8*q := by
        apply sum_le_sum
        intro x _
        unfold boxes
        apply le_trans (card_union_le _ _)
        simp only [card_product, card_singleton, one_mul, mul_one]
        have := lp w (state x)
        have := rp w (state x)
        omega
      _ ≤ 64*q := by
        simp only [sum_const, smul_eq_mul]
        have hh := Nat.mul_le_mul_right (8*q) (nr w)
        linarith
  · intro x y he hw
    obtain ⟨hc, hx, hy⟩ := lists x y he w hw
    rcases hc with h | h
    · rw [← he] at hy
      exact mem_biUnion.mpr ⟨x, h, mem_union_left _ (mem_product.mpr (by simp [hy]))⟩
    · rw [he] at hx
      exact mem_biUnion.mpr ⟨y, h, mem_union_right _ (mem_product.mpr (by simp [hx]))⟩

omit [Fintype X] in
/-- Count the exceptional family members at all cuts simultaneously. -/
theorem allCuts {I : Type*} (cuts : Finset I) (bad : I → Finset X)
    [DecidableEq X] (W C : ℕ) (bounds : ∀ i ∈ cuts, (bad i).card ^ 2 ≤ W * C) :
    (cuts.biUnion bad).card ^ 2 ≤ cuts.card ^ 2 * (W * C) := by
  have cs := sum_mul_sq_le_sq_mul_sq cuts (fun _ => 1 : I → ℕ) (fun i => (bad i).card)
  simp only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one] at cs
  have hsum : (∑ i ∈ cuts, (bad i).card ^ 2) ≤ cuts.card * (W * C) := by
    simpa using sum_le_sum bounds
  exact (Nat.pow_le_pow_left card_biUnion_le 2).trans
    (cs.trans (by simpa only [sq, Nat.mul_assoc] using Nat.mul_le_mul_left cuts.card hsum))

end Counting
end NandMemory
