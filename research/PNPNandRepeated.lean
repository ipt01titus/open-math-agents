import PNPNandMemory

/-!
Finite part of the one-hot repeated-probe argument.
A transcript fixes the states between blocks. Each block checks a local
predicate. No determinism or uniqueness of the transcript is assumed.
-/
namespace NandRepeated
open Finset

/-- All output planes use the same row and low index. Each plane
selects a word in the same bank. -/
def planes {J : Type*} (payload : J → ℕ → ℕ → Bool) (row low K : ℕ) (j : J) : Bool :=
  NandMemory.lookupChain (fun i => NandMemory.toggle (K - 1 - i)
    (payload j i low)) row K

theorem planes_eq {J : Type*} (payload : J → ℕ → ℕ → Bool) (row low K : ℕ)
    (hr : row < K) : planes payload row low K = fun j => payload j row low := by
  funext j
  exact NandMemory.recoverBit (fun i => payload j i low) row K hr

/-- A common prefix and two individually chosen suffixes. The address
comparison selects a single position on each side for this label. -/
theorem hit_iff {A D : Type*}
    (payload : (A ⊕ (Bool × D)) → ℕ → ℕ → Bool)
    (row low K : ℕ) (hr : row < K) (side : Bool) (u : A → Bool) (v : D → Bool) :
    ((∀ j, planes payload row low K (.inl j) = u j) ∧
     (∀ j, planes payload row low K (.inr (side, j)) = v j)) ↔
    ((fun j => payload (.inl j) row low) = u ∧
     (fun j => payload (.inr (side, j)) row low) = v) := by
  rw [planes_eq payload row low K hr]
  exact and_congr funext_iff.symm funext_iff.symm

/-- When averaging over leaf colors, obtain one coloring with BOTH
sides large. Here a,b are weighted side sizes bounded by true sizes. -/
theorem balanced {Ω : Type*} [Fintype Ω] (a b : Ω → ℝ)
    (ha : ∀ w, 0 ≤ a w) (hb : ∀ w, 0 ≤ b w) (d : ℝ)
    (large : d * (∑ w, (a w + b w)) < ∑ w, a w * b w) :
    ∃ w, d ≤ a w ∧ d ≤ b w := by
  by_contra! h
  apply not_le.mpr large
  rw [mul_sum]
  apply sum_le_sum
  intro w _
  by_cases hw : d ≤ a w
  · have hb' := h w hw
    nlinarith [mul_le_mul_of_nonneg_left hb'.le (ha w), hb w]
  · have ha' := lt_of_not_ge hw
    nlinarith [mul_le_mul_of_nonneg_right ha'.le (hb w), ha w]


/-- The selected first-coordinate indicator is already ANDed with
the row mask. Two NANDs per row, then one shared correction. -/
def chain (p z : ℕ → ℕ) (u v row : ℕ) : ℕ → Bool
  | 0 => NandMemory.toggle row true
  | j + 1 => !(chain p z u v row j &&
      !((decide (row = j) && decide (u = p j)) && decide (v = z j)))

lemma chain_eq (p z : ℕ → ℕ) (u v row K : ℕ) :
    chain p z u v row K =
      NandMemory.lookupChain (fun i => decide (u = p i) && decide (v = z i)) row K := by
  induction K with
  | zero => rfl
  | succ j ih => simp only [chain, NandMemory.lookupChain, ih, Bool.and_assoc]

theorem oneHot (p z : ℕ → ℕ) (u v row K : ℕ) (hr : row < K) :
    NandMemory.toggle (K - 1 - row) (chain p z u v row K) =
      (decide (u = p row) && decide (v = z row)) := by
  rw [chain_eq, NandMemory.afterRow _ _ _ hr, NandMemory.toggle_cancel]

/-- From the first two factorial moments, bound rows with fewer than half
their mean number of usable symbols. No independence of rows is required. -/
theorem badFraction {Ω : Type*} [Fintype Ω] (g : Ω → ℝ) (μ : ℝ) (pos : 0 < μ)
    (first : ∑ w, g w = Fintype.card Ω * μ)
    (second : ∑ w, g w * (g w - 1) ≤ Fintype.card Ω * μ^2) :
    ((univ.filter (fun w => 2 * g w < μ)).card : ℝ) * μ ≤ 4 * Fintype.card Ω := by
  let bad := univ.filter (fun w => 2 * g w < μ)
  have var : ∑ w, (g w - μ)^2 ≤ Fintype.card Ω * μ := by
    calc
      _ = ∑ w, (g w * (g w - 1) + g w * (1 - 2*μ) + μ^2) := by
        apply sum_congr rfl
        intro w _
        ring
      _ ≤ _ := by
        rw [sum_add_distrib, sum_add_distrib, ← sum_mul, first, sum_const,
          card_univ, nsmul_eq_mul]
        linarith
  have h : (bad.card : ℝ) * μ^2 ≤ 4 * (Fintype.card Ω * μ) := by
    calc
      _ = ∑ _w ∈ bad, μ^2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ bad, 4 * (g w - μ)^2 := by
        apply sum_le_sum
        intro w hw
        have hlt : 2 * g w < μ := (mem_filter.mp hw).2
        nlinarith [mul_nonneg (sub_nonneg.mpr hlt.le)
          (show 0 ≤ 3 * μ - 2 * g w by linarith)]
      _ ≤ ∑ w, 4 * (g w - μ)^2 := sum_le_univ_sum_of_nonneg fun _ => by positivity
      _ ≤ _ := by rw [← mul_sum]; linarith
  apply le_of_mul_le_mul_right _ pos
  change (bad.card : ℝ) * μ * μ ≤ _
  linarith

variable {X I B T : Type*}

def join (P : Set I) [DecidablePred (· ∈ P)] (f g : I → Bool) : I → Bool :=
  fun i => if i ∈ P then f i else g i

/-- A red block cannot see the varying part of the blue input and
conversely. All blocks must use the same transcript. -/
theorem splice (P Q : Set I) [DecidablePred (· ∈ P)]
    (red : B → Prop) (probes : B → Set I)
    (left : ∀ b, red b → Disjoint (probes b) Q)
    (right : ∀ b, ¬ red b → Disjoint (probes b) P)
    (ok : T → B → (I → Bool) → Prop)
    (loc : ∀ t b f g, (∀ i ∈ probes b, f i = g i) → ok t b f → ok t b g)
    (t : T) (f g : I → Bool)
    (fixed : ∀ i, i ∉ P → i ∉ Q → f i = g i)
    (hf : ∀ b, ok t b f) (hg : ∀ b, ok t b g) : ∀ b, ok t b (join P f g) := by
  intro b
  by_cases hb : red b
  · refine loc t b f _ ?_ (hf b)
    intro i hi
    have hq := Set.disjoint_left.mp (left b hb) hi
    by_cases h : i ∈ P
    · simp [join, h]
    · simp [join, h, fixed i h hq]
  · refine loc t b g _ ?_ (hg b)
    intro i hi
    have hp := Set.disjoint_left.mp (right b hb) hi
    simp [join, hp]

/-- Word vectors are distinguishable on either copy. No assumptions about
how the family is represented outside the distinguished slots. -/
theorem distinguish {J A : Type*} (P : Set I) (tab : (J → A) → I → Bool)
    (slot : J → A → I) (inside : ∀ j a, slot j a ∈ P)
    (hot : ∀ x j a, tab x (slot j a) = true ↔ x j = a)
    (x y : J → A) (agree : ∀ i ∈ P, tab x i = tab y i) : x = y := by
  funext j
  apply (hot x j (y j)).mp
  rw [agree _ (inside _ _)]
  exact (hot y j (y j)).mpr rfl

/-- The two sources of an accepted splice are recoverable from that table
alone, even if the accepting paths were highly ambiguous. -/
theorem count [Fintype X] [Fintype T] [DecidableEq (I → Bool)]
    (P Q : Set I) [DecidablePred (· ∈ P)] (dis : Disjoint P Q)
    (red : B → Prop) (probes : B → Set I)
    (left : ∀ b, red b → Disjoint (probes b) Q)
    (right : ∀ b, ¬ red b → Disjoint (probes b) P)
    (ok : T → B → (I → Bool) → Prop)
    (loc : ∀ t b f g, (∀ i ∈ probes b, f i = g i) → ok t b f → ok t b g)
    (valid : Finset (I → Bool))
    (sound : ∀ t f, (∀ b, ok t b f) → f ∈ valid)
    (tab : X → I → Bool) (accept : ∀ x, ∃ t, ∀ b, ok t b (tab x))
    (fixed : ∀ x y i, i ∉ P → i ∉ Q → tab x i = tab y i)
    (onP : ∀ x y, (∀ i ∈ P, tab x i = tab y i) → x = y)
    (onQ : ∀ x y, (∀ i ∈ Q, tab x i = tab y i) → x = y) :
    Fintype.card X ^ 2 ≤ Fintype.card T * valid.card := by
  classical
  choose state witness using accept
  let mix := fun z : X × X => join P (tab z.1) (tab z.2)
  have inj : Function.Injective mix := by
    rintro ⟨x,y⟩ ⟨u,v⟩ h
    apply Prod.ext
    · apply onP
      intro i hi
      simpa [mix, join, hi] using congrFun h i
    · apply onQ
      intro i hi
      have hp : i ∉ P := Set.disjoint_right.mp dis hi
      simpa [mix, join, hp] using congrFun h i
  have good (x y : X) (h : state x = state y) : mix (x,y) ∈ valid := by
    apply sound (state x)
    exact splice P Q red probes left right ok loc (state x) _ _ (fixed x y)
      (witness x) (h.symm ▸ witness y)
  have small (w : I → Bool) (_ : w ∈ valid) :
      ∃ U : Finset (X × X), U.card ≤ 1 ∧
        ∀ x y, state x = state y → mix (x,y) = w → (x,y) ∈ U := by
    refine ⟨univ.filter (fun z => mix z = w), ?_, fun x y _ he => by simp [he]⟩
    apply card_le_one.mpr
    intro a ha b hb
    exact inj ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  simpa using NandMemory.boundedMix state univ valid mix 1 good small

/-- Binary exponent form, allowing unequal numbers of available states
at different boundaries through an upper bound on transcript count. -/
theorem exponent {m t c h v d : ℕ} (size : 2^h ≤ m)
    (states : t ≤ 2^d) (language : c ≤ 2^v) (ineq : m^2 ≤ t*c) :
    2*h ≤ d+v := by
  have hle : 2^(2*h) ≤ (2:ℕ)^(d+v) := by
    rw [Nat.mul_comm 2 h, pow_mul, pow_add]
    exact (Nat.pow_le_pow_left size 2).trans (ineq.trans (Nat.mul_le_mul states language))
  exact (Nat.pow_le_pow_iff_right (by decide : (1:ℕ) < 2)).mp hle

end NandRepeated
