import PNPNandErasure
import PNPNandSparse

/-!
# Shifted equality inside a NAND truth table

Research with @ipt01titus. The shift argument is the classical communication
complexity argument for shifted equality (see the accompanying notes).
Here a bank of independent flags enables any subset of shifts. One switch
leaves room for an arbitrary table. The lower bound holds for every filling.
-/

namespace ResetScan.Shift
open Finset Synthesis NandCube Erasure

variable {I : Type} [Fintype I] [AddCommGroup I]

def mass (a : I → Bool) : ℕ := #{i | a i = true}

def cross (a b : I → Bool) (s : I) : Finset I := {i | a i ≠ b (i+s)}

lemma total (a b : I → Bool) :
    ∑ s, (cross a b s).card =
      mass a * (Fintype.card I - mass b) + (Fintype.card I - mass a) * mass b := by
  have neg (f : I → Bool) : #{i | ¬ f i = true} = Fintype.card I - mass f := by
    have aux := card_filter_add_card_filter_not (s := univ) (fun i => f i = true)
    rw [card_univ] at aux
    exact Nat.eq_sub_of_add_eq' aux
  have line (i : I) :
      ∑ s : I, (if a i ≠ b (i+s) then 1 else 0 : ℕ) =
        (if a i = true then Fintype.card I - mass b else 0) +
        (if ¬ a i = true then mass b else 0) := by
    rw [show (∑ s : I, (if a i ≠ b (i+s) then 1 else 0 : ℕ)) =
        ∑ j : I, (if a i ≠ b j then 1 else 0 : ℕ) from
          Equiv.sum_comp (Equiv.addLeft i) (fun j => if a i ≠ b j then 1 else 0)]
    cases a i
    · simp [mass, sum_boole]
    · simp only [if_true, not_true_eq_false, if_false, add_zero, ne_eq, eq_comm (a := true)]
      simpa only [sum_boole, Nat.cast_id] using neg b
  have expand (s : I) : (cross a b s).card =
      ∑ i, (if a i ≠ b (i+s) then 1 else 0 : ℕ) := by
    rw [sum_boole, Nat.cast_id]
    rfl
  simp_rw [expand]
  rw [sum_comm]
  simp_rw [line]
  rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const, neg]
  simp only [smul_eq_mul, mass]

theorem many (a b : I → Bool) (bal : mass a + mass b = Fintype.card I) :
    ∃ s, Fintype.card I ≤ 2 * (cross a b s).card := by
  by_contra! h
  have lt := sum_lt_sum_of_nonempty (univ_nonempty (α := I)) (fun s _ => h s)
  have ea : Fintype.card I - mass b = mass a := by omega
  have eb : Fintype.card I - mass a = mass b := by omega
  rw [← mul_sum, total, sum_const, card_univ, smul_eq_mul, ea, eb, ← bal] at lt
  rcases le_total (mass a) (mass b) with h' | h' <;>
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h' <;> rw [hd] at lt <;> nlinarith

noncomputable section

variable {R r : ℕ}

/-- Two data vectors, one flag vector and one switch, followed by payload bits. -/
abbrev Ports (I : Type) (R r : ℕ) := (I ⊕ I ⊕ I ⊕ Option (Fin r)) ≃ Fin R

variable (e : Ports I R r)

def left (i : I) := e (.inl i)
def right (i : I) := e (.inr (.inl i))
def flag (i : I) := e (.inr (.inr (.inl i)))
def sw := e (.inr (.inr (.inr none)))
def pin (i : Fin r) := e (.inr (.inr (.inr (some i))))

def ok (x : Bits R) (p : I × I) : Bool :=
  !(x (flag e p.1) && Bool.xor (x (left e p.2)) (x (right e (p.2+p.1))))

def mark (x : Bits R) := (univ : Finset (I × I)).toList.all (ok e x)

def liftTable : Sub (Bits R) (Bits r) where
  coord x := fun i => x (pin e i)
  value x b := cond (x (sw e)) (mark e x) b

theorem inject : Function.Injective (liftTable e).fill := by
  intro u v eq
  funext y
  let x : Bits R := fun k => Sum.elim (fun _ => false) (Sum.elim (fun _ => false)
    (Sum.elim (fun _ => false) (fun t => t.elim false y))) (e.symm k)
  simpa [Sub.fill, liftTable, x, sw, pin] using congrFun eq x

def balanced (c : Bits R) : Prop :=
  mass (c ∘ left e) + mass (c ∘ right e) = Fintype.card I

def mix (c x y : Bits R) : Bits R := fun i => cond (c i) (x i) (y i)

variable [DecidableEq I]

def point (s : I) (f : I → Bool) : Bits R := fun k =>
  Sum.elim f (Sum.elim (fun i => f (i-s))
    (Sum.elim (fun t => decide (t = s)) (fun _ => true))) (e.symm k)

lemma diagonal (z : Block r) (c : Bits R) (s : I) (f g : I → Bool) :
    (liftTable e).fill z (mix c (point e s f) (point e s g)) = true ↔
      ∀ i ∈ cross (c ∘ left e) (c ∘ right e) s, f i = g i := by
  let x := mix c (point e s f) (point e s g)
  have swOn : x (sw e) = true := by simp [x, mix, point, sw]
  have flags (t : I) : x (flag e t) = decide (t = s) := by
    simp [x, mix, point, flag]
  have test (i : I) : ok e x (s,i) = true ↔
      (c (left e i) ≠ c (right e (i+s)) → f i = g i) := by
    unfold ok
    simp only [flags, decide_true]
    simp only [x, mix, point, left, right, Equiv.symm_apply_apply, Sum.elim_inl,
      Sum.elim_inr, add_sub_cancel_right]
    generalize c (e (.inl i)) = a
    generalize c (e (.inr (.inl (i+s)))) = b
    cases a <;> cases b <;> cases f i <;> cases g i <;> decide
  change cond (x (sw e)) (mark e x) (z _) = true ↔ _
  rw [swOn, cond_true]
  simp only [mark, List.all_eq_true, mem_toList, mem_univ, forall_const]
  constructor
  · intro h i hi
    exact (test i).mp (h (s,i)) (mem_filter.mp hi).2
  · rintro h ⟨t,i⟩
    by_cases ht : t = s
    · subst t
      exact (test i).mpr (fun hn => h i (mem_filter.mpr ⟨mem_univ _,hn⟩))
    · simp [ok, flags, ht]

/-- Any balanced cut has a large identity submatrix. The same addresses
index rows and columns. This statement does not depend on a field. -/
theorem identitySlice (z : Block r) (c : Bits R) (bal : balanced e c) :
    ∃ (S : Finset I) (d : (S → Bool) → Bits R), Fintype.card I ≤ 2*S.card ∧
      ∀ u v, (liftTable e).fill z (mix c (d u) (d v)) = true ↔ u = v := by
  obtain ⟨s,hs⟩ := many _ _ bal
  let S := cross (c ∘ left e) (c ∘ right e) s
  let extend (u : S → Bool) (i : I) := if h : i ∈ S then u ⟨i,h⟩ else false
  refine ⟨S, fun u => point e s (extend u), hs, fun u v => ?_⟩
  rw [diagonal]
  constructor
  · intro h
    funext i
    simpa [extend, i.property] using h i i.property
  · rintro rfl i _
    rfl

variable {M : Type} [Fintype M]

/-- A sum of products across a single cut. Each side may use arbitrary
functions of its own variables, with no complexity bound. -/
def Factors (M : Type) [Fintype M] (c : Bits R) (X : Block R) : Prop :=
  ∃ A B : Bits R → M → ZMod 2, ∀ x y,
    bitF (X (mix c x y)) = ∑ j, A x j * B y j

def bound (I : Type) [Fintype I] : ℕ := 2 ^ ((Fintype.card I + 1) / 2)

theorem lower (z : Block r) {c : Bits R} (bal : balanced e c)
    (fact : Factors M c ((liftTable e).fill z)) : bound I ≤ Fintype.card M := by
  classical
  obtain ⟨S,d,hs,eq⟩ := identitySlice e z c bal
  obtain ⟨A,B,h⟩ := fact
  let P : Matrix (S → Bool) M (ZMod 2) := Matrix.of (fun u j => A (d u) j)
  let Q : Matrix M (S → Bool) (ZMod 2) := Matrix.of (fun j v => B (d v) j)
  have one : P * Q = 1 := by
    ext u v
    simp only [Matrix.mul_apply, P, Q, Matrix.of_apply, ← h, bitF, eq, Matrix.one_apply]
  have rank := (Matrix.rank_mul_le_left P Q).trans (Matrix.rank_le_card_width P)
  rw [one, Matrix.rank_one] at rank
  apply le_trans _ rank
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : (Fintype.card I + 1) / 2 ≤ S.card)

/-- A cut in a deterministic ordered computation must also have this many states. -/
theorem width (z : Block r) {c : Bits R} (bal : balanced e c)
    (state : Bits R → M) (finish : M → Bits R → Bool)
    (sim : ∀ x y, (liftTable e).fill z (mix c x y) = finish (state x) y) :
    bound I ≤ Fintype.card M := by
  obtain ⟨S,d,hs,eq⟩ := identitySlice e z c bal
  have inj : Function.Injective (state ∘ d) := by
    intro u v h
    change state (d u) = state (d v) at h
    apply (eq u v).mp
    rw [sim, h, ← sim]
    exact (eq v v).mpr rfl
  apply le_trans _ (Fintype.card_le_of_injective _ inj)
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : (Fintype.card I + 1) / 2 ≤ S.card)

/-- Each term has its own arbitrary allowed set for each bit. This includes
mixed polarity, repeated literals, contradictory terms and singleton errors. -/
def Cubes (M : Type) [Fintype M] (X : Block R) : Prop := by
  classical
  exact ∃ P : M → Fin R → Bool → Prop, ∀ x,
    bitF (X x) = ∑ j, if ∀ i, P j i (x i) then 1 else 0

lemma cubesFactor {X : Block R} (h : Cubes M X) (c : Bits R) : Factors M c X := by
  classical
  obtain ⟨P,hP⟩ := h
  let A (x : Bits R) (j : M) := ∀ i, c i = true → P j i (x i)
  let B (y : Bits R) (j : M) := ∀ i, c i = false → P j i (y i)
  refine ⟨fun x j => if A x j then 1 else 0, fun y j => if B y j then 1 else 0, ?_⟩
  intro x y
  rw [hP]
  refine sum_congr rfl fun j _ => ?_
  have split : (∀ i, P j i (mix c x y i)) ↔ A x j ∧ B y j := by
    constructor
    · exact fun g => ⟨fun i hi => by simpa [mix,hi] using g i,
        fun i hi => by simpa [mix,hi] using g i⟩
    · rintro ⟨a,b⟩ i
      cases hci : c i
      · simpa [mix,hci] using b i hci
      · simpa [mix,hci] using a i hci
  by_cases a : A x j <;> by_cases b : B y j <;> simp [split,a,b]

theorem cubesLower (z : Block r) (h : Cubes M ((liftTable e).fill z)) :
    bound I ≤ Fintype.card M := by
  let c : Bits R := fun k => Sum.elim (fun _ => true) (fun _ => false) (e.symm k)
  apply lower e z _ (cubesFactor h c)
  simp [balanced, mass, c, left, right]

open SparseMask

def asTable (X : Block R) : SparseMask.Table (Fin R) :=
  fun i => bitF (X (fun k => decide (k ∈ i)))

lemma maskedCubes {X : Block R} {U : Finset (Fin R)} {Q : Terms (Fin R)}
    (h : Masked (asTable X) U Q) : Cubes (↥Q) X := by
  classical
  refine ⟨fun t i b => (i ∈ t.val → b = true) ∧ (b = true → i ∈ U), fun x => ?_⟩
  let D : Finset (Fin R) := {i | x i = true}
  have tab : bitF (X x) = asTable X D := by
    simp [asTable, D]
  have atTerm (t : ↥Q) :
      (∀ i, (i ∈ t.val → x i = true) ∧ (x i = true → i ∈ U)) ↔ t.val ⊆ D ∧ D ⊆ U := by
    simp [D, Finset.subset_iff, forall_and]
  rw [tab, h D]
  unfold SparseMask.value
  rw [sum_filter, ← Finset.sum_attach]
  by_cases hd : D ⊆ U
  · rw [if_pos hd]
    apply sum_congr rfl
    intro t _
    simp [atTerm, hd]
  · simp [hd, atTerm]

theorem maskedLower (z : Block r) {U : Finset (Fin R)} {Q : Terms (Fin R)}
    (h : Masked (asTable ((liftTable e).fill z)) U Q) : bound I ≤ Q.card := by
  simpa using cubesLower e z (maskedCubes h)

/-- The old streaming algorithm reaches exactly its overflow state for
every payload, for every inclusion-respecting order below the rank bound. -/
theorem overflow (z : Block r) {N budget : ℕ} (o : SparseMask.Order (Fin R) N)
    (ord : Ordered (SparseMask.rank o)) (small : budget < bound I) :
    capped o budget (asTable ((liftTable e).fill z)) = none := by
  by_contra hn
  obtain ⟨U,Q,h,hQ⟩ := (recognize o ord _ budget).mp (Option.isSome_iff_ne_none.mpr hn)
  exact (not_le_of_gt small) ((maskedLower e z h).trans hQ)

end
end ResetScan.Shift

