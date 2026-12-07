import Mathlib

/-! Finite cut and last-singleton lemmas for the fixed-immunity-gap argument. -/
namespace ScanFixedGap

abbrev Mask := Bool × Bool × Bool

def weight (s : Mask) (a b c : ℕ) : ℕ :=
  (if s.1 then a else 0) + (if s.2.1 then b else 0) + (if s.2.2 then c else 0)

def reached (s : Mask) (a b c : ℕ) : Prop :=
  (s.1 = true → 0 < a) ∧ (s.2.1 = true → 0 < b) ∧ (s.2.2 = true → 0 < c)

/-- Distinct restricted masks of quarter mass both consist of single states. -/
theorem quarter_singletons (u v : Mask) (a b c k : ℕ)
    (ht : a+b+c = 4*k) (hk : 0<k)
    (hu : reached u a b c) (hv : reached v a b c)
    (hou : weight u a b c = k) (hov : weight v a b c = k) (hne : u ≠ v) :
    weight u 1 1 1 = 1 ∧ weight v 1 1 1 = 1 := by
  rcases u with ⟨i,j,l⟩
  rcases v with ⟨p,q,r⟩
  cases i <;> cases j <;> cases l <;> cases p <;> cases q <;> cases r <;>
    simp [weight, reached] at hu hv hou hov hne ⊢ <;> omega

theorem three_singletons_impossible (u v w : Mask) (a b c k : ℕ)
    (ht : a+b+c = 4*k) (hk : 0<k)
    (hus : weight u 1 1 1 = 1) (hvs : weight v 1 1 1 = 1) (hws : weight w 1 1 1 = 1)
    (hu : weight u a b c = k) (hv : weight v a b c = k) (hw : weight w a b c = k)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) : False := by
  have one : ∀ s : Mask, weight s 1 1 1 = 1 →
      s = (true,false,false) ∨ s = (false,true,false) ∨ s = (false,false,true) := by decide
  rcases one u hus with rfl | rfl | rfl <;>
    rcases one v hvs with rfl | rfl | rfl <;>
    rcases one w hws with rfl | rfl | rfl <;> simp_all [weight] <;> omega

theorem complement_pair_unique {X : Type*} [Nonempty X] (f : Fin 3 → X → Bool)
    (a b c d : Fin 3) (hab : ∀ x, f b x = !(f a x)) (hcd : ∀ x, f d x = !(f c x)) :
    f a = f c ∨ f a = f d := by
  have ab : a ≠ b := by
    rintro rfl
    obtain ⟨x⟩ := ‹Nonempty X›
    specialize hab x
    cases f a x <;> simp_all
  have cd : c ≠ d := by
    rintro rfl
    obtain ⟨x⟩ := ‹Nonempty X›
    specialize hcd x
    cases f c x <;> simp_all
  have pigeon : ∀ i j k l : Fin 3, i ≠ j → k ≠ l →
      i=k ∨ i=l ∨ j=k ∨ j=l := by decide
  rcases pigeon a b c d ab cd with h | h | h | h
  · exact Or.inl (congrArg f h)
  · exact Or.inr (congrArg f h)
  · subst c
    right
    funext x
    simp [hcd,hab]
  · subst d
    left
    funext x
    have hh := (hab x).symm.trans (hcd x)
    simpa using congrArg Bool.not hh

/-- An explicit width-three read-once program, with arbitrary terminal predicate. -/
def Cube : ℕ → Type
  | 0 => Unit
  | n+1 => Bool × Cube n

def zeroCube : (n : ℕ) → Cube n
  | 0 => ()
  | n+1 => (false, zeroCube n)

def Program : ℕ → Type
  | 0 => Fin 3 → Bool
  | n+1 => (Bool → Fin 3 → Fin 3) × Program n

def output : (n : ℕ) → Program n → Fin 3 → Cube n → Bool
  | 0, f, q, _ => f q
  | n+1, P, q, w => output n P.2 (P.1 w.1 q) w.2

/-- A constant at length zero; at each step the new bit either toggles
the remaining function or has no effect. This is parity on a subset plus a phase. -/
def IsAffineParity : (n : ℕ) → (Cube n → Bool) → Prop
  | 0, _ => True
  | n+1, f => IsAffineParity n (fun w => f (false,w)) ∧
      ((∀ w, f (true,w) = f (false,w)) ∨ (∀ w, f (true,w) = !(f (false,w))))

theorem complementary_program_parity (n : ℕ) (P : Program n) (a b : Fin 3)
    (h : ∀ w, output n P b w = !(output n P a w)) :
    IsAffineParity n (output n P a) := by
  induction n generalizing a b with
  | zero => trivial
  | succ n ih =>
    let : Nonempty (Cube n) := ⟨zeroCube n⟩
    have hstep (bit : Bool) (w : Cube n) :
        output n P.2 (P.1 bit b) w = !(output n P.2 (P.1 bit a) w) :=
      h (bit,w)
    refine ⟨ih P.2 _ _ (hstep false), ?_⟩
    rcases complement_pair_unique (output n P.2) _ _ _ _ (hstep true) (hstep false)
      with heq | heq
    · exact Or.inl (fun w => congrFun heq w)
    · exact Or.inr (fun w => (congrFun heq w).trans (hstep false w))

/-- Two disjoint nonempty sets at a width-three layer cannot both split. -/
theorem nonsingleton_unique (A B : Finset (Fin 3)) (h : Disjoint A B)
    (hA : 1 < A.card) : B.card ≤ 1 := by
  have hsum := Finset.card_union_of_disjoint h
  have hmax : (A ∪ B).card ≤ 3 := Finset.card_le_univ _
  omega

/-- Every trace with a singleton at depth zero has a unique last singleton. -/
theorem unique_last_anchor {k : ℕ} (anchored : Fin (k+1) → Prop) (h0 : anchored 0) :
    ∃! j, anchored j ∧ ∀ i, j < i → ¬ anchored i := by
  classical
  let S := Finset.univ.filter anchored
  have hne : S.Nonempty := ⟨0, by simpa [S] using h0⟩
  let j := S.max' hne
  have hj : j ∈ S := Finset.max'_mem _ _
  have hle (i) (hi : anchored i) : i ≤ j :=
    Finset.le_max' S i (by simpa [S] using hi)
  refine ⟨j, ⟨(Finset.mem_filter.mp hj).2, ?_⟩, ?_⟩
  · intro i hji hi
    exact (not_lt_of_ge (hle i hi)) hji
  · intro z hz
    apply le_antisymm (hle z hz.1)
    exact le_of_not_gt (fun h => hz.2 j h (Finset.mem_filter.mp hj).2)

/-- Once both parities are prescribed, the physical bit is unique. -/
theorem forced_bit (p q b : Bool) (h : xor p b = q) : b = xor p q := by
  cases p <;> cases q <;> cases b <;> simp_all

/-- After multiplication by full parity the coefficient indexed by S comes
from the complement of S. Vanishing through order t then bounds the degree. -/
theorem twist_degree {n t : ℕ} (coeff twisted : Finset (Fin n) → ℝ)
    (reindex : ∀ S, twisted S = coeff Sᶜ)
    (vanish : ∀ S : Finset (Fin n), S.card ≤ t → coeff S = 0)
    (S : Finset (Fin n)) (h : twisted S ≠ 0) :
    S.card + t + 1 ≤ n := by
  have hnc : t < Sᶜ.card := by
    by_contra! hc
    exact h ((reindex S).trans (vanish Sᶜ hc))
  have hsize := Finset.card_compl_add_card S
  simp only [Fintype.card_fin] at hsize
  omega

/-- If squaring the twist bounds the original degree by 2d, any nonzero
coefficient beyond order t forces the prefix length to be at most 3d. -/
theorem independent_length (n t d k : ℕ) (hd : n = t+1+d)
    (ht : t < k) (hk : k ≤ 2*d) : n ≤ 3*d := by omega

/-- Spectral square identity for a suffix-independent quarter predicate. -/
theorem quarter_square (f : Bool) : (4 * (f.toNat : ℤ) - 1)^2 =
    2 * (4 * (f.toNat : ℤ) - 1) + 3 := by cases f <;> decide

#print axioms quarter_singletons
#print axioms three_singletons_impossible
#print axioms complement_pair_unique
#print axioms complementary_program_parity
#print axioms nonsingleton_unique
#print axioms unique_last_anchor
#print axioms forced_bit
#print axioms twist_degree
#print axioms independent_length
#print axioms quarter_square
end ScanFixedGap
