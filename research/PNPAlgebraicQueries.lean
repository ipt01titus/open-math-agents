import Mathlib

/-! Decision lower bounds from the parity of the number of inputs reaching a leaf.
The polynomial systems describe adaptive paths after their answers are fixed. -/
namespace AlgebraicQueries
open Finset MvPolynomial
abbrev K := ZMod 2

/-- Some leaf contributing to an odd answer class must have total degree at least
the number of free data bits. Zero constraints and empty leaves are allowed. -/
theorem costlyLeaf {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L]
    (leaf : (V → K) → L) (selected : Finset L)
    (steps : L → ℕ) (system : (l : L) → Fin (steps l) → MvPolynomial V K)
    (path : ∀ l x, leaf x = l ↔ ∀ i, eval x (system l i) = 0)
    (oddSize : ¬ 2 ∣ (univ.filter (fun x => leaf x ∈ selected)).card) :
    ∃ l ∈ selected, Fintype.card V ≤ ∑ i, (system l i).totalDegree := by
  classical
  by_contra! h
  apply oddSize
  rw [← sum_card_fiberwise_eq_card_filter univ selected leaf]
  apply Finset.dvd_sum
  intro l hl
  have hw := char_dvd_card_solutions_of_fintype_sum_lt 2 (h l hl)
  have hc := Fintype.card_of_subtype (univ.filter (fun x => leaf x = l))
    (p := fun x => ∀ i, eval x (system l i) = 0)
    (fun x => by simpa using path l x)
  rw [← hc]
  simpa only [← Nat.card_eq_fintype_card] using hw

/-- Degree-d queries need at least ceil(number of bits/d) queries on an odd class. -/
theorem depthBound {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L]
    (leaf : (V → K) → L) (selected : Finset L)
    (steps : L → ℕ) (system : (l : L) → Fin (steps l) → MvPolynomial V K)
    (path : ∀ l x, leaf x = l ↔ ∀ i, eval x (system l i) = 0)
    (oddSize : ¬ 2 ∣ (univ.filter (fun x => leaf x ∈ selected)).card)
    (d : ℕ) (cap : ∀ l i, (system l i).totalDegree ≤ d) :
    ∃ l ∈ selected, Fintype.card V ≤ steps l * d := by
  obtain ⟨l,hl,cost⟩ := costlyLeaf leaf selected steps system path oddSize
  refine ⟨l,hl,cost.trans ?_⟩
  simpa using (Finset.sum_le_sum (s := (univ : Finset (Fin (steps l))))
    (fun i _ => cap l i))

/-- Gate outputs are unique auxiliary bits. Each binary AND contributes a quadratic
equation and each affine answer contributes at most one degree. -/
theorem liftedCost {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L]
    (leaf : (V → K) → L) (selected : Finset L) (g q : L → ℕ)
    (system : (l : L) → Fin (g l + q l) → MvPolynomial (V ⊕ Fin (g l)) K)
    (uniqueExtension : ∀ l, {x : V → K // leaf x = l} ≃
      {w : (V ⊕ Fin (g l)) → K // ∀ i, eval w (system l i) = 0})
    (deg : ∀ l, (∑ i, (system l i).totalDegree) ≤ 2*g l + q l)
    (oddSize : ¬ 2 ∣ (univ.filter (fun x => leaf x ∈ selected)).card) :
    ∃ l ∈ selected, Fintype.card V ≤ g l + q l := by
  classical
  by_contra! h
  apply oddSize
  rw [← sum_card_fiberwise_eq_card_filter univ selected leaf]
  apply Finset.dvd_sum
  intro l hl
  have hd : (∑ i, (system l i).totalDegree) < Fintype.card (V ⊕ Fin (g l)) := by
    rw [Fintype.card_sum, Fintype.card_fin]
    have := h l hl
    have := deg l
    omega
  have hw := char_dvd_card_solutions_of_fintype_sum_lt 2 hd
  rw [← Fintype.card_subtype (fun x => leaf x = l), Fintype.card_congr (uniqueExtension l)]
  simpa only [← Nat.card_eq_fintype_card] using hw

def miss {n : ℕ} (x : Fin n × Bool → K) : Prop :=
  ∀ i, ¬ (x (i,false) = 1 ∧ x (i,true) = 1)

instance {n : ℕ} (x : Fin n × Bool → K) : Decidable (miss x) := by
  unfold miss
  infer_instance

abbrev NoPair := {p : K × K // ¬ (p.1 = 1 ∧ p.2 = 1)}

def noBijection (n : ℕ) : {x : Fin n × Bool → K // miss x} ≃ (Fin n → NoPair) where
  toFun x i := ⟨(x.1 (i,false), x.1 (i,true)), x.2 i⟩
  invFun z := ⟨fun (i,b) => if b then (z i).1.2 else (z i).1.1, fun i => (z i).2⟩
  left_inv := by
    intro x
    apply Subtype.ext
    funext ⟨i,b⟩
    cases b <;> rfl
  right_inv := by intro z; funext i; rfl

theorem noCount (n : ℕ) : Fintype.card {x : Fin n × Bool → K // miss x} = 3^n := by
  classical
  rw [Fintype.card_congr (noBijection n), Fintype.card_fun, Fintype.card_fin]
  have hc : Fintype.card NoPair = 3 := by decide
  rw [hc]

theorem yesCount (n : ℕ) :
    Fintype.card {x : Fin n × Bool → K // ¬ miss x} = 4^n - 3^n := by
  rw [Fintype.card_subtype_compl, noCount, Fintype.card_fun]
  norm_num [Nat.mul_comm n 2, pow_mul]

theorem countsOdd (n : ℕ) (hn : 0 < n) :
    ¬ 2 ∣ 3^n ∧ ¬ 2 ∣ 4^n - 3^n := by
  have h₃ : Odd (3^n) := (by decide : Odd 3).pow
  have h₄ : Even (4^n) := (by decide : Even 4).pow_of_ne_zero (by omega)
  have le : 3^n ≤ 4^n := Nat.pow_le_pow_left (by decide) n
  rcases h₃ with ⟨a, ha⟩
  rcases h₄ with ⟨b, hb⟩
  omega

/-- The lower bound is attained as a lower bound along an actual input of each
answer value, with no restriction on the order of the queries. -/
theorem perAnswer {n : ℕ} (hn : 0 < n) {L : Type*} [DecidableEq L]
    (leaf : ((Fin n × Bool) → K) → L) (out : L → Bool)
    (correct : ∀ x, out (leaf x) = false ↔ miss x)
    (steps : L → ℕ) (system : (l : L) → Fin (steps l) → MvPolynomial (Fin n × Bool) K)
    (path : ∀ l x, leaf x = l ↔ ∀ i, eval x (system l i) = 0)
    (d : ℕ) (cap : ∀ l i, (system l i).totalDegree ≤ d) (answer : Bool) :
    ∃ x, out (leaf x) = answer ∧ 2*n ≤ steps (leaf x) * d := by
  classical
  let selected := (univ.image leaf).filter (fun l => out l = answer)
  have mem (x) : leaf x ∈ selected ↔ out (leaf x) = answer := by simp [selected]
  have hc := Fintype.card_of_subtype (univ.filter (fun x => leaf x ∈ selected))
    (p := fun x => out (leaf x) = answer) (fun x => by simpa using mem x)
  have parity : ¬ 2 ∣ (univ.filter (fun x => leaf x ∈ selected)).card := by
    rw [← hc]
    cases answer with
    | false =>
      rw [Fintype.card_congr (Equiv.subtypeEquivRight correct), noCount]
      exact (countsOdd n hn).1
    | true =>
      have opposite (x) : out (leaf x) = true ↔ ¬ miss x := by
        rw [← correct x]
        cases out (leaf x) <;> simp
      rw [Fintype.card_congr (Equiv.subtypeEquivRight opposite), yesCount]
      exact (countsOdd n hn).2
  obtain ⟨l,hl,cost⟩ := depthBound leaf selected steps system path parity d cap
  obtain ⟨hx,ha⟩ := Finset.mem_filter.mp hl
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hx
  exact ⟨x,ha,by simpa [Nat.mul_comm] using cost⟩

/-- For odd degree, two queries suffice for two equal wings with one middle pair.
Each answer polynomial has degree at most one more than that of the wing flags. -/
theorem twoQueries (u v x y : Bool) :
    (if xor (x && u) v then xor (x && u) u else xor (x && u) (y && v)) =
      (u && v && !(x && y)) := by
  cases u <;> cases v <;> cases x <;> cases y <;> decide

end AlgebraicQueries
