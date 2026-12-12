import Mathlib

namespace NandFiber

open MvPolynomial

/-- Each nonempty fibre of the polynomial state map has at least p points
when the sum of the coordinate degrees is below the number of variables. -/
lemma partner {p m : ℕ} [Fact p.Prime] (qs : List (MvPolynomial (Fin m) (ZMod p)))
    (x : Fin m → ZMod p) (h : (qs.map MvPolynomial.totalDegree).sum < m) :
    ∃ y : Fin m → ZMod p, y ≠ x ∧ ∀ q ∈ qs, MvPolynomial.eval y q = MvPolynomial.eval x q := by
  let f := fun i : Fin qs.length => qs[i.val] - C (eval x qs[i.val])
  have deg : (∑ i, (f i).totalDegree) < Fintype.card (Fin m) := by
    calc
      _ ≤ ∑ i : Fin qs.length, qs[i.val].totalDegree :=
        Finset.sum_le_sum fun i _ => totalDegree_sub_C_le _ _
      _ = (qs.map totalDegree).sum := by rw [← List.sum_ofFn, List.ofFn_getElem_eq_map]
      _ < _ := by rwa [Fintype.card_fin]
  let sx : {z : Fin m → ZMod p // ∀ i, eval z (f i) = 0} := ⟨x, by simp [f]⟩
  have pos := Fintype.card_pos_iff.mpr (Nonempty.intro sx)
  have dvd : p ∣ Fintype.card {z : Fin m → ZMod p // ∀ i, eval z (f i) = 0} := by
    convert! char_dvd_card_solutions_of_fintype_sum_lt p deg using 2
  obtain ⟨sy, ne⟩ := Fintype.exists_ne_of_one_lt_card
    ((Fact.out : p.Prime).one_lt.trans_le (Nat.le_of_dvd pos dvd)) sx
  refine ⟨sy.val, fun e => ne (Subtype.ext e), List.forall_mem_iff_get.mpr ?_⟩
  intro i
  simpa only [f, map_sub, eval_C, sub_eq_zero, List.get_eq_getElem] using sy.property i

lemma degBound {p m d : ℕ} [Fact p.Prime] (f : Fin m → MvPolynomial (Fin m) (ZMod p))
    (hf : ∀ i, (f i).totalDegree ≤ d) (q : MvPolynomial (Fin m) (ZMod p)) :
    (bind₁ f q).totalDegree ≤ q.totalDegree * d := by
  conv_lhs => rw [q.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro t ht
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (Nat.mul_le_mul_right d (le_totalDegree ht))
  rw [Finsupp.sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hf i))

lemma evalBound {p m : ℕ} [Fact p.Prime] (f : Fin m → MvPolynomial (Fin m) (ZMod p))
    (z : Fin m → ZMod p) (q : MvPolynomial (Fin m) (ZMod p)) :
    eval z (bind₁ f q) = eval (fun i => eval z (f i)) q :=
  eval₂Hom_bind₁ (RingHom.id _) z f q

/-- Boolean fibres. A nonzero field input flips the corresponding bit,
so only the zero vector maps to the starting point. -/
lemma boolPartner {p m : ℕ} [Fact p.Prime] (qs : List (MvPolynomial (Fin m) (ZMod p)))
    (x : Fin m → Bool) (h : (qs.map MvPolynomial.totalDegree).sum * (p - 1) < m) :
    ∃ y : Fin m → Bool, y ≠ x ∧ ∀ q ∈ qs,
      MvPolynomial.eval (fun i => cond (y i) (1 : ZMod p) 0) q =
      MvPolynomial.eval (fun i => cond (x i) (1 : ZMod p) 0) q := by
  let f : Fin m → MvPolynomial (Fin m) (ZMod p) := fun i =>
    cond (x i) (1 - X i ^ (p - 1)) (X i ^ (p - 1))
  have hf (i : Fin m) : (f i).totalDegree ≤ p - 1 := by
    dsimp only [f]
    cases x i
    · exact (totalDegree_X_pow ..).le
    · exact (totalDegree_sub 1 (X i ^ (p - 1) : MvPolynomial (Fin m) (ZMod p))).trans
        (by simp [totalDegree_X_pow])
  have hd (l : List (MvPolynomial (Fin m) (ZMod p))) :
      ((l.map (bind₁ f)).map totalDegree).sum ≤ (l.map totalDegree).sum * (p - 1) := by
    induction l with
    | nil => simp
    | cons q l ih =>
      simp only [List.map_cons, List.sum_cons, Nat.add_mul]
      exact Nat.add_le_add (degBound f hf q) ih
  obtain ⟨z, hz, eqs⟩ := partner (qs.map (bind₁ f)) 0 ((hd qs).trans_lt h)
  let y := fun i => if z i = 0 then x i else !(x i)
  have he (i : Fin m) : eval z (f i) = cond (y i) (1 : ZMod p) 0 := by
    by_cases hi : z i = 0 <;> cases hx : x i <;>
      simp only [f, y, hx, cond_true, cond_false, map_sub, map_pow, map_one,
        eval_X, ZMod.pow_card_sub_one] <;> simp [hi]
  have ho (i : Fin m) : eval (0 : Fin m → ZMod p) (f i) = cond (x i) (1 : ZMod p) 0 := by
    cases hx : x i <;>
      simp only [f, hx, cond_true, cond_false, map_sub, map_pow, map_one, eval_X,
        ZMod.pow_card_sub_one] <;> simp
  refine ⟨y, ?_, ?_⟩
  · intro hxy
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
    change z i ≠ 0 at hi
    have := congrFun hxy i
    simp [y, hi] at this
  · intro q hq
    have eq := eqs (bind₁ f q) (List.mem_map_of_mem hq)
    rw [evalBound, evalBound] at eq
    simpa only [he, ho] using eq

end NandFiber

