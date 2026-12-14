import PNPNandResets

/-!
# Short quadratic inputs, tradeoffs for adaptive queries and NAND errors

Research with @ipt01titus on the ordered recognition step in Left to Solve.
The NAND model is due to @NotoriousPyro. See PNPNandResets.md for definitions,
the additional quartic argument on paper, dependencies and limitations.
-/

namespace ResetScan

/-- The constant, linear, and quadratic Boolean monomials of an address. -/
def quadrLabel {r N : ℕ} (e : Fin N ≃ ((Unit ⊕ Fin r) ⊕ Fin r × Fin r))
    (i : Fin r → Bool) (j : Fin N) : Bool :=
  match e j with
  | .inl (.inl _) => true
  | .inl (.inr k) => i k
  | .inr (k,l) => i k && i l

end ResetScan

namespace ResetScan
open FreeScan Sketch Finset

/-- After prescribing a pattern on a set of addresses, at most a reciprocal
fraction of the Walsh tables can agree there. No independence assumption
is required on the addresses. -/
theorem matchBound {r : ℕ} (S : Finset (Fin r → Bool)) (b : Word (Fin r → Bool)) :
    S.card * (Finset.univ.filter (fun a : Fin r → Bool => ∀ i ∈ S, parity a i = b i)).card ≤ 2^r := by
  classical
  by_cases empty : S.card = 0
  · simp [empty]
  let T := Finset.univ.filter (fun a : Fin r → Bool => ∀ i ∈ S, parity a i = b i)
  let c : S → ℝ := fun i => signB (b i)
  let w : (Fin r → Bool) → ℝ := fun a => (∑ i : S, signB (parity a i) * c i)^2
  have unit (i : S) : (c i)^2 = 1 := by
    dsimp [c, signB]
    split <;> norm_num
  have total : ∑ a, w a = ((2:ℝ)^r) * S.card := by
    have h := parityRestricted (fun i : S => i.val) Subtype.val_injective c
    simpa [w, unit] using h
  have high (a : Fin r → Bool) (ha : a ∈ T) : w a = (S.card : ℝ)^2 := by
    have eq := (Finset.mem_filter.mp ha).2
    have term (i : S) : signB (parity a i) * c i = 1 := by
      rw [eq _ i.property]
      exact (sq (c i)).symm.trans (unit i)
    simp [w, term]
  have le : ((S.card : ℝ) * T.card) * S.card ≤ ((2 : ℝ)^r) * S.card := by
    calc
      _ = ∑ _ ∈ T, (S.card : ℝ)^2 := by
        rw [sum_const, nsmul_eq_mul]
        ring
      _ = ∑ a ∈ T, w a := (sum_congr rfl high).symm
      _ ≤ ∑ a, w a := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by
        intro a _ _
        exact sq_nonneg _)
      _ = _ := total
  have pos : 0 < (S.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero empty
  have h := le_of_mul_le_mul_right le pos
  change S.card * T.card ≤ 2^r
  exact_mod_cast h

end ResetScan

/-!
Each prescribed bit at an address fixes the corresponding Walsh character
of the quadratic label. Prescribed bits also fix each product of two such
characters. All singletons and unordered pairs give distinct characters.
-/

namespace ResetScan
open FreeScan Sketch Finset

variable {r N : ℕ} (e : Fin N ≃ ((Unit ⊕ Fin r) ⊕ Fin r × Fin r))

namespace QuadGuard

private def pairLabel (p : (Fin r → Bool) × (Fin r → Bool)) (k : Fin N) : Bool :=
  xor (quadrLabel e p.1 k) (quadrLabel e p.2 k)

private lemma singleInj : Function.Injective (quadrLabel e) := by
  intro i j h
  funext k
  simpa [quadrLabel] using congrFun h (e.symm (.inl (.inr k)))

/-- A differing coordinate orients a pair. Its quadratic row and the
linear part together recover both addresses, coordinate by coordinate. -/
private lemma pairInj (i j a b : Fin r → Bool) (ne : i ≠ j)
    (eq : pairLabel e (i,j) = pairLabel e (a,b)) :
    (i,j) = (a,b) ∨ (i,j) = (b,a) := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp ne
  have lin (l : Fin r) : xor (i l) (j l) = xor (a l) (b l) := by
    simpa [pairLabel, quadrLabel] using congrFun eq (e.symm (.inl (.inr l)))
  have row (l : Fin r) : xor (i k && i l) (j k && j l) =
      xor (a k && a l) (b k && b l) := by
    simpa [pairLabel, quadrLabel] using congrFun eq (e.symm (.inr (k,l)))
  have recover : ∀ u v x y z t : Bool, u ≠ v → xor x y = xor z t →
      xor (u && x) (v && y) = xor (u && z) (v && t) → x = z ∧ y = t := by decide
  have orient : ∀ u v x y : Bool, u ≠ v → xor u v = xor x y →
      (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by decide
  rcases orient _ _ _ _ hk (lin k) with ⟨ha,hb⟩|⟨ha,hb⟩
  · have both (l : Fin r) : i l = a l ∧ j l = b l :=
      recover _ _ _ _ _ _ hk (lin l) (by simpa only [ha,hb] using row l)
    exact Or.inl (Prod.ext (funext fun l => (both l).1) (funext fun l => (both l).2))
  · have both (l : Fin r) : i l = b l ∧ j l = a l := by
      apply recover _ _ _ _ _ _ hk
      · exact (lin l).trans (Bool.xor_comm _ _)
      · have h := row l
        rw [ha,hb] at h
        exact h.trans (Bool.xor_comm _ _)
    exact Or.inr (Prod.ext (funext fun l => (both l).1) (funext fun l => (both l).2))

private lemma pairCount (S : Finset (Fin r → Bool)) :
    S.offDiag.card ≤ 2 * (S.offDiag.image (pairLabel e)).card := by
  classical
  calc
    _ = ∑ z ∈ S.offDiag.image (pairLabel e),
        (S.offDiag.filter (fun p => pairLabel e p = z)).card :=
          Finset.card_eq_sum_card_image _ _
    _ ≤ ∑ _ ∈ S.offDiag.image (pairLabel e), (2 : ℕ) := by
      refine Finset.sum_le_sum ?_
      intro z hz
      obtain ⟨⟨a,b⟩,_,rfl⟩ := Finset.mem_image.mp hz
      have sub : S.offDiag.filter (fun p => pairLabel e p = pairLabel e (a,b)) ⊆
          {(a,b),(b,a)} := by
        rintro ⟨i,j⟩ h
        obtain ⟨mem,eq⟩ := Finset.mem_filter.mp h
        rw [Finset.mem_insert, Finset.mem_singleton]
        exact pairInj e i j a b (Finset.mem_offDiag.mp mem).2.2 eq
      exact (Finset.card_le_card sub).trans ((Finset.card_insert_le _ _).trans (by simp))
    _ = _ := by rw [sum_const,smul_eq_mul,Nat.mul_comm]

private lemma separate (S : Finset (Fin r → Bool)) :
    S.card * (S.card + 1) ≤ 2 *
      (S.image (quadrLabel e) ∪ S.offDiag.image (pairLabel e)).card := by
  classical
  have disj : Disjoint (S.image (quadrLabel e)) (S.offDiag.image (pairLabel e)) := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨⟨a,b⟩,_,eq⟩ := Finset.mem_image.mp hp
    simpa [pairLabel, quadrLabel] using congrFun eq (e.symm (.inl (.inl ())))
  rw [Finset.card_union_of_disjoint disj, Finset.card_image_of_injective _ (singleInj e),
    Nat.mul_add, Nat.mul_one]
  have h := pairCount e S
  rw [Finset.offDiag_card] at h
  omega

private lemma pairSign (a : Fin N → Bool) (i j : Fin r → Bool) :
    signB (parity a (pairLabel e (i,j))) =
      signB (parity a (quadrLabel e i)) * signB (parity a (quadrLabel e j)) := by
  rw [paritySign,paritySign,paritySign,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro k _
  have bit (x y z : Bool) : signB (x && xor y z) =
      signB (x && y) * signB (x && z) := by
    cases x <;> cases y <;> cases z <;> norm_num [signB]
  exact bit (a k) (quadrLabel e i k) (quadrLabel e j k)

end QuadGuard
open QuadGuard

/-- Under a uniform random quadratic polynomial over the Boolean cube,
the chance to realize any prescribed h-bit pattern is at most 2/(h(h+1)). -/
theorem matchQuadratic (S : Finset (Fin r → Bool)) (b : Word (Fin r → Bool)) :
    S.card * (S.card + 1) *
      (Finset.univ.filter (fun a : Fin N → Bool => ∀ i ∈ S, parity a (quadrLabel e i) = b i)).card
        ≤ 2 * 2^N := by
  classical
  by_cases ok : ∃ c : Fin N → Bool, ∀ i ∈ S, parity c (quadrLabel e i) = b i
  · obtain ⟨c,hc⟩ := ok
    let T := S.image (quadrLabel e) ∪ S.offDiag.image (pairLabel e)
    have sub : Finset.univ.filter (fun a : Fin N → Bool =>
        ∀ i ∈ S, parity a (quadrLabel e i) = b i) ⊆
        Finset.univ.filter (fun a : Fin N → Bool => ∀ z ∈ T, parity a z = parity c z) := by
      intro a ha
      have h := (Finset.mem_filter.mp ha).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ a,?_⟩
      intro z hz
      rcases Finset.mem_union.mp hz with single|pair
      · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp single
        exact (h i hi).trans (hc i hi).symm
      · obtain ⟨⟨i,j⟩,mem,rfl⟩ := Finset.mem_image.mp pair
        obtain ⟨hi,hj,_⟩ := Finset.mem_offDiag.mp mem
        have inj : Function.Injective signB := by
          intro x y
          cases x <;> cases y <;> norm_num [signB]
        apply inj
        rw [pairSign, pairSign, h i hi, h j hj, hc i hi, hc j hj]
    exact (Nat.mul_le_mul (separate e S) (Finset.card_le_card sub)).trans
      (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 (matchBound T (parity c)))
  · have nil : Finset.univ.filter (fun a : Fin N → Bool =>
        ∀ i ∈ S, parity a (quadrLabel e i) = b i) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun a ha => ok ⟨a,(Finset.mem_filter.mp ha).2⟩
    rw [nil,Finset.card_empty,Nat.mul_zero]
    exact Nat.zero_le _

end ResetScan

namespace ResetScan

open Sketch NandCube
namespace QuadraticProof
open NandCube.MaskProof

variable {r N : ℕ}

/-- Four NANDs compute XOR of the outputs before and after any extension. -/
lemma appendXor (g t : Gates) :
    ∃ z : Gates, z.length = g.length + t.length + 4 ∧
      ∀ i : Fin r → Bool, outG z i = Bool.xor (outG g i) (outG (g ++ t) i) := by
  let u := (g ++ t) ++ [(pos r g, pos r (g ++ t))]
  let v := u ++ [(pos r g, pos r u)]
  let w := v ++ [(pos r (g ++ t), pos r u)]
  refine ⟨w ++ [(pos r v, pos r w)], ?_, ?_⟩
  · simp [w, v, u, Nat.add_assoc]
  intro i
  have hu : outG u i = !(outG g i && outG (g ++ t) i) := by
    unfold u
    rw [nand, keep, readLast]
  have hv : outG v i = !(outG g i && outG u i) := by
    unfold v
    rw [nand, readLast]
    unfold u
    rw [List.append_assoc, keep]
  have hw : outG w i = !(outG (g ++ t) i && outG u i) := by
    unfold w
    rw [nand]
    have hs : wire v i (pos r u) = outG u i := keep u _ i
    rw [hs]
    unfold v u
    rw [List.append_assoc (g ++ t), keep]
  have hkeep : wire w i (pos r v) = outG v i := keep v _ i
  rw [nand, hkeep, readLast, hv, hw, hu]
  cases outG g i <;> cases outG (g ++ t) i <;> rfl

/-- Two NANDs evaluate any of the features, treating the unit as a constant wire. -/
lemma feature (g : Gates) (e : Fin N ≃ ((Unit ⊕ Fin r) ⊕ Fin r × Fin r)) (j : Fin N) :
    ∃ t : Gates, t.length = 2 ∧ ∀ i : Fin r → Bool,
      outG (g ++ t) i = quadrLabel e i j := by
  have pair : ∃ x y : ℕ, ∀ i : Fin r → Bool, (wire g i x && wire g i y) = quadrLabel e i j := by
    rcases hv : e j with (u|k)|⟨k,l⟩
    · exact ⟨1, 1, fun i => by simp [quadrLabel, hv, readTrue]⟩
    · exact ⟨1, k.val + 2, fun i => by simp [quadrLabel, hv, readTrue, readVar]⟩
    · exact ⟨k.val + 2, l.val + 2, fun i => by simp [quadrLabel, hv, readVar]⟩
  obtain ⟨x,y,he⟩ := pair
  let u := g ++ [(x,y)]
  refine ⟨[(x,y), (pos r u, pos r u)], rfl, fun i => ?_⟩
  rw [show g ++ [(x,y), (pos r u, pos r u)] = u ++ [(pos r u, pos r u)] by
    simp [u, List.append_assoc], inv, readLast]
  unfold u
  rw [nand, Bool.not_not, he]

lemma accumulate (e : Fin N ≃ ((Unit ⊕ Fin r) ⊕ Fin r × Fin r))
    (a : Fin N → Bool) (js : List (Fin N)) :
    ∃ g : Gates, g.length ≤ 6 * js.length + 1 ∧ ∀ i : Fin r → Bool,
      outG g i = (js.map (fun j => a j && quadrLabel e i j)).foldl Bool.xor false := by
  induction js using List.reverseRecOn with
  | nil =>
    refine ⟨[(1,1)], by simp, fun i => ?_⟩
    change outG ([] ++ [(1,1)]) i = false
    rw [inv, readTrue]
    rfl
  | append_singleton js j ih =>
    obtain ⟨g, hg, he⟩ := ih
    cases ha : a j with
    | false =>
      refine ⟨g, ?_, ?_⟩
      · simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      intro i
      rw [he, List.map_append, List.foldl_append]
      simp [ha]
    | true =>
      obtain ⟨t, ht, eq⟩ := feature g e j
      obtain ⟨z, hz, ev⟩ := appendXor (r := r) g t
      refine ⟨z, ?_, ?_⟩
      · simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      intro i
      rw [ev, eq, he, List.map_append, List.foldl_append]
      simp [ha]

lemma pointers (r : ℕ) : r + 2 + (6 * (1 + r + r * r) + 1) < 2^(4*(r+1)) := by
  induction r with
  | zero => decide
  | succ k ih =>
    rw [show 4*(k.succ+1) = 4*(k+1)+4 by omega, pow_add, show (2:ℕ)^4 = 16 by decide]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul] at ih ⊢
    omega

end QuadraticProof

/-- Every selected quadratic row has a short NAND description, including at arity zero. -/
theorem quadraticTable {n r N : ℕ} (hn : 1000000 ≤ n) (hr : r+r ≤ n)
    (e : Fin N ≃ ((Unit ⊕ Fin r) ⊕ Fin r × Fin r)) (a : Fin N → Bool) :
    ∃ t : List Bool, t.length = 2^r ∧
      (∀ i : Fin r → Bool, NandCube.bit t (List.ofFn i) = parity a (quadrLabel e i)) ∧
      NandCube.Fits r ((r+1)*n^3) t := by
  obtain ⟨t, ht, val⟩ := tbl (fun i => parity a (quadrLabel e i))
  have hN : N = 1 + r + r*r := by simpa using Fintype.card_congr e
  obtain ⟨gs, hg, out⟩ := QuadraticProof.accumulate e a (List.ofFn fun j => j)
  rw [List.length_ofFn] at hg
  have room : r+2+gs.length < 2^(4*(r+1)) :=
    lt_of_le_of_lt (Nat.add_le_add_left (by omega) _) (QuadraticProof.pointers r)
  obtain ⟨c, hc, ev⟩ := encodeG (n := r) gs room
  refine ⟨t, ht, val, c, ?_, ?_⟩
  · have hrn : r*r ≤ n*n := Nat.mul_self_le_mul_self (by omega)
    have hs : n ≤ n*n := by nlinarith
    have hcube : 200*(n*n) ≤ n^3 := by
      rw [pow_succ n 2, sq, mul_comm 200]
      exact Nat.mul_le_mul_left _ (by omega)
    rw [hc, show 8*(r+1)*gs.length = (r+1)*(8*gs.length) by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  · intro l hl
    obtain ⟨i, rfl⟩ : ∃ i : Fin r → Bool, l = List.ofFn i := by
      subst r
      exact ⟨l.get, (List.ofFn_get _).symm⟩
    rw [ev, out, val, List.map_ofFn]
    rfl

end ResetScan

namespace ResetScan
open Finset

/-- A tail bounded by `2/(h*(h+1))` gives mean at most three. We keep
the remainder after truncation and clear denominators over the naturals. -/
theorem meanQuadratic {N : ℕ} (c : (Fin N → Bool) → ℕ)
    (tail : ∀ h, h * (h+1) * (Finset.univ.filter (fun a => h < c a)).card ≤ 2 * 2^N) :
    ∑ a, c a ≤ 3 * 2^N := by
  let t (h : ℕ) := ∑ a, min (c a) h
  let count (h : ℕ) := (Finset.univ.filter (fun a => h < c a)).card
  have step (h : ℕ) : t (h+1) = t h + count h := by
    have point (a : Fin N → Bool) :
        min (c a) (h+1) = min (c a) h + (if h < c a then 1 else 0) := by
      split <;> omega
    unfold t count
    simp only [point, sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, mul_one]
  let M := 2^N
  have trunc (k : ℕ) : (k+1) * t (k+1) + 2*M ≤ (k+1) * (3*M) := by
    induction k with
    | zero =>
      have base : t 1 ≤ M := by
        calc
          _ ≤ ∑ _ : Fin N → Bool, (1 : ℕ) := sum_le_sum (fun _ _ => min_le_right _ _)
          _ = _ := by simp [M]
      simp only [zero_add, one_mul]
      omega
    | succ k ih =>
      let h := k+1
      apply Nat.le_of_mul_le_mul_left _ (show 0 < h by omega)
      calc
        h * ((h+1) * t (h+1) + 2*M)
            = h*(h+1)*t h + h*(h+1)*count h + h*(2*M) := by rw [step]; ring
        _ ≤ h*(h+1)*t h + 2*M + h*(2*M) :=
          Nat.add_le_add_right (Nat.add_le_add_left (tail h) _) _
        _ = (h+1) * (h*t h + 2*M) := by ring
        _ ≤ (h+1) * (h*(3*M)) := Nat.mul_le_mul_left _ ih
        _ = h * ((h+1)*(3*M)) := by ring
  let K := ∑ a, c a
  have full : t (K+1) = K := by
    apply sum_congr rfl
    intro a ha
    exact min_eq_left (Nat.le_succ_of_le (single_le_sum (f := c) (fun _ _ => Nat.zero_le _) ha))
  have final := trunc K
  rw [full] at final
  exact Nat.le_of_mul_le_mul_left ((Nat.le_add_right _ _).trans final) (Nat.succ_pos K)

end ResetScan

namespace ResetScan
open Finset

/-- At any positive threshold H, the quadratic tail bound gives mean
excess at most 2/H. Descend from a finite cap on the costs. -/
theorem meanExcess {N : ℕ} (c : (Fin N → Bool) → ℕ)
    (tail : ∀ h, h * (h+1) * (Finset.univ.filter (fun a => h < c a)).card ≤ 2 * 2^N)
    (H : ℕ) (Hpos : 0 < H) :
    H * (∑ a, (c a - H)) ≤ 2 * 2^N := by
  let t (h : ℕ) := ∑ a, (c a - h)
  let count (h : ℕ) := (Finset.univ.filter (fun a => h < c a)).card
  have step (h : ℕ) : t h = count h + t (h+1) := by
    have point (a : Fin N → Bool) :
        c a - h = (if h < c a then 1 else 0) + (c a - (h+1)) := by
      split <;> omega
    unfold t count
    simp only [point, sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, mul_one]
  let M := 2 * 2^N
  have bound (k h : ℕ) (pos : 0 < h) (cap : ∀ a, c a ≤ h + k) : h * t h ≤ M := by
    induction k generalizing h with
    | zero =>
      have empty : t h = 0 :=
        sum_eq_zero (fun a _ => Nat.sub_eq_zero_of_le (cap a))
      rw [empty, mul_zero]
      exact Nat.zero_le _
    | succ k ih =>
      have next := ih (h+1) (Nat.lt_succ_of_lt pos) (fun a => by have := cap a; omega)
      apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos h)
      calc
        (h+1) * (h * t h) = h*(h+1)*count h + h*((h+1)*t (h+1)) := by rw [step]; ring
        _ ≤ M + h*M := Nat.add_le_add (tail h) (Nat.mul_le_mul_left _ next)
        _ = (h+1)*M := by ring
  apply bound (∑ a, c a) H Hpos
  intro a
  exact (single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (mem_univ a)).trans
    (Nat.le_add_left _ _)

end ResetScan

namespace ResetScan
open FreeScan Sketch Finset
variable {r N : ℕ}

abbrev Index (r : ℕ) := ((Unit ⊕ Fin r) ⊕ Fin r × Fin r)
abbrev Block (r : ℕ) := Word (Fin r → Bool)
def quad (e : Fin N ≃ Index r) (a : Fin N → Bool) : Block r :=
  fun i => parity a (quadrLabel e i)

/-- The combinatorial input needed from the family of affordable words. -/
def Tail (family : (Fin N → Bool) → Block r) : Prop :=
  ∀ (S : Finset (Fin r → Bool)) (b : Block r), S.card * (S.card+1) *
    (univ.filter (fun a => ∀ i ∈ S, family a i = b i)).card ≤ 2 * 2^N

theorem priceTail {family : (Fin N → Bool) → Block r} (bound : Tail family)
    (q : Tape (Fin r → Bool)) (h : ℕ) :
    h * (h+1) * (univ.filter (fun a => h < price q (family a))).card ≤ 2 * 2^N := by
  by_cases bad : ∃ x, h < price q x
  · obtain ⟨S,b,sz,pattern⟩ := tailPattern q h bad
    have sub : (univ.filter (fun a => h < price q (family a))) ⊆
        univ.filter (fun a => ∀ i ∈ S, family a i = b i) := by
      intro a ha
      exact mem_filter.mpr ⟨mem_univ _,pattern (family a) (mem_filter.mp ha).2⟩
    refine (Nat.mul_le_mul_left _ (card_le_card sub)).trans ?_
    simpa only [sz] using bound S b
  · have clear (a) : ¬ h < price q (family a) := fun ha => bad ⟨_,ha⟩
    simp [clear]

def Budget {m : ℕ} (menu : Fin m → Tape (Fin r → Bool)) (p B : ℕ) (x : Block r) :=
  ∀ S : Finset (Fin m), S.card ≤ p → ∑ j ∈ S, (price (menu j) x + 1) ≤ B

theorem shortPath {family : (Fin N → Bool) → Block r} (bound : Tail family)
    {m : ℕ} (menu : Fin m → Tape (Fin r → Bool)) (p : ℕ) :
    ∃ a, Budget menu p (m*3 + min m p) (family a) := by
  apply cheapMenu menu p family 3
  intro q
  simpa using meanQuadratic (fun a => price q (family a)) (priceTail bound q)

end ResetScan

namespace ResetScan
open FreeScan Finset

variable {r N m p : ℕ} {σ : Type}

theorem tailQuad (e : Fin N ≃ Index r) : Tail (quad e) := by
  intro S b
  exact matchQuadratic e S b

/-- Pay a cutoff for each used tape, then charge the excess over all tapes. -/
theorem lowExcess {family : (Fin N → Bool) → Block r} (bound : Tail family)
    (menu : Fin m → Tape (Fin r → Bool)) (H : ℕ) (hp : 0 < H) :
    ∃ a, H * (∑ j, (price (menu j) (family a) - H)) ≤ 2 * m := by
  have upper : ∑ a, H * (∑ j, (price (menu j) (family a) - H)) ≤ (2 * m) * 2^N := by
    rw [← Finset.mul_sum, sum_comm, Finset.mul_sum]
    refine (sum_le_sum (fun j _ => meanExcess (fun a => price (menu j) (family a))
      (priceTail bound (menu j)) H hp)).trans ?_
    simp [Nat.mul_assoc, Nat.mul_left_comm]
  by_contra! fail
  have larger := sum_lt_sum_of_nonempty (univ_nonempty (α := Fin N → Bool)) (fun a _ => fail a)
  exact (not_lt_of_ge upper) (by simpa [Nat.mul_comm] using larger)

theorem tradePath {family : (Fin N → Bool) → Block r} (bound : Tail family)
    (menu : Fin m → Tape (Fin r → Bool)) (p H : ℕ) (hp : 0 < H) :
    ∃ a, Budget menu p (p*(H+1) + 2*m/H) (family a) := by
  obtain ⟨a,small⟩ := lowExcess bound menu H hp
  refine ⟨a,?_⟩
  intro S hs
  have step (j) : price (menu j) (family a) + 1 ≤ H+1 + (price (menu j) (family a) - H) := by omega
  refine (sum_le_sum (fun j _ => step j)).trans ?_
  rw [sum_add_distrib]
  apply Nat.add_le_add
  · simpa using Nat.mul_le_mul_right (H+1) hs
  · refine (sum_le_sum_of_subset (subset_univ _)).trans ?_
    exact (Nat.le_div_iff_mul_le hp).mpr (by rw [Nat.mul_comm]; exact small)

/-- One pattern probability per tape suffices even with arbitrary adaptive
selection among the tapes. This form also applies to other families. -/
theorem rarePath [Fintype σ] [Nonempty σ]
    (family : σ → Block r) (menu : Fin m → Tape (Fin r → Bool)) (p h D : ℕ)
    (rarity : ∀ (S : Finset (Fin r → Bool)) (b : Block r), S.card = h →
      D * (univ.filter (fun a => ∀ i ∈ S, family a i = b i)).card ≤ Fintype.card σ)
    (few : m < D) :
    ∃ a, Budget menu p (p*(h+1)) (family a) := by
  classical
  let bad (j : Fin m) := univ.filter (fun a => h < price (menu j) (family a))
  have each (j : Fin m) : D * (bad j).card ≤ Fintype.card σ := by
    by_cases someBad : ∃ x, h < price (menu j) x
    · obtain ⟨S,b,sz,pattern⟩ := tailPattern (menu j) h someBad
      refine (Nat.mul_le_mul_left _ (card_le_card ?_)).trans (rarity S b sz)
      intro a ha
      exact mem_filter.mpr ⟨mem_univ _,pattern (family a) (mem_filter.mp ha).2⟩
    · have clear (a) : ¬ h < price (menu j) (family a) := fun ha => someBad ⟨_,ha⟩
      simp [bad,clear]
  have size : (univ.biUnion bad).card < Fintype.card σ := by
    apply Nat.lt_of_mul_lt_mul_left (a := D)
    refine lt_of_le_of_lt (Nat.mul_le_mul_left D (card_biUnion_le)) ?_
    rw [Finset.mul_sum]
    refine lt_of_le_of_lt (sum_le_sum (fun j _ => each j)) ?_
    simpa using Nat.mul_lt_mul_of_pos_right few (Fintype.card_pos (α := σ))
  obtain ⟨a,clean⟩ := exists_mem_notMem_of_card_lt_card (show (univ.biUnion bad).card <
    (univ : Finset σ).card by simpa using size)
  refine ⟨a,?_⟩
  intro S hs
  have point (j) : price (menu j) (family a) ≤ h := by
    by_contra! gt
    exact clean.2 (mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,gt⟩⟩)
  exact (sum_le_sum (fun j _ => Nat.add_le_add_right (point j) 1)).trans
    (by simpa using Nat.mul_le_mul_right (h+1) hs)

end ResetScan

namespace ResetScan
open FreeScan OrderedScan NandCube

variable {α σ : Type} {n r m p L d t B : ℕ}

def Easy (n : ℕ) (x : Block r) :=
  ∃ u : List Bool, u.length = 2^r ∧
    (∀ i : Fin r → Bool, NandCube.bit u (List.ofFn i) = x i) ∧ Fits r ((r+1)*n^3) u

def Allows (m p B : ℕ) :=
  B = m*3 + min m p ∨ ∃ H : ℕ, 0 < H ∧ B = p*(H+1) + 2*m/H

/-- Both budgets hold for the same class of protocols, though the chosen
quadratic table may depend on the requested budget. -/
theorem easyBudget (hn : 1000000 ≤ n) (hr : r+r ≤ n)
    (menu : Fin m → Tape (Fin r → Bool)) (bound : Allows m p B) :
    ∃ x, Easy n x ∧ Budget menu p B x := by
  let e := (Fintype.equivFin (Index r)).symm
  have sel : ∃ a, Budget menu p B (quad e a) := by
    rcases bound with rfl|⟨H,hp,rfl⟩
    · exact shortPath (tailQuad e) menu p
    · exact tradePath (tailQuad e) menu p H hp
  obtain ⟨a,ok⟩ := sel
  exact ⟨_,quadraticTable hn hr e a,ok⟩

variable {menu : Fin m → Tape (Fin r → Bool)}

theorem easyCollision (start : α) (step : α → Bool → α)
    (protocol : Controlled menu p L d t (blockState start step r))
    (low : ∃ x, Easy n x ∧ Budget menu p B x)
    (room : 2^B * (charge L ^ d * 2 ^ t) < 2 ^ (2 ^ r)) :
    ∃ x y : List Bool, x.length = 2^r ∧ y.length = 2^r ∧ x ≠ y ∧
      Fits r ((r+1)*n^3) x ∧ stateAfter start step r x = stateAfter start step r y := by
  obtain ⟨X,⟨x,hx,xv,easy⟩,ok⟩ := low
  have sz : Fintype.card (Fin r → Bool) = 2 ^ r := by simp
  obtain ⟨Y,ne,eq⟩ := protocol.partner X ok (by rw [sz]; exact room)
  obtain ⟨y,hy,yv⟩ := tbl Y
  refine ⟨x,y,hx,hy,?_,easy,?_⟩
  · intro same
    apply ne
    funext i
    rw [← yv i, ← same, xv]
  rw [atBlock start step x hx X xv, atBlock start step y hy Y yv, eq]

theorem manyErrorsOfBudget (hn : 1000000 ≤ n) (hr : r+r ≤ n)
    (start : α) (step : α → Bool → α) (out : α → Bool)
    (protocol : Controlled menu p L d t (blockState start step r))
    (low : ∃ x, Easy n x ∧ Budget menu p B x)
    (room : 2 ^ B * (charge L ^ d * 2 ^ t) < 2 ^ (2 ^ r)) :
    ∃ W : Finset (List Bool), 2^((n/11)^2) ≤ W.card ∧
      ∀ v ∈ W, v.length = 2^n ∧ ¬(out (v.foldl step start) = true ↔ Fits n ((n+1)^4) v) := by
  obtain ⟨x,y,hx,hy,diff,easy,merge⟩ := easyCollision start step protocol low room
  exact collisionErrors hn hr start step out hx hy diff easy merge

theorem manyErrors (hn : 1000000 ≤ n) (hr : r+r ≤ n)
    (start : α) (step : α → Bool → α) (out : α → Bool)
    (protocol : Controlled menu p L d t (blockState start step r)) (bound : Allows m p B)
    (room : 2 ^ B * (charge L ^ d * 2 ^ t) < 2 ^ (2 ^ r)) :
    ∃ W : Finset (List Bool), 2^((n/11)^2) ≤ W.card ∧
      ∀ v ∈ W, v.length = 2^n ∧ ¬(out (v.foldl step start) = true ↔ Fits n ((n+1)^4) v) :=
  manyErrorsOfBudget hn hr start step out protocol (easyBudget hn hr menu bound) room

theorem rareErrors [Fintype σ] [Nonempty σ] (hn : 1000000 ≤ n) (hr : r+r ≤ n)
    (start : α) (step : α → Bool → α) (out : α → Bool)
    (protocol : Controlled menu p L d t (blockState start step r))
    (family : σ → Block r) (small : ∀ a, Easy n (family a)) (h D : ℕ)
    (rarity : ∀ (S : Finset (Fin r → Bool)) (b : Block r), S.card = h →
      D * (Finset.univ.filter (fun a => ∀ i ∈ S, family a i = b i)).card ≤ Fintype.card σ)
    (few : m < D) (room : 2 ^ (p*(h+1)) * (charge L ^ d * 2 ^ t) < 2 ^ (2 ^ r)) :
    ∃ W : Finset (List Bool), 2^((n/11)^2) ≤ W.card ∧
      ∀ v ∈ W, v.length = 2^n ∧ ¬(out (v.foldl step start) = true ↔ Fits n ((n+1)^4) v) := by
  obtain ⟨a,ok⟩ := rarePath family menu p h D rarity few
  exact manyErrorsOfBudget hn hr start step out protocol ⟨_,small a,ok⟩ room

theorem correctBound (hn : 1000000 ≤ n) (hr : r+r ≤ n)
    (start : α) (step : α → Bool → α) (out : α → Bool)
    (protocol : Controlled menu p L d t (blockState start step r))
    (ok : CorrectAt n start step out) (bound : Allows m p B) :
    2 ^ (2 ^ r) ≤ 2 ^ B * ((2*(1+(L+1)^2))^d * 2^t) := by
  by_contra! room
  obtain ⟨W,hw,wrong⟩ := manyErrors hn hr start step out protocol bound room
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by positivity) hw)
  exact (wrong x hx).2 (ok x (wrong x hx).1)

theorem bitBound {b : ℕ} (hn : 1000000 ≤ n) (hr : r+r ≤ n)
    (start : α) (step : α → Bool → α) (out : α → Bool)
    (protocol : Controlled menu p L d t (blockState start step r))
    (ok : CorrectAt n start step out) (bound : Allows m p B) (len : L+1 ≤ 2^b) :
    2^r ≤ B + ((2 + b*2)*d + t) := by
  have chargeBound : 2*(1+(L+1)^2) ≤ 2^(2+b*2) := by
    rw [pow_add, pow_mul]
    have large : 1 ≤ (2^b)^2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have mono := Nat.pow_le_pow_left len 2
    omega
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_add, pow_add, pow_mul]
  exact (correctBound hn hr start step out protocol ok bound).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left chargeBound d)))

end ResetScan
