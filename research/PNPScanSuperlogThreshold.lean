import Mathlib

/-! Exact gap arithmetic, domination for a superlogarithmic profile, robust witness
recovery when a single guessed gap is promised, and the equality matrix lower bound. -/
namespace ScanSuperlogThreshold

theorem measured_gap (h L : ℕ) (hL : 0 < L) :
    (h + 2*L) - 2*(L-1) - 1 = h+1 := by omega

theorem shell_parameters (m d h : ℕ) (hcore : h+1 ≤ d) (hm : d+1 ≤ m)
    (hp : (m-d+1)%2 = 0) :
    0 < (m-d+1)/2 ∧ h + (d-1-h) + 2*((m-d+1)/2) = m ∧
    (d-1-h) + 2*((m-d+1)/2 - 1) = m-h-2 := by omega

/-- The exponent e=floor(h/k)+1 makes k*e large enough for the core. -/
theorem scale_covers (h k : ℕ) (hk : 0 < k) : h+1 ≤ k*(h/k+1) := by
  have he := Nat.div_add_mod h k
  have hr := Nat.mod_lt h hk
  rw [Nat.mul_add, Nat.mul_one]
  omega

def dominatesLog (cap : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, ∃ b : ℕ, ∀ m : ℕ, b ≤ m → k*m.log2 ≤ cap m

/-- No computability or monotonicity of the envelope is used. -/
theorem eventual_fit {cap : ℕ → ℕ} (hc : dominatesLog cap) (k : ℕ) (hk : 0<k) :
    ∃ b, ∀ h, b ≤ h → h+1 ≤ cap (h + 2^(h/k+1)) := by
  obtain ⟨b,hb⟩ := hc k
  refine ⟨b, fun h hh => ?_⟩
  let e := h/k+1
  have hpos : 0 < h+2^e := by positivity
  have hpow : 2^e ≤ h+2^e := by omega
  have hlog : e ≤ (h+2^e).log2 := (Nat.le_log2 (Nat.ne_of_gt hpos)).mpr hpow
  exact (scale_covers h k hk).trans ((Nat.mul_le_mul_left k hlog).trans (hb (h+2^e) (Nat.le_trans hh (Nat.le_add_right h _))))

def fits (cap : ℕ → ℕ) (h e : ℕ) := 0 < e ∧ h+1 ≤ cap (h+2^e)

noncomputable def leastExp (cap : ℕ → ℕ) (h : ℕ) : ℕ := by
  classical
  exact if hx : ∃ e, fits cap h e then Nat.find hx else 0

theorem least_works_and_le {cap : ℕ → ℕ} {h e : ℕ} (he : fits cap h e) :
    fits cap h (leastExp cap h) ∧ leastExp cap h ≤ e := by
  classical
  have hx : ∃ j, fits cap h j := ⟨e,he⟩
  simp only [leastExp, dif_pos hx]
  exact ⟨Nat.find_spec hx, Nat.find_min' hx he⟩

/-- Integral form of e(h)=o(h): every integer multiple of the least successful
positive exponent eventually fits inside h. -/
theorem exponent_sublinear {cap : ℕ → ℕ} (hc : dominatesLog cap) (k : ℕ) (hk : 0<k) :
    ∃ b, ∀ h, b ≤ h → fits cap h (leastExp cap h) ∧ k*leastExp cap h ≤ h := by
  have h2k : 0<2*k := by omega
  obtain ⟨b,hb⟩ := eventual_fit hc (2*k) h2k
  refine ⟨max b (2*k), fun h hh => ?_⟩
  have hb' : b ≤ h := (le_max_left _ _).trans hh
  have hk' : 2*k ≤ h := (le_max_right _ _).trans hh
  have hq : 0 < h/(2*k) := Nat.div_pos hk' h2k
  have ok : fits cap h (h/(2*k)+1) := ⟨by omega, hb h hb'⟩
  obtain ⟨hw,hle⟩ := least_works_and_le ok
  refine ⟨hw, (Nat.mul_le_mul_left k hle).trans ?_⟩
  calc
    k*(h/(2*k)+1) ≤ k*(h/(2*k)+h/(2*k)) := Nat.mul_le_mul_left _ (by omega)
    _ = h/(2*k)*(2*k) := by ring
    _ ≤ h := Nat.div_mul_le_self _ _

theorem length_cost (h e a : ℕ) :
    (h + 2^e)^a ≤ (h+1)^a * 2^(e*a) := by
  rw [pow_mul, ← mul_pow]
  apply Nat.pow_le_pow_left
  have h1 : 1 ≤ 2^e := Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2:ℕ)) e)
  calc
    h+2^e ≤ h*2^e+2^e := Nat.add_le_add_right (by simpa using Nat.mul_le_mul_left h h1) _
    _ = (h+1)*2^e := by ring

/-- Feasibility under pins, with n more physical bits not yet chosen. -/
def feasible (sat : List Bool → Bool) : ℕ → List Bool → Bool
  | 0, p => sat p
  | n+1, p => feasible sat n (p ++ [false]) || feasible sat n (p ++ [true])

def recover (ask : ℕ → List Bool → Bool) : ℕ → List Bool → List Bool
  | 0, p => p
  | n+1, p => recover ask n (p ++ [!(ask n (p ++ [false]))])

theorem verified_sound (sat : List Bool → Bool) (ask) (n) (p)
    (h : sat (recover ask n p) = true) : feasible sat n p = true := by
  induction n generalizing p with
  | zero => exact h
  | succ n ih =>
    unfold recover at h
    cases e : ask n (p ++ [false]) <;> simp [e] at h
    · simp [feasible, ih _ h]
    · simp [feasible, ih _ h]

theorem correct_recovery (sat : List Bool → Bool) (ask) (n) (p)
    (hc : ∀ k q, k + q.length = n+p.length → ask k q = feasible sat k q) :
    sat (recover ask n p) = feasible sat n p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have h0 := hc n (p ++ [false]) (by simp; omega)
    have hs (b : Bool) : sat (recover ask n (p ++ [b])) = feasible sat n (p ++ [b]) := by
      apply ih
      intro k q h
      apply hc
      simp at h
      omega
    unfold recover feasible
    rw [h0]
    cases e : feasible sat n (p ++ [false]) <;> simp [hs,e]

/-- Arbitrarily misleading answers at the wrong gap guesses are harmless once
a completed word must pass the original predicate. -/
theorem verified_guesses {K : Type*} (tries : List K) (oracle : K → ℕ → List Bool → Bool)
    (sat : List Bool → Bool) (n : ℕ) (p : List Bool) (g : K) (hg : g ∈ tries)
    (hc : ∀ k q, k+q.length = n+p.length → oracle g k q = feasible sat k q) :
    tries.any (fun t => sat (recover (oracle t) n p)) = feasible sat n p := by
  cases h : feasible sat n p
  · apply Bool.eq_false_iff.mpr
    intro hh
    obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hh
    have := verified_sound sat (oracle i) n p hi
    simp_all
  · apply List.any_eq_true.mpr
    exact ⟨g,hg,(correct_recovery sat (oracle g) n p hc).trans h⟩

def accepts (core own other : Bool) := (core != own) && !other

theorem free_pad_bits (core u v : Bool) :
    (∑ x : Bool, ∑ y : Bool, (accepts core (xor u x) (xor v y)).toNat) = 1 := by
  simp only [Fintype.sum_bool]
  cases core <;> cases u <;> cases v <;> decide

theorem odd_other_pad (core own : Bool) : accepts core own true = false := by simp [accepts]

theorem two_pad_projection (a b u v : Bool) :
    (accepts a u v && accepts b v u) = (a && b && !u && !v) := by decide +revert

/-- The two distinguished free bits leave exactly one accepting joint choice
for each accepting core word and each assignment to the other padding bits. -/
theorem joint_count {X U V : Type*} [Fintype X] [Fintype U] [Fintype V]
    (a b : X → Bool) (u : U → Bool) (v : V → Bool) :
    (∑ x, ∑ i, ∑ j, ∑ s : Bool, ∑ t : Bool,
      ((accepts (a x) (xor (u i) s) (xor (v j) t)) &&
       (accepts (b x) (xor (v j) t) (xor (u i) s))).toNat) =
        Fintype.card U * Fintype.card V * ∑ x, (a x && b x).toNat := by
  have localMass (p q c f : Bool) :
      (∑ s : Bool, ∑ t : Bool,
       ((accepts p (xor c s) (xor f t)) && (accepts q (xor f t) (xor c s))).toNat)
        = (p && q).toNat := by
    cases p <;> cases q <;> cases c <;> cases f <;> decide
  simp_rw [localMass]
  simp [Finset.mul_sum, Nat.mul_assoc]

theorem equality_expansion {X : Type*} [Fintype X] [DecidableEq X] (x y : X) :
    (∑ z : X, (if x=z then 1 else 0 : ℝ) * (if y=z then 1 else 0)) =
      (if x=y then 1 else 0) := by
  classical
  by_cases h : x=y
  · subst y
    simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro z _
    by_cases hx : x=z
    · subst z
      simp [Ne.symm h]
    · simp [hx]

theorem even_two_terms (b : Bool) :
    (if b then 0 else 1 : ℝ) = (1 + (if b then -1 else 1))/2 := by
  cases b <;> norm_num

theorem equal_pads (l r u v u' v' : Bool) :
    ((l == r) && !(xor u u') && !(xor v v')) =
    ((l == r) && (u == u') && (v == v')) := by decide +revert

/-- The identity matrix on 2^s words cannot be expressed with fewer than
2^s separated row/column products, even with arbitrary signed real factors. -/
theorem equality_terms (s N : ℕ) (A : Matrix (Fin s → Bool) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin s → Bool) ℝ)
    (hab : ∀ x y, ∑ i, A x i * B i y = if x=y then 1 else 0) : 2^s ≤ N := by
  have he : A*B = 1 := by ext x y; simpa [Matrix.mul_apply, Matrix.one_apply] using hab x y
  have h := (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width
  rw [he, Matrix.rank_one] at h
  simpa using h

theorem unary_slice_lower {I J : Type*} [Fintype I] [Fintype J]
    (s N : ℕ) (w : Fin N → ℝ)
    (L : Fin N → I → Bool → ℝ) (R : Fin N → J → Bool → ℝ)
    (ix : (Fin s → Bool) → I → Bool) (iy : (Fin s → Bool) → J → Bool)
    (he : ∀ x y, (∑ t, (w t * ∏ i, L t i (ix x i)) * ∏ j, R t j (iy y j)) =
        if x=y then 1 else 0) : 2^s ≤ N := by
  let A : Matrix (Fin s → Bool) (Fin N) ℝ := Matrix.of (fun x t => w t * ∏ i, L t i (ix x i))
  let B : Matrix (Fin N) (Fin s → Bool) ℝ := Matrix.of (fun t y => ∏ j, R t j (iy y j))
  exact equality_terms s N A B he

#print axioms measured_gap
#print axioms shell_parameters
#print axioms scale_covers
#print axioms eventual_fit
#print axioms least_works_and_le
#print axioms exponent_sublinear
#print axioms length_cost
#print axioms verified_sound
#print axioms correct_recovery
#print axioms verified_guesses
#print axioms free_pad_bits
#print axioms odd_other_pad
#print axioms two_pad_projection
#print axioms joint_count
#print axioms equality_expansion
#print axioms even_two_terms
#print axioms equal_pads
#print axioms equality_terms
#print axioms unary_slice_lower
end ScanSuperlogThreshold
