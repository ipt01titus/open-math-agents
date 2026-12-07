import Mathlib

/-! Finite search budgets, residual languages, canonical pin transcripts and
the planted equality restriction. The complexity-class separation is open. -/
namespace ScanWitnessBudget

theorem stageWork (b : ℕ) :
    (∑ l ∈ Finset.range (b+1), 2^l * 2^(b-l)) = (b+1)*2^b := by
  calc
    _ = ∑ _l ∈ Finset.range (b+1), 2^b := by
      apply Finset.sum_congr rfl
      intro l hl
      have h : l ≤ b := by simpa using hl
      rw [← pow_add, show l + (b-l) = b by omega]
    _ = _ := by simp

theorem withinBudget (l e b : ℕ) : l+e ≤ b ↔ l ≤ b ∧ e ≤ b-l := by omega

def Hit {X W : Type*} (run : (l : ℕ) → (Fin l → Bool) → X → ℕ → Option W)
    (valid : X → W → Prop) (b : ℕ) (x : X) : Prop :=
  ∃ (l : ℕ) (_ : l ≤ b) (p : Fin l → Bool) (w : W),
    run l p x (2^(b-l)) = some w ∧ valid x w

theorem hit_sound {X W : Type*} {run valid b} {x : X} (hit : @Hit X W run valid b x) :
    ∃ w, valid x w := by
  obtain ⟨_,_,_,w,_,hw⟩ := hit
  exact ⟨w,hw⟩

theorem hit_mono {X W : Type*} {run valid b c} {x : X}
    (stable : ∀ l p y s t w, s ≤ t → run l p y s = some w → run l p y t = some w)
    (bc : b ≤ c) (hit : @Hit X W run valid b x) : Hit run valid c x := by
  obtain ⟨l,hl,p,w,hw,hv⟩ := hit
  refine ⟨l, hl.trans bc, p, w, stable l p x _ _ w ?_ hw, hv⟩
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem hard_beyond {X : Type*} (yes : X → Prop) (size unit cost : X → ℕ)
    (hu : ∀ x, 1 ≤ unit x) (cap : ∀ x, yes x → cost x ≤ 2*size x+2)
    (miss : ∀ c, ∃ x, yes x ∧ c*unit x < cost x) (c n : ℕ) :
    ∃ x, yes x ∧ n ≤ size x ∧ c*unit x < cost x := by
  let k := max c (2*n+2)
  obtain ⟨x,hx,hm⟩ := miss k
  have hk : k ≤ k*unit x := by simpa using Nat.mul_le_mul_left k (hu x)
  have hn : 2*n+2 ≤ k := le_max_right .. 
  have hs := cap x hx
  refine ⟨x,hx,by omega,lt_of_le_of_lt ?_ hm⟩
  exact Nat.mul_le_mul_right _ (le_max_left ..)

theorem residual_preimage {X : Type*} (yes easy : X → Prop) [DecidablePred easy]
    (sound : ∀ x, easy x → yes x) (y : X) (hy : yes y ∧ ¬easy y) (x : X) :
    yes x ↔ (fun z => yes z ∧ ¬easy z) (if easy x then y else x) := by
  by_cases hx : easy x
  · simp only [if_pos hx]
    exact ⟨fun _ => hy, fun _ => sound x hx⟩
  · simp [hx]

/-- Record the zero-completion query at each coordinate. -/
def transcript (ask : List Bool → Bool) : ℕ → List Bool → List (List Bool)
  | 0, _ => []
  | n+1, p => (p ++ [false]) :: transcript ask n (p ++ [!(ask (p ++ [false]))])

theorem transcript_canonical (a b : List Bool → Bool) (n : ℕ) (p : List Bool)
    (correct : ∀ q, p.length < q.length → q.length ≤ p.length+n → a q = b q) :
    transcript a n p = transcript b n p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have h := correct (p ++ [false]) (by simp) (by simp)
    simp only [transcript, h, List.cons.injEq, true_and]
    apply ih
    intro q hlo hhi
    apply correct q <;> simp at hlo hhi ⊢ <;> omega

def planted {S : Type*} (s z x y : S) (u v : Bool) : Prop :=
  z=s ∧ x=y ∧ u=false ∧ v=false

instance {S : Type*} [DecidableEq S] (s z x y : S) (u v : Bool) :
    Decidable (planted s z x y u v) := by unfold planted; infer_instance

theorem planted_witness {S : Type*} (s a : S) : planted s s a a false false :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem planted_disjoint {S : Type*} {s r z x y : S} {u v : Bool}
    (hne : s ≠ r) (hs : planted s z x y u v) (hr : planted r z x y u v) : False :=
  hne (hs.1.symm.trans hr.1)

theorem planted_rank (k t : ℕ) (s : Fin k → Bool)
    (A : Matrix (Fin k → Bool) (Fin t) ℝ) (B : Matrix (Fin t) (Fin k → Bool) ℝ)
    (factorization : ∀ x y, ∑ i, A x i * B i y =
      if planted s s x y false false then 1 else 0) : 2^k ≤ t := by
  have he : A*B = 1 := by
    ext x y
    simpa [Matrix.mul_apply, Matrix.one_apply, planted] using factorization x y
  have h := (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width
  rw [he, Matrix.rank_one] at h
  simpa using h

/-- A period of at most seven cannot realize the planted 1011 example. -/
theorem short_period_excluded (p : ℕ) (hp : 1 ≤ p) (hq : p ≤ 7) (f : ℕ → Bool)
    (a : f (0%p) = true) (b : f (1%p) = false) (u : f (12%p) = false)
    (v : f (13%p) = false) (c : f (2%p) = true) (d : f (3%p) = true)
    (h : ∀ i < 4, f ((4+i)%p) = f ((8+i)%p)) : False := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  interval_cases p <;> norm_num at * <;> grind

#print axioms short_period_excluded
#print axioms stageWork
#print axioms withinBudget
#print axioms hit_sound
#print axioms hit_mono
#print axioms hard_beyond
#print axioms residual_preimage
#print axioms transcript_canonical
#print axioms planted_witness
#print axioms planted_disjoint
#print axioms planted_rank
end ScanWitnessBudget
