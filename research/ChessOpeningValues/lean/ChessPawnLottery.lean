import ChessPawnPairValues
import Mathlib.Topology.Sion
import Mathlib.Analysis.Convex.StdSimplex

/-! Opening scores when Black chooses a pawn file and the length of its move is chosen by a fair coin. -/
namespace ChessPawnLottery
open ChessPawnScores ChessPairIndex
open scoped BigOperators
abbrev File := Fin 8
abbrev Weight := File → ℝ

def single (i : File) : Fin 20 := ⟨singleIndex i,by
  have h : ∀ a : File, singleIndex a < 20 := by decide +kernel
  exact h i⟩

/-- White starts by moving pawn i one square. The two summands are the possible replies on file j. -/
noncomputable def total (i j : File) : Nat :=
  points (slow i (single j)) + points (direct j (single i))

theorem transpose (i j : File) : 4 ≤ total i j + total j i := by
  have a := pairBound i (single j)
  have b := pairBound j (single i)
  unfold total
  omega

/-- At least one of the eight rows scores at least eight ordinary tournament points over the sixteen replies. -/
theorem oneOpening : ∃ i : File, 16 ≤ ∑ j : File, total i j := by
  by_contra! h
  have lt : (∑ i : File, ∑ j : File, total i j) < ∑ _i : File, (16 : Nat) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => h i)
  have ge : (∑ _i : File, ∑ _j : File, (4 : Nat)) ≤ ∑ i : File, ∑ j : File, (total i j + total j i) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => transpose i j
  simp_rw [Finset.sum_add_distrib] at ge
  rw [Finset.sum_comm (f := fun i j : File => total j i)] at ge
  simp at lt ge
  omega

/-- Center and scale the expected score to zero at a draw. -/
noncomputable def advantage (i j : File) : ℝ := (total i j : ℝ) - 2
noncomputable def payoff (black white : Weight) : ℝ :=
  ∑ i : File, ∑ j : File, white i * black j * advantage i j

private theorem diagonal (x : Weight) (hx : x ∈ stdSimplex ℝ File) : 0 ≤ payoff x x := by
  have nonneg : 0 ≤ ∑ i : File, ∑ j : File, (x i * x j * advantage i j + x j * x i * advantage j i) := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    have bound : (4 : ℝ) ≤ (total i j : ℝ) + (total j i : ℝ) := by exact_mod_cast transpose i j
    have ge : 0 ≤ advantage i j + advantage j i := by unfold advantage; linarith
    nlinarith only [mul_nonneg (mul_nonneg (hx.1 i) (hx.1 j)) ge]
  simp_rw [Finset.sum_add_distrib] at nonneg
  rw [Finset.sum_comm (f := fun i j : File => x j * x i * advantage j i)] at nonneg
  unfold payoff
  linarith

noncomputable def blackLinear (w : Weight) : Weight →ₗ[ℝ] ℝ where
  toFun b := payoff b w
  map_add' x y := by simp [payoff, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' t x := by
    simp only [payoff, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp_rw [show ∀ i j : File, w i * (t * x j) * advantage i j = t * (w i * x j * advantage i j) by intros; ring]
    simp_rw [← Finset.mul_sum]

noncomputable def whiteLinear (b : Weight) : Weight →ₗ[ℝ] ℝ where
  toFun w := payoff b w
  map_add' x y := by simp [payoff, add_mul, Finset.sum_add_distrib]
  map_smul' t x := by
    simp only [payoff, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp_rw [show ∀ i j : File, t * x i * b j * advantage i j = t * (x i * b j * advantage i j) by intros; ring]
    simp_rw [← Finset.mul_sum]

/-- A single distribution on White's first pawn file works against every independently selected Black file distribution. -/
theorem universalLottery : ∃ white ∈ stdSimplex ℝ File,
    ∀ black ∈ stdSimplex ℝ File, 0 ≤ payoff black white := by
  let S := stdSimplex ℝ File
  have ne : S.Nonempty := ⟨_,single_mem_stdSimplex ℝ (0 : File)⟩
  have co : Convex ℝ S := convex_stdSimplex ℝ File
  have compact : IsCompact S := isCompact_stdSimplex ℝ File
  obtain ⟨a,ha,b,hb,saddle⟩ := Sion.exists_isSaddlePointOn (f := payoff) ne co compact
    (fun w _ => (show Continuous (fun x => payoff x w) by unfold payoff; fun_prop).continuousOn.lowerSemicontinuousOn)
    (fun w _ => ((blackLinear w).convexOn co).quasiconvexOn)
    co ne compact
    (fun x _ => (show Continuous (payoff x) by unfold payoff; fun_prop).continuousOn.upperSemicontinuousOn)
    (fun x _ => ((whiteLinear x).concaveOn co).quasiconcaveOn)
  exact ⟨b,hb,fun x hx => (diagonal a ha).trans (saddle x hx a ha)⟩

#print axioms transpose
#print axioms oneOpening
#print axioms universalLottery
end ChessPawnLottery
