import Product

/-! A lower bound on the number of White nonlosses, conditional on
    how many first moves do not lose. All cardinalities refer to legal pairs. -/
namespace ChessReplyRows
open OMA.S_wp_first_move_advantage_in_chess ChessClockRows ChessDualValue ChessRestart
open ChessReturnTempo ChessRankSwap ChessCastleTrade
open scoped Classical

set_option maxHeartbeats 45000000
set_option maxRecDepth 25000

abbrev s (f : Fin 8) : Start := .inl (.inl f)
abbrev d (f : Fin 8) : Start := .inr f
abbrev n (k : Fin 4) : Start := .inl (.inr k)

def holds (i : Start) := ∀ j : Start, ¬ good i j

theorem holdsIff (i : Start) : holds i ↔ Safe .white (initial.next (step i)) := by
  have distinct : ChessSingleVisits.distinctEarlier (initial.next (step i)) := by
    simp [ChessSingleVisits.distinctEarlier,Game.next,initial]
  have link : Safe .white (initial.next (step i)) ↔ ¬ Beaten (step i) :=
    ChessSingleVisits.outcome _ _ (ChessSingleVisits.of_distinct _ distinct)
  rw [link,beatenIff]
  constructor
  · rintro h ⟨v,l,w⟩
    obtain ⟨j,rfl⟩ := (allSecond i v).mp l
    exact h j w
  · exact fun h j w => h ⟨reply j,(allSecond i _).mpr ⟨j,rfl⟩,w⟩

theorem pairD (i j : Fin 8) : mark (s j) (d i) + mark (d i) (d j) ≤ 1 := by
  have ex : good (s j) (d i) → ¬ good (d i) (d j) := by
    intro h
    have w : BlackWins (slow j (step (d i))) := h
    have k := conflict (reject j (firstLegal (d i)) w)
    simpa only [good,game,line,reply,d,step,mv2,fast] using k
  unfold mark
  split <;> split <;> first | decide | exact (ex (by assumption) (by assumption)).elim

noncomputable def triple (f g : Fin 8) :=
  mark (s f) (s g) + mark (s g) (d f) + mark (d f) (d g)

noncomputable def flag (P : Prop) : Nat := if P then 1 else 0
noncomputable def bonus (f : Fin 8) := flag (holds (s f) ∨ holds (d f))

theorem singleZero {i : Start} (h : holds i) (j : Start) : mark i j = 0 :=
  if_neg (h j)

theorem tripleCap (f g : Fin 8) : triple f g + bonus f ≤ 2 := by
  have a : mark (s g) (d f) + mark (s f) (s g) ≤ 1 := pairCap f (.inl g)
  have b := pairD f g
  have t := atMostOne (d f) (d g)
  unfold triple bonus flag
  split
  · next h =>
      rcases h with h|h
      · rw [singleZero h]; omega
      · rw [singleZero h]; omega
  · omega

theorem freeCap (i : Start) (j : Near) : mark i (.inl j) + flag (holds i) ≤ 1 := by
  unfold flag
  split
  · next h => rw [singleZero h]
  · exact atMostOne _ _

noncomputable def gains : Nat :=
  8 * (∑ f : Fin 8, bonus f) + 12 * (∑ f : Fin 8, flag (holds (d f))) +
  12 * (∑ k : Fin 4, flag (holds (n k)))

noncomputable def whiteCount := ∑ i : Start, ∑ j : Start, if Safe .white (game i j) then 1 else (0 : Nat)

theorem countTotal : whiteCount + (∑ i : Start, winsIn i) = 400 := by
  have point (i j : Start) :
      (if Safe .white (game i j) then 1 else (0 : Nat)) + mark i j = 1 := by
    unfold mark good
    by_cases h : BlackWins (game i j)
    · rw [if_pos h,if_neg (fun s => (safeIff _).mp s h)]
    · rw [if_neg h,if_pos ((safeIff _).mpr h)]
  unfold whiteCount winsIn
  simp_rw [← Finset.sum_add_distrib,point]
  simp [counts.2]

theorem boundTotal : (∑ i : Start, winsIn i) + gains ≤ 304 := by
  have a : (∑ f : Fin 8, ∑ g : Fin 8, (triple f g + bonus f)) ≤ 128 := by
    calc
      _ ≤ ∑ _f : Fin 8, ∑ _g : Fin 8, (2 : Nat) :=
        Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun g _ => tripleCap f g
      _ = 128 := by simp
  have b : (∑ f : Fin 8, ∑ k : Fin 4, (mark (n k) (d f) + mark (s f) (Sum.inl (.inr k)))) ≤ 32 := by
    calc
      _ ≤ ∑ _f : Fin 8, ∑ _k : Fin 4, (1 : Nat) :=
        Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun k _ => pairCap f (.inr k)
      _ = 32 := by simp
  have c : (∑ f : Fin 8, ∑ j : Near, (mark (d f) (.inl j) + flag (holds (d f)))) ≤ 96 := by
    calc
      _ ≤ ∑ _f : Fin 8, ∑ _j : Near, (1 : Nat) :=
        Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun j _ => freeCap (d f) j
      _ = 96 := by simp [counts.1]
  have e : (∑ k : Fin 4, ∑ j : Near, (mark (n k) (.inl j) + flag (holds (n k)))) ≤ 48 := by
    calc
      _ ≤ ∑ _k : Fin 4, ∑ _j : Near, (1 : Nat) :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => freeCap (n k) j
      _ = 48 := by simp [counts.1]
  simp only [triple,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    counts.1,nsmul_eq_mul,← Finset.mul_sum] at a b c e
  rw [Finset.sum_comm (f := fun f g => mark (s g) (d f))] at a
  rw [Finset.sum_comm (f := fun f k => mark (n k) (d f))] at b
  unfold gains winsIn
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type (fun i : Near => ∑ j : Start, mark (.inl i) j)]
  simp_rw [Fintype.sum_sum_type (fun j : Start => mark _ j)]
  simp_rw [Fintype.sum_sum_type (fun j : Near => mark (.inl (.inl _)) (.inl j))]
  simp only [Finset.sum_add_distrib]
  unfold s d n at *
  omega

theorem improved : 96 + gains ≤ whiteCount := by
  have a := countTotal
  have b := boundTotal
  omega

#print axioms holdsIff
#print axioms countTotal
#print axioms tripleCap
#print axioms boundTotal
#print axioms improved
end ChessReplyRows
