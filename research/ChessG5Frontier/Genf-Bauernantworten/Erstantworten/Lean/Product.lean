import Rows

/-! A bound on the number of simultaneous winning Black response tables.
    A table chooses the first Black reply, with no constraint thereafter. -/
namespace ChessReplyRows
open OMA.S_wp_first_move_advantage_in_chess ChessClockRows ChessDualValue ChessRestart
open scoped Classical

set_option maxHeartbeats 36000000
set_option maxRecDepth 25000

abbrev Winners := (i : Start) → {j : Start // good i j}

theorem nonempty : Nonempty Winners ↔ BlackWins initial := by
  rw [allBeaten]
  constructor
  · rintro ⟨book⟩ u l
    obtain ⟨i,rfl⟩ := (allFirst u).mp l
    exact (beatenIff _).mpr ⟨reply (book i).1,(allSecond i _).mpr ⟨_,rfl⟩,(book i).2⟩
  · intro h
    have row (i : Start) : ∃ j, good i j := by
      obtain ⟨v,l,w⟩ := (beatenIff _).mp (h _ (firstLegal i))
      obtain ⟨j,rfl⟩ := (allSecond i v).mp l
      exact ⟨j,w⟩
    exact ⟨fun i => ⟨Classical.choose (row i),Classical.choose_spec (row i)⟩⟩

theorem cardWinners : Fintype.card Winners = ∏ i : Start, winsIn i := by
  rw [Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.card_subtype (good i),Finset.card_filter]
  rfl

/-- A discrete supporting line, exact at twelve and thirteen.
    It avoids real logarithms or any approximation to AM-GM. -/
private theorem singleBound (x : Nat) (h : x ≤ 20) :
    x * 13^12 * 12^x ≤ 12^13 * 13^x := by
  have q : ∀ j : Fin 21, j.val * 13^12 * 12^j.val ≤ 12^13 * 13^j.val := by decide +kernel
  exact q ⟨x,by omega⟩

theorem productBound (b : Near → Nat) (rows : ∀ i, b i ≤ 20)
    (total : (∑ i, b i) ≤ 144) : (∏ i, b i) ≤ 12^12 := by
  have h : (∏ i, (b i * 13^12 * 12^(b i))) ≤ ∏ i, (12^13 * 13^(b i)) :=
    Finset.prod_le_prod' fun i _ => singleBound (b i) (rows i)
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,
      Finset.prod_pow_eq_pow_sum,Finset.prod_mul_distrib,Finset.prod_const,
      Finset.prod_pow_eq_pow_sum,Finset.card_univ,counts.1] at h
  let s := ∑ i, b i
  let p := ∏ i, b i
  have base : p * 13^144 * 12^s ≤ 12^156 * 13^s := by
    rw [← pow_mul,← pow_mul] at h
    exact h
  have k : s + (144 - s) = 144 := by unfold s; omega
  have final : p * 13^144 * 12^144 ≤ 12^156 * 13^144 := calc
    _ = p * 13^144 * 12^s * 12^(144-s) := by
        rw [Nat.mul_assoc (p * _),← pow_add,k]
    _ ≤ 12^156 * 13^s * 13^(144-s) :=
        Nat.mul_le_mul base (Nat.pow_le_pow_left (by decide : 12 ≤ 13) _)
    _ = _ := by rw [Nat.mul_assoc,← pow_add,k]
  have hh : p * 13^144 * 12^144 ≤ 12^12 * 13^144 * 12^144 := by
    rw [Nat.mul_right_comm (12^12) _ _,← pow_add]
    exact final
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_right hh (by decide)) (by decide)

theorem bound : Fintype.card Winners ≤ 12^12 * 20^8 := by
  rw [cardWinners,Fintype.prod_sum_type]
  apply Nat.mul_le_mul (productBound _ (fun _ => perRow _) upper)
  calc
    _ ≤ ∏ _i : Fin 8, (20 : Nat) := Finset.prod_le_prod' fun i _ => perRow _
    _ = 20^8 := by rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem tables : Fintype.card (Start → Start) = 20^20 := by
  rw [Fintype.card_fun,counts.2]

theorem fraction : 244140625 * Fintype.card Winners ≤
    531441 * Fintype.card (Start → Start) := by
  rw [tables]
  exact (Nat.mul_le_mul_left _ bound).trans (by decide)

/-- Restrict the test to single White pushes and sixteen Black pawn replies. -/
def pcol (f : Fin 8) (d : Bool) : Start :=
  if d then .inr f else .inl (.inl f)

noncomputable def pawnLosses (i : Fin 8) :=
  ∑ f : Fin 8, (mark (.inl (.inl i)) (pcol f false) + mark (.inl (.inl i)) (pcol f true))

theorem pawnSum : (∑ i, pawnLosses i) ≤ 64 := by
  have cap : (∑ f : Fin 8, ∑ i : Fin 8,
      (mark (.inl (.inl i)) (.inr f) + mark (.inl (.inl f)) (.inl (.inl i)))) ≤ 64 := by
    calc
      _ ≤ ∑ _f : Fin 8, ∑ _i : Fin 8, (1 : Nat) :=
        Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun i _ => pairCap f (.inl i)
      _ = 64 := by simp
  simp only [Finset.sum_add_distrib] at cap
  rw [Finset.sum_comm] at cap
  simp only [pawnLosses,pcol,if_true,Bool.false_eq_true,if_false,Finset.sum_add_distrib]
  rw [Nat.add_comm]
  exact cap

theorem eight : ∃ i : Fin 8, pawnLosses i ≤ 8 := by
  have h : (∑ i, pawnLosses i) ≤ ∑ _i : Fin 8, (8 : Nat) := by simpa using pawnSum
  obtain ⟨i,_,le⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty h
  exact ⟨i,le⟩

#print axioms nonempty
#print axioms cardWinners
#print axioms productBound
#print axioms bound
#print axioms tables
#print axioms fraction
#print axioms pawnSum
#print axioms eight
end ChessReplyRows
