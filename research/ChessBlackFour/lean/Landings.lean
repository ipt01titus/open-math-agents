import Initial

/-! A clock which charges White only for moves ending in Black's half.
An invariant indexed by this clock can handle arbitrarily many intervening
moves. The official draw rules and the complete histories are retained. -/
namespace BlackFour
open OMA.S_wp_first_move_advantage_in_chess OMA.R_wp_first_move_advantage_in_chess_R2
open ChessBoundedSearch ChessExecutable ChessMoveDecisions

def spend (r : Nat) (m : Move) := if 4 ≤ m.dst.2.val then r-1 else r

/-- At zero we still test the position for mate. Black can always
make one more legal move if this last position is ongoing. -/
def Landings (r : Nat) : Prop :=
  ∃ S : Nat → Game → Prop, S r initial ∧
    ∀ n g, S n g →
      (Checkmate g.pos → g.pos.turn ≠ .black) ∧
      ((∀ o, ¬ Ended g o) →
        if g.pos.turn = .black then CanClaimDraw g ∨ ∃ m, Legal g.pos m ∧ S n (g.next m)
        else 0 < n → ∀ m, Legal g.pos m → S (spend n m) (g.next m))

theorem necessary_landings (h : H2) (r : Nat) : Landings r := by
  refine ⟨fun _ => Guarantees .black (nonloss .black),BlackH2.sufficient h,?_⟩
  intro n g win
  have safe := (show Checkmate g.pos → g.pos.turn ≠ .black from by
    have short := necessary _ 1 win
    rw [Held] at short
    exact short.1)
  refine ⟨safe,?_⟩
  intro live
  cases win with
  | ended e _ => exact (live _ e).elim
  | claim _ t c _ => rw [if_pos t]; exact .inl c
  | move m _ t l w => rw [if_pos t]; exact .inr ⟨m,l,w⟩
  | reply _ t _ w => rw [if_neg t]; exact fun _ => w

private theorem first_outside : ∀ m, Legal initial.pos m → m.dst.2.val < 4 :=
  by decide +kernel

/-- The first White move cannot cost a landing. Thereafter at most
one landing can be charged per two plies. -/
theorem to_region {r : Nat} (posRoot : 0 < r) (h : Landings r) : Region (2*r+3) := by
  obtain ⟨S,root,step⟩ := h
  let fits (k n : Nat) (g : Game) :=
    k ≤ 2*n + (if g.pos.turn = .black then 2 else 1) ∨ (g = initial ∧ 0 < n ∧ k ≤ 2*n+3)
  refine ⟨fun k g => k = 0 ∨ ∃ n, S n g ∧ fits k n g,
    .inr ⟨r,root,.inr ⟨rfl,posRoot,le_rfl⟩⟩,?_⟩
  intro k g mem
  rcases mem with impossible | ⟨n,here,size⟩
  · contradiction
  obtain ⟨safe,next⟩ := step n g here
  refine ⟨safe,?_⟩
  intro live
  specialize next live
  unfold fits at size
  by_cases t : g.pos.turn = .black
  · rw [if_pos t] at size next ⊢
    rcases next with claim|⟨m,l,s⟩
    · exact .inl claim
    have swap : (g.next m).pos.turn = .white := congrArg Color.other t
    refine .inr ⟨m,l,.inr ⟨n,s,.inl ?_⟩⟩
    rw [swap,if_neg (by decide : Color.white ≠ .black)]
    rcases size with bound|⟨eq,_⟩
    · omega
    · subst g; contradiction
  rw [if_neg t] at size next ⊢
  intro m l
  by_cases zero : k = 0
  · exact .inl zero
  have turn : g.pos.turn = .white := FirstCapture.opposite t
  have swap : (g.next m).pos.turn = .black := congrArg Color.other turn
  by_cases pos : 0 < n
  · refine .inr ⟨_,next pos m l,.inl ?_⟩
    rw [if_pos swap]
    unfold spend
    rcases size with bound|⟨eq,_,bound⟩
    · split <;> omega
    · subst g
      rw [if_neg (Nat.not_le.mpr (first_outside m l))]
      omega
  · rcases size with bound|⟨_,bad,_⟩ <;> omega

theorem exact_landings : H2 ↔ Landings 5899 :=
  ⟨fun h => necessary_landings h _,fun h => original.mp (to_region (by decide) h)⟩

theorem four_bridge (h : Landings 4) : Region 11 := to_region (by decide) h

#print axioms exact_landings
#print axioms four_bridge
end BlackFour
