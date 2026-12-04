import ChessQueenExchangeCheck
namespace ChessKnightExchangeCheck
open OMA.S_wp_first_move_advantage_in_chess ChessCompactSearch ChessBishopRetro
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def responses (c : Color) (p : Position) :=
  !(moves p).isEmpty && (moves p).all (fun m => ChessQueenExchangeCheck.prepared c (play p m))

theorem responses_sound {c : Color} {g : Game} (turn : g.pos.turn ≠ c) (yes : responses c g.pos = true) :
    ForcesDraw c g := by
  obtain ⟨nonempty,every⟩ := Bool.and_eq_true_iff.mp yes
  have someMove : ∃ m, Legal g.pos m := by
    cases eq : moves g.pos with
    | nil => simp [eq] at nonempty
    | cons m _ => exact ⟨m,(mem_moves _ _).mp (by simp [eq])⟩
  apply opponent_predecessor turn (fun mate => mate.2 someMove)
  exact fun m hm => ChessQueenExchangeCheck.prepared_draw
    (List.all_eq_true.mp every m ((mem_moves _ _).mpr hm))

def capturesKnight (p : Position) (m : Move) : Bool :=
  decide (p.board m.src = some ⟨p.turn,.knight⟩ ∧ p.board m.dst = some ⟨p.turn.other,.knight⟩)

def prepared (c : Color) (p : Position) := decide (p.turn = c) &&
  (moves p).any (fun m => capturesKnight p m && responses c (play p m))

theorem prepared_draw {c : Color} {g : Game} (yes : prepared c g.pos = true) : ForcesDraw c g := by
  obtain ⟨turn,choose⟩ := Bool.and_eq_true_iff.mp yes
  have own := of_decide_eq_true turn
  obtain ⟨m,mem,good⟩ := List.any_eq_true.mp choose
  apply own_predecessor own ((mem_moves _ _).mp mem)
  apply responses_sound
  · change g.pos.turn.other ≠ c
    rw [own]
    cases c <;> decide
  · exact (Bool.and_eq_true_iff.mp good).2

#print axioms responses_sound
#print axioms prepared_draw
end ChessKnightExchangeCheck
