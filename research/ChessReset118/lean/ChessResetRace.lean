import ChessResetBlocks

/-!
Formal specification of the finite test performed externally by the move generator.
This proves the implication for any depth. It does not certify external execution.
Credit: @ipt01titus.
-/
namespace ChessResetRace
open OMA.S_wp_first_move_advantage_in_chess ChessResetBlocks

def EndOK (d : Color) (p : Position) := p.turn = d → ¬ Checkmate p

def Defend (S : Position → Prop) (p : Position) :=
  Stalemate p ∨ ∃ m, Legal p m ∧ Reset p m ∧ S (play p m)

/-- The defender always resets. Thus an attacker's quiet move is followed
by either a reset or a terminal position. -/
def Race (d : Color) : Nat → Position → Prop
  | 0 => EndOK d
  | n+1 => fun p => if p.turn = d then Defend (Race d n) p else
      ∀ m, Legal p m → Edge (Race d n) (Defend (Race d n)) p m

theorem defend_sound {d : Color} {S T : Position → Prop} {p : Position}
    (imp : ∀ q, S q → T q) (t : p.turn = d) (h : Defend S p) (n : Nat) :
    Block d T (n+1) p := by
  rw [Block,if_pos t]
  rcases h with stale | ⟨m,l,r,s⟩
  · exact ⟨fun _ mat => stale.1 mat.1,fun has => (stale.2 has).elim⟩
  · exact ⟨fun _ mat => mat.2 ⟨m,l⟩,fun _ => ⟨m,l,by rw [Edge,if_pos r]; exact imp _ s⟩⟩

theorem race_sound (d : Color) (n : Nat) (p : Position) :
    Race d n p → layers d (EndOK d) n p := by
  induction n generalizing p with
  | zero => exact id
  | succ n ih =>
    rw [Race,layers]
    intro h
    by_cases t : p.turn = d
    · rw [if_pos t] at h
      exact defend_sound ih t h 99
    rw [if_neg t] at h
    rw [Block,if_neg t]
    refine ⟨fun e => (t e).elim,fun _ m l => ?_⟩
    have e := h m l
    unfold Edge at e ⊢
    split at e <;> rename_i r
    · rw [if_pos r]; exact ih _ e
    · rw [if_neg r]
      have turn : (play p m).turn = d := by
        change p.turn.other = d
        revert t; cases p.turn <;> cases d <;> decide
      exact defend_sound ih turn e 98

open BlockCount.ChessKingsPersist BlockCount.ChessFacingBudget

theorem exact_strict (d : Color) : layers d (EndOK d) 118 initial.pos ↔ Safe d initial.pos := by
  refine at_start d _ (fun p v b => ?_)
  have dead := dead_of_material_le_two v ((material_le_budget p).trans b)
  exact fun _ mat => dead ⟨p,.refl,mat⟩

theorem sufficient (w : Race .white 118 initial.pos) (b : Race .black 118 initial.pos) :
    type_of% @OMA.S_wp_first_move_advantage_in_chess.main := by
  exact ChessClockRoot.exact_root.mpr
    ⟨(exact_strict .white).mp (race_sound _ _ _ w), (exact_strict .black).mp (race_sound _ _ _ b)⟩

#print axioms race_sound
#print axioms exact_strict
#print axioms sufficient
end ChessResetRace
