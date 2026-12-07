import ChessPawnRepairs
import ChessClockRoot

namespace ChessDecisivePrefixes
open OMA.S_wp_first_move_advantage_in_chess ChessPawnRepairs ChessRestart

def WhiteWins (g : Game) := Guarantees .white (fun o => o = .whiteWins) g

/-- If perfect chess is decisive in either direction, then, for each possible
black opening double push, there is one pair of White moves for which *every*
legal second Black reply loses under full game rules. -/
theorem decisivePrefix (decisive : ¬ (type_of% @OMA.S_wp_first_move_advantage_in_chess.main)) (f : File) :
    ∃ i : Opening, ∃ m, Legal (cell i (d f)).pos m ∧
      ∀ r, Legal ((cell i (d f)).next m).pos r → WhiteWins (((cell i (d f)).next m).next r) := by
  classical
  have start : ∃ i : Opening, WhiteWins (cell i (d f)) := by
    by_contra! none
    exact decisive (root_of_repairedExceptions f (fun i hi => (none i hi).elim))
  obtain ⟨i,win⟩ := start
  cases win with
  | ended ending won =>
    subst_vars
    rcases ending with ⟨_,h⟩ | ⟨_,h,_⟩ <;> cases h
  | claim _ _ _ draw => cases draw
  | reply _ turn _ _ => exact (turn rfl).elim
  | move m _ _ legal win =>
    refine ⟨i,m,legal,?_⟩
    intro r hr
    cases win with
    | ended ending won =>
      subst_vars
      rcases ending with ⟨mate,_⟩ | ⟨_,h,_⟩
      · exact (mate.2 ⟨_,hr⟩).elim
      · cases h
    | claim _ _ _ draw => cases draw
    | move _ _ turn _ _ => cases turn
    | reply _ _ _ all => exact all r hr

/-- With a zeroed clock the same winning claim holds on the fresh board. -/
theorem decisiveFresh (decisive : ¬ (type_of% @OMA.S_wp_first_move_advantage_in_chess.main)) (f : File) :
    ∃ i : Opening, ∃ m, Legal (cell i (d f)).pos m ∧
      ∀ r, Legal ((cell i (d f)).next m).pos r →
        (((cell i (d f)).next m).next r).clock = 0 →
        WhiteWins ⟨(((cell i (d f)).next m).next r).pos,0,[]⟩ := by
  obtain ⟨i,m,leg,win⟩ := decisivePrefix decisive f
  refine ⟨i,m,leg,?_⟩
  intro r hr zero
  have ls := legal i (d f)
  have past := ChessIrreversible.past_next (ChessIrreversible.past_next (ChessIrreversible.past_next
      ChessIrreversible.initial_past ls.1) ls.2) leg
  apply (ChessOutcomeDuality.win_iff (c := .black)).mpr
  intro safe
  apply ((ChessOutcomeDuality.win_iff (c := .black)).mp (win r hr))
  exact (ChessClockRoot.after_reset past hr zero .black).mpr ((ChessClockRoot.fresh .black _ 0).mp safe)

#print axioms decisivePrefix
#print axioms decisiveFresh
end ChessDecisivePrefixes
