import ChessPawnRepairs
import ChessFrontierExact

namespace ChessRepairSearch
open OMA.S_wp_first_move_advantage_in_chess ChessPawnRepairs ChessRestart ChessBoundedSearch

def holds (c : Color) (u v : Opening) : Bool :=
  let g := cell u v
  ChessCompactSearch.search c (ChessFiniteHorizon.horizon g + 1) g

theorem holds_iff (c : Color) (u v : Opening) : holds c u v = true ↔ Safe c (cell u v) := by
  have l := legal u v
  have past := ChessIrreversible.past_next (ChessIrreversible.past_next ChessIrreversible.initial_past l.1) l.2
  exact (ChessCompactSearch.search_spec _ _ _ past).trans (exact_at c (cell u v)).symm

def repaired (f : File) : Bool := (List.finRange 20).all fun u =>
  holds .black u (d f) || (holds .white (s f) u && (List.finRange 20).any (holds .black u))

theorem target (f : File) (ok : repaired f = true) : type_of% @OMA.S_wp_first_move_advantage_in_chess.main := by
  apply root_of_repairedExceptions f
  intro u win
  have row := List.all_eq_true.mp ok u (List.mem_finRange u)
  rcases Bool.or_eq_true_iff.mp row with first | rest
  · exact ((@ChessOutcomeDuality.win_iff .black _).mp win ((holds_iff ..).mp first)).elim
  · obtain ⟨white,black⟩ := Bool.and_eq_true_iff.mp rest
    obtain ⟨v,_,hit⟩ := List.any_eq_true.mp black
    exact ⟨(holds_iff ..).mp white,v,(holds_iff ..).mp hit⟩

#print axioms target
end ChessRepairSearch
