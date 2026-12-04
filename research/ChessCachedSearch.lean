import ChessFacingRoot
import ChessHistoryDominance

/-! A verified position cache for both of the independent root searches.
A cache entry only needs a proof with a zero halfmove clock and empty history. -/
namespace ChessCachedSearch
open OMA.S_wp_first_move_advantage_in_chess ChessBoundedSearch ChessPrunedSearch
open ChessExecutable ChessCompactSearch ChessIrreversible
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

structure Cache where
  hit : Color → Position → Bool
  sound : ∀ c p, hit c p = true →
    Guarantees c (nonloss c) (ChessHistoryDominance.fresh p)

def evaluate (cache : Cache) (c : Color) : ℕ → Game → Bool
  | 0, _ => true
  | 1, g => leaf c g
  | n+2, g =>
    if cache.hit c g.pos || ChessPawnRoomEndgameSearch.certificate c g then true
    else if 150 ≤ g.clock then leaf c g
    else if decide (Repeated 5 g) then leaf c g
    else if g.pos.turn = c then
      if fastClaim g then leaf c g
      else if someMove g.pos (fun m => evaluate cache c (n+1) (snapNext g m)) then true
      else if someMove g.pos (fun _ => true) then false else leaf c g
    else allMoves g.pos (fun m => evaluate cache c (n+1) (snapNext g m))

private theorem some_agree {p : Position} {f k : Move → Bool}
    (eq : ∀ m, Legal p m → f m = k m) : someMove p f = someMove p k := by
  apply Bool.eq_iff_iff.mpr
  simp only [some_spec,List.any_eq_true,mem_moves]
  exact exists_congr (fun m => and_congr_right (fun hm => by rw [eq m hm]))

private theorem all_agree {p : Position} {f k : Move → Bool}
    (eq : ∀ m, Legal p m → f m = k m) : allMoves p f = allMoves p k := by
  apply Bool.eq_iff_iff.mpr
  simp only [all_spec,List.all_eq_true,mem_moves]
  exact forall_congr' (fun m => forall_congr' (fun hm => by rw [eq m hm]))

theorem evaluate_eq (cache : Cache) (c : Color) (n : ℕ) (g : Game) (hp : Past g) :
    evaluate cache c n g = solve c n g := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | n+2 =>
    by_cases cert : (cache.hit c g.pos || ChessPawnRoomEndgameSearch.certificate c g) = true
    · have good : Guarantees c (nonloss c) g := by
        rcases Bool.or_eq_true_iff.mp cert with cached | old
        · exact (ChessHistoryDominance.dominates_fresh g).nonloss c (cache.sound c g.pos cached)
        · exact ChessPawnRoomEndgameSearch.certificate_sound old
      have h := necessary c (n+2) good
      rw [evaluate, if_pos cert]
      exact ((solve_eq c (n+2) g).trans ((search_spec _ _ _ hp).mpr h)).symm
    · have children (m : Move) (hm : Legal g.pos m) :
          evaluate cache c (n+1) (snapNext g m) = solve c (n+1) (snapNext g m) :=
        evaluate_eq cache c _ _ (by rw [snapNext_eq]; exact next_past hp hm)
      rw [evaluate, if_neg cert, solve, some_agree children, all_agree children]

theorem exact_root (cache : Cache) : (type_of% @OMA.S_wp_first_move_advantage_in_chess.main) ↔
    (evaluate cache .white 11801 initial && evaluate cache .black 11800 initial) = true := by
  rw [evaluate_eq _ _ _ _ initial_past,evaluate_eq _ _ _ _ initial_past]
  rw [ChessFacingRoot.exact_search, ChessPawnRoomEndgameSearch.evaluate_eq _ _ _ initial_past,
    ChessPawnRoomEndgameSearch.evaluate_eq _ _ _ initial_past]

#print axioms evaluate_eq
#print axioms exact_root
end ChessCachedSearch
