import ChessKnightExchangeCheck
import ChessQueenEndgameSearch
namespace ChessKnightEndgameSearch
open OMA.S_wp_first_move_advantage_in_chess ChessBoundedSearch ChessPrunedSearch ChessBareKing
open ChessExecutable ChessCompactSearch ChessIrreversible
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def certificate (c : Color) (g : Game) := ChessQueenEndgameSearch.certificate c g ||
  ChessKnightExchangeCheck.prepared c g.pos

theorem certificate_sound {c : Color} {g : Game} (yes : certificate c g = true) :
    Guarantees c (nonloss c) g := by
  rcases Bool.or_eq_true_iff.mp yes with old | prepared
  · exact ChessQueenEndgameSearch.certificate_sound old
  · exact ChessDrawSearch.draw_nonloss (ChessKnightExchangeCheck.prepared_draw prepared)

def evaluate (c : Color) : ℕ → Game → Bool
  | 0, _ => true
  | 1, g => leaf c g
  | n+2, g =>
    if certificate c g then true
    else if 150 ≤ g.clock then leaf c g
    else if decide (Repeated 5 g) then leaf c g
    else if g.pos.turn = c then
      if fastClaim g then leaf c g
      else if someMove g.pos (fun m => evaluate c (n+1) (snapNext g m)) then true
      else if someMove g.pos (fun _ => true) then false else leaf c g
    else allMoves g.pos (fun m => evaluate c (n+1) (snapNext g m))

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

theorem evaluate_eq (c : Color) (n : ℕ) (g : Game) (hp : Past g) :
    evaluate c n g = solve c n g := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | n+2 =>
    by_cases cert : certificate c g = true
    · have h := necessary c (n+2) (certificate_sound cert)
      rw [evaluate, if_pos cert]
      exact ((solve_eq c (n+2) g).trans ((search_spec _ _ _ hp).mpr h)).symm
    · have children (m : Move) (hm : Legal g.pos m) :
          evaluate c (n+1) (snapNext g m) = solve c (n+1) (snapNext g m) :=
        evaluate_eq c _ _ (by rw [snapNext_eq]; exact next_past hp hm)
      rw [evaluate, if_neg cert, solve, some_agree children, all_agree children]

theorem exact_root : (type_of% @OMA.S_wp_first_move_advantage_in_chess.main) ↔
    (evaluate .white 21751 initial && evaluate .black 21751 initial) = true := by
  rw [evaluate_eq _ _ _ initial_past,evaluate_eq _ _ _ initial_past]
  exact ChessPrunedSearch.exact_root

#print axioms certificate_sound
#print axioms exact_root
end ChessKnightEndgameSearch
