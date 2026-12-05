import ChessAnnouncedIndex

namespace ChessIndexedClaimSearch
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessRepetitionClock
open ChessCompactSearch (moves mem_moves leaf)
open ChessAnnouncedIndex
open ChessClockFilteredSearch (five five_eq)

def search (c : Color) : Nat → Game → List Position → Bool
  | 0,_,_ => true
  | 1,g,_ => leaf c g
  | n+2,g,xs =>
    let ms := moves g.pos
    if ms.isEmpty then !decide (InCheck g.pos.board g.pos.turn) || decide (g.pos.turn ≠ c)
    else if 150 ≤ g.clock then true
    else if five g then true
    else if g.pos.turn = c then canClaim g xs || ms.any (fun m => search c (n+1) (ChessCompactSearch.next g m) (update g xs m))
    else ms.all (fun m => search c (n+1) (ChessCompactSearch.next g m) (update g xs m))

theorem equivalent (c : Color) (n : Nat) (g : Game) (xs : List Position) (ok : Ready g) (idx : Valid g xs) :
    search c n g xs = ChessCompactSearch.search c n g := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | n+2 =>
    let f := fun m => search c (n+1) (ChessCompactSearch.next g m) (update g xs m)
    let h := fun m => ChessCompactSearch.search c (n+1) (ChessCompactSearch.next g m)
    have agree : ∀ m ∈ moves g.pos, f m = h m := fun m hm =>
      equivalent c (n+1) _ _ (compactReady ok ((mem_moves ..).mp hm)) (next_valid idx m)
    have ea : (moves g.pos).any f = (moves g.pos).any h := by
      apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true]
      exact exists_congr (fun m => and_congr_right (fun hm => by rw [agree m hm]))
    have eb : (moves g.pos).all f = (moves g.pos).all h := by
      apply Bool.eq_iff_iff.mpr; simp only [List.all_eq_true]
      exact forall_congr' (fun m => forall_congr' (fun hm => by rw [agree m hm]))
    rw [search, ChessCompactSearch.search]
    have cl : canClaim g xs = ChessCompactSearch.claim g (moves g.pos) :=
      Bool.eq_iff_iff.mpr ((claim_iff ok idx).trans (ChessCompactSearch.claim_spec g).symm)
    simp only [five_eq ok,cl, f, h] at *
    rw [ea,eb]

theorem exact_root : (type_of% @OMA.S_wp_first_move_advantage_in_chess.main) ↔
    (search .white 21751 initial [] && search .black 21751 initial []) = true := by
  have empty : Valid initial [] := by intro p; simp [member,ChessReachableHistory.visits,initial]
  rw [equivalent .white 21751 initial [] (fresh _) empty,equivalent .black 21751 initial [] (fresh _) empty]
  exact ChessCompactSearch.exact_root

#print axioms equivalent
#print axioms exact_root
end ChessIndexedClaimSearch
