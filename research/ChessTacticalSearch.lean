import ChessIndexedClaimSearch

namespace ChessTacticalSearch
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessRepetitionClock
open ChessAnnouncedIndex ChessBoundedSearch
open ChessCompactSearch (moves mem_moves leaf)
open ChessClockFilteredSearch (five five_eq)

abbrev Certified (hit : Color → Position → Bool) := ∀ c (g : Game), hit c g.pos = true → Guarantees c (nonloss c) g

def search (hit : Color → Position → Bool) (c : Color) : Nat → Game → List Position → Bool
  | 0,_,_ => true
  | 1,g,_ => leaf c g
  | n+2,g,xs =>
    if hit c g.pos then true else
    let ms := moves g.pos
    if ms.isEmpty then !decide (InCheck g.pos.board g.pos.turn) || decide (g.pos.turn ≠ c)
    else if 150 ≤ g.clock then true
    else if five g then true
    else if g.pos.turn = c then canClaim g xs || ms.any (fun m => search hit c (n+1) (ChessCompactSearch.next g m) (update g xs m))
    else ms.all (fun m => search hit c (n+1) (ChessCompactSearch.next g m) (update g xs m))

theorem equivalent {hit} (cert : Certified hit) (c : Color) (n : Nat) (g : Game) (xs : List Position)
    (ok : Ready g) (idx : Valid g xs) : search hit c n g xs = ChessCompactSearch.search c n g := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | n+2 =>
    by_cases found : hit c g.pos = true
    · rw [search,if_pos found]
      exact ((ChessCompactSearch.search_spec c _ _ ok.1).mpr (necessary c _ (cert c g found))).symm
    · let f := fun m => search hit c (n+1) (ChessCompactSearch.next g m) (update g xs m)
      let h := fun m => ChessCompactSearch.search c (n+1) (ChessCompactSearch.next g m)
      have agree : ∀ m ∈ moves g.pos, f m = h m := fun m hm =>
        equivalent cert c (n+1) _ _ (compactReady ok ((mem_moves ..).mp hm)) (next_valid idx m)
      have ea : (moves g.pos).any f = (moves g.pos).any h := by
        apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true]
        exact exists_congr (fun m => and_congr_right (fun hm => by rw [agree m hm]))
      have eb : (moves g.pos).all f = (moves g.pos).all h := by
        apply Bool.eq_iff_iff.mpr; simp only [List.all_eq_true]
        exact forall_congr' (fun m => forall_congr' (fun hm => by rw [agree m hm]))
      rw [search,if_neg found,ChessCompactSearch.search]
      have cl : canClaim g xs = ChessCompactSearch.claim g (moves g.pos) :=
        Bool.eq_iff_iff.mpr ((claim_iff ok idx).trans (ChessCompactSearch.claim_spec g).symm)
      simp only [five_eq ok,cl, f, h] at *
      rw [ea,eb]

theorem exact_root {hit} (cert : Certified hit) : (type_of% @OMA.S_wp_first_move_advantage_in_chess.main) ↔
    (search hit .white 21751 initial [] && search hit .black 21751 initial []) = true := by
  have empty : Valid initial [] := by intro p; simp [member,ChessReachableHistory.visits,initial]
  rw [equivalent cert .white 21751 initial [] (fresh _) empty,equivalent cert .black 21751 initial [] (fresh _) empty]
  exact ChessCompactSearch.exact_root

/-- Try the mating move from Tal's Kf1 sideline whenever the indicated queen is in place. -/
def queenFinish (c : Color) (p : Position) : Bool :=
  if p.turn ≠ c || p.board (3,3) ≠ some ⟨c,.queen⟩ then false else
  let m : Move := ⟨(3,3),(3,0),none⟩
  let q := play p m
  decide (Legal p m) && decide (InCheck q.board q.turn) && (moves q).isEmpty

theorem queenCertified : Certified queenFinish := by
  intro c g hit
  unfold queenFinish at hit
  split at hit
  · contradiction
  · rename_i keep
    let m : Move := ⟨(3,3),(3,0),none⟩
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.isEmpty_iff] at hit
    obtain ⟨⟨legal,att⟩,no⟩ := hit
    have turn : g.pos.turn = c := by simpa using (show ¬ (g.pos.turn ≠ c) from fun h => keep (by simp [h]))
    have mat : Checkmate (g.next m).pos := ⟨att,fun ⟨a,l⟩ => by
      have mem := (mem_moves _ _).mpr l
      change a ∈ moves (play g.pos m) at mem
      rw [no] at mem; contradiction⟩
    by_cases ended : ∃ o, Ended g o
    · obtain ⟨o,fin⟩ := ended
      apply Guarantees.ended fin
      rcases fin with ⟨bad,_⟩ | ⟨_,rfl,_⟩
      · exact (bad.2 ⟨_,legal⟩).elim
      · cases c <;> simp [nonloss,winOf,Color.other]
    · apply Guarantees.move m (fun o ho => ended ⟨o,ho⟩) turn legal
      apply Guarantees.ended (.inl ⟨mat,rfl⟩)
      change nonloss c (winOf g.pos.turn.other.other)
      rw [turn]; cases c <;> simp [nonloss,Color.other,winOf]

#print axioms exact_root
#print axioms queenCertified
end ChessTacticalSearch
