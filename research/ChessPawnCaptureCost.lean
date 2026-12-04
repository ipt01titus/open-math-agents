import ChessResourceBudget
import ChessKingsPersist

/-! A diagonal pawn move spends both a pawn step and one unit of material.
Removing an opposing pawn also forfeits its remaining distance to promotion.
The en-passant argument uses the game invariant for the actual victim. -/
namespace ChessPawnCaptureCost
open OMA.S_wp_first_move_advantage_in_chess ChessPawnHistory ChessCaptureHistory
open ChessResourceBudget ChessKingsPersist Finset

private theorem as_pawn {p : Position} {m : Move} (hm : Legal p m)
    (pawn : p.board m.src = some ⟨p.turn,.pawn⟩) : PawnMove p m := by
  obtain ⟨pc, hs, _, _, how⟩ := hm.1
  rw [pawn] at hs
  cases hs
  simpa using how

private theorem file_eq {s t : Square} (h : fileOf s = fileOf t) : s.1 = t.1 :=
  Fin.ext (by unfold fileOf at h; exact_mod_cast h)

private theorem enemy_not_source {p : Position} {m : Move} (hm : Legal p m) :
    p.board m.src ≠ some ⟨p.turn.other,.pawn⟩ := by
  obtain ⟨pc,hs,turn,_,_⟩ := hm.1
  intro h
  rw [h] at hs
  cases hs
  change p.turn.other = p.turn at turn
  cases t : p.turn <;> simp [t,Color.other] at turn

/-- If the opponent's pawn disappears from a particular square, all its unused
rank advances are lost. Other opposing pawns cannot move on this turn. -/
theorem victim_distance {p : Position} {m : Move} (hm : Legal p m) {s : Square}
    (old : p.board s = some ⟨p.turn.other,.pawn⟩)
    (gone : (play p m).board s ≠ some ⟨p.turn.other,.pawn⟩) :
    pawnMoves p.turn.other (play p m) + distance p.turn.other s ≤ pawnMoves p.turn.other p := by
  let c := p.turn.other
  have monotone (t : Square) : squareDistance c (play p m) t ≤ squareDistance c p t := by
    by_cases h : (play p m).board t = some ⟨c,.pawn⟩
    · rcases pawn_trace hm h with ⟨_,prev⟩ | ⟨_,src,_⟩
      · simp [squareDistance,h,prev]
      · exact (enemy_not_source hm src).elim
    · simpa [squareDistance,h] using square_nonnegative c p t
  have rest := sum_le_sum (s := (univ : Finset Square).erase s)
    (fun t _ => monotone t)
  have oldSum := univ.sum_erase_add (squareDistance c p) (mem_univ s)
  have newSum := univ.sum_erase_add (squareDistance c (play p m)) (mem_univ s)
  have here : squareDistance c p s = distance c s := by simp [squareDistance,c,old]
  have zero : squareDistance c (play p m) s = 0 := by simp [squareDistance,c,gone]
  change (∑ t, squareDistance c (play p m) t) + distance c s ≤ ∑ t, squareDistance c p t
  rw [here] at oldSum
  rw [zero] at newSum
  omega

/-- A legal diagonal pawn move, including en passant, removes an opposing unit. -/
theorem diagonal_material {p : Position} {m : Move} (v : Valid p) (hm : Legal p m)
    (pawn : p.board m.src = some ⟨p.turn,.pawn⟩) (file : m.src.1 ≠ m.dst.1) :
    material (play p m).board + 1 ≤ material p.board := by
  by_cases taken : p.board m.dst = none
  · have diag : PawnDiagonal p.turn m.src m.dst ∧ p.enPassant = some m.dst := by
      rcases (as_pawn hm pawn).1 with straight | double | ⟨diagonal,capture | target⟩
      · exact (file (file_eq straight.1).symm).elim
      · exact (file (file_eq double.1).symm).elim
      · obtain ⟨_,h,_⟩ := capture
        simp [taken] at h
      · exact ⟨diagonal,target⟩
    have last := v.ep m.src m.dst diag.2 diag.1
    have ds : (m.dst.1,m.src.2) ≠ m.src := fun eq => file (congrArg Prod.fst eq).symm
    have dd : (m.dst.1,m.src.2) ≠ m.dst := by
      intro eq
      have rank := congrArg (fun x : Square => (x.2.val : ℤ)) eq
      have step := diag.1.2
      cases col : p.turn <;> simp [col,forward,rankOf] at * <;> omega
    have dstsrc : m.dst ≠ m.src := fun eq => file (congrArg Prod.fst eq).symm
    let moved : Option Piece := (p.board m.src).map fun pc => match m.promotion with
      | some k => ⟨pc.color,k⟩ | none => pc
    have board : (play p m).board = Function.update
        (Function.update (Function.update p.board m.src none) m.dst moved) (m.dst.1,m.src.2) none := by
      cases h : m.promotion <;> simp [play,pawn,file,taken,moved,h]
    rw [board,material_update,material_update,material_update,
      Function.update_of_ne dd,Function.update_of_ne ds,Function.update_of_ne dstsrc,last,taken,pawn]
    cases promo : m.promotion <;> simp [moved,pawn,promo,occupied]
  · have h := material_move hm
    rw [occ_pos taken] at h
    omega

private theorem total_eq (p : Position) (c : Color) :
    budget p = pawnMoves c p + pawnMoves c.other p + material p.board := by
  cases c <;> simp [budget,Color.other,add_comm]

theorem diagonal_cost {p : Position} {m : Move} (v : Valid p) (hm : Legal p m)
    (pawn : p.board m.src = some ⟨p.turn,.pawn⟩) (file : m.src.1 ≠ m.dst.1) :
    budget (play p m) + 2 ≤ budget p := by
  have d := diagonal_material v hm pawn file
  have own := pawn_moves_strict hm pawn
  have opp := pawn_moves_le hm p.turn.other
  rw [total_eq _ p.turn,total_eq _ p.turn]
  omega

/-- Capturing a pawn whose remaining promotion distance is positive saves an
additional unit even if the captor is a nonpawn. -/
theorem victim_cost {p : Position} {m : Move} (v : Valid p) (hm : Legal p m) {s : Square}
    (whereTaken : s = m.dst ∨
      (p.board m.src = some ⟨p.turn,.pawn⟩ ∧ m.src.1 ≠ m.dst.1))
    (old : p.board s = some ⟨p.turn.other,.pawn⟩)
    (gone : (play p m).board s ≠ some ⟨p.turn.other,.pawn⟩)
    (distance_pos : 0 < distance p.turn.other s) :
    budget (play p m) + 2 ≤ budget p := by
  have own := pawn_moves_le hm p.turn
  have opp := victim_distance hm old gone
  have mat : material (play p m).board + 1 ≤ material p.board := by
    rcases whereTaken with rfl | ⟨pawn,file⟩
    · have h := material_move hm
      rw [old] at h
      simp only [occupied] at h
      omega
    · exact diagonal_material v hm pawn file
  rw [total_eq _ p.turn,total_eq _ p.turn]
  omega

/-- A pawn taking an opposing unpromoted pawn can pay for two independent
file obstructions with a single capture. -/
theorem both_cost {p : Position} {m : Move} (v : Valid p) (hm : Legal p m) {s : Square}
    (pawn : p.board m.src = some ⟨p.turn,.pawn⟩) (file : m.src.1 ≠ m.dst.1)
    (old : p.board s = some ⟨p.turn.other,.pawn⟩)
    (gone : (play p m).board s ≠ some ⟨p.turn.other,.pawn⟩)
    (distance_pos : 0 < distance p.turn.other s) :
    budget (play p m) + 3 ≤ budget p := by
  have own := pawn_moves_strict hm pawn
  have opp := victim_distance hm old gone
  have mat := diagonal_material v hm pawn file
  rw [total_eq _ p.turn,total_eq _ p.turn]
  omega

#print axioms diagonal_cost
#print axioms victim_cost
#print axioms both_cost
end ChessPawnCaptureCost
