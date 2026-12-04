import ChessCaptureBounds
namespace ChessWallCoverage
open OMA.S_wp_first_move_advantage_in_chess ChessSparseWalls ChessExecutable
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

structure Placement where
  pat : Pattern
  level : Level
  whiteKing : Square
  blackKing : Square

def Valid (d : Placement) : Prop :=
  (shape d.pat d.level).room .white d.whiteKing ∧ (shape d.pat d.level).room .black d.blackKing
def boardOf (d : Placement) := ChessSealedPawns.board (shape d.pat d.level) d.whiteKing d.blackKing

private theorem grid_unique : ∀ i j k l, (∀ s : Square, grid i j s = grid k l s) → i = k ∧ j = l := by decide

private def pawnsOnly (v : Option Piece) : Option Piece :=
  v.bind (fun pc => if pc.kind = .pawn then some pc else none)

private theorem projected (d : Placement) (s : Square) : pawnsOnly (boardOf d s) = grid d.pat d.level s := by
  let F := shape d.pat d.level
  have empty (inRoom : F.room .white s ∨ F.room .black s) : F.pawn s = none := by
    cases hp : F.pawn s with
    | none => rfl
    | some pc =>
      have kind := ChessSealedPawns.Correct.terrain_pawn (F := F) _ _ hp
      cases pc with
      | mk c k =>
        change k = .pawn at kind
        subst k
        have center := ChessSealedPawns.Correct.center (F := F) _ _ hp
        exact False.elim (inRoom.elim center.1 center.2)
  change pawnsOnly (ChessSealedPawns.board F _ _ s) = F.pawn s
  unfold ChessSealedPawns.board
  split
  · rename_i h; rw [empty (Or.inl h)]; split <;> rfl
  · split
    · rename_i h; rw [empty (Or.inr h)]; split <;> rfl
    · cases hp : F.pawn s with
      | none => rfl
      | some pc =>
        have k := ChessSealedPawns.Correct.terrain_pawn (F := F) _ _ hp
        simp [pawnsOnly,k]

private theorem at_king (d : Placement) (h : Valid d) (c : Color) (s : Square) :
    boardOf d s = some ⟨c,.king⟩ ↔ s = (if c = .white then d.whiteKing else d.blackKing) := by
  let F := shape d.pat d.level
  have w : F.room .white d.whiteKing := h.1
  have b : F.room .black d.blackKing := h.2
  have nb : ¬ F.room .white d.blackKing := ChessSealedPawns.Correct.disjoint (F := F) b
  have no : F.pawn s ≠ some ⟨c,.king⟩ := by
    intro eq
    cases ChessSealedPawns.Correct.terrain_pawn (F := F) _ _ eq
  change ChessSealedPawns.board F _ _ s = some _ ↔ _
  constructor
  · intro hs
    unfold ChessSealedPawns.board at hs
    split at hs
    · split at hs
      · cases hs; simpa using (by assumption : s = d.whiteKing)
      · contradiction
    · split at hs
      · split at hs
        · cases hs; simpa using (by assumption : s = d.blackKing)
        · contradiction
      · exact False.elim (no hs)
  · intro eq
    cases c <;> simp only [reduceCtorEq,if_false,if_true] at eq <;> subst s
    · simp [ChessSealedPawns.board,w]
    · simp [ChessSealedPawns.board,b,nb]

theorem unique {d e : Placement} (hd : Valid d) (he : Valid e) (same : boardOf d = boardOf e) : d = e := by
  have grids (s : Square) : grid d.pat d.level s = grid e.pat e.level s := by
    rw [← projected d s,← projected e s,same]
  obtain ⟨pat,lev⟩ := grid_unique _ _ _ _ grids
  have white : d.whiteKing = e.whiteKing := by
    have piece := (at_king d hd .white d.whiteKing).mpr (by simp)
    rw [same] at piece
    simpa using (at_king e he .white _).mp piece
  have black : d.blackKing = e.blackKing := by
    have piece := (at_king d hd .black d.blackKing).mpr (by simp)
    rw [same] at piece
    simpa using (at_king e he .black _).mp piece
  cases d; cases e; congr

def placements (pat : Pattern) (l : Level) : Nat :=
  (squares.filter ((shape pat l).room .white)).length * (squares.filter ((shape pat l).room .black)).length

theorem all_squares : squares.Nodup ∧ ∀ s : Square, s ∈ squares := by decide
theorem counts : ∀ pat, placements pat 0 = 512 ∧ placements pat 1 = 576 ∧ placements pat 2 = 512 := by decide
theorem total : ((List.finRange 9).map (fun pat => ((List.finRange 3).map (placements pat)).sum)).sum = 14400 := by decide

theorem covered (d : Placement) (valid : Valid d) (p : Position) (board : p.board = boardOf d) (ep : p.enPassant = none) :
    Dead p := ChessSparseWalls.dead _ _ ⟨d.whiteKing,d.blackKing,valid.1,valid.2,board,ep⟩

#print axioms unique
#print axioms covered
#print axioms total
end ChessWallCoverage
