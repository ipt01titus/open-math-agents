import ChessPawnWall
import ChessSparseWalls

namespace ChessDrawSearch
open OMA.S_wp_first_move_advantage_in_chess ChessBoundedSearch ChessPrunedSearch ChessBareKing
open ChessExecutable ChessCompactSearch ChessIrreversible
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

/-- Check the complete pawn-wall layout against both (proposed) king locations. -/
def wallTest (p : Position) : Bool :=
  let w := ChessBishopRetro.kingGuess p.board .white
  let b := ChessBishopRetro.kingGuess p.board .black
  decide (w.2.val ≤ 2 ∧ 6 ≤ b.2.val ∧ p.enPassant = none) &&
    squares.all (fun s => decide (p.board s = ChessPawnWall.board w b s))

theorem wall_sound {p : Position} (h : wallTest p = true) : ChessPawnWall.Sealed p := by
  let w := ChessBishopRetro.kingGuess p.board .white
  let b := ChessBishopRetro.kingGuess p.board .black
  have covers : ∀ s : Square, s ∈ squares := by decide
  obtain ⟨zones,all⟩ := Bool.and_eq_true_iff.mp h
  have z : w.2.val ≤ 2 ∧ 6 ≤ b.2.val ∧ p.enPassant = none := of_decide_eq_true zones
  exact ⟨w,b,z.1,z.2.1,funext (fun s => of_decide_eq_true (List.all_eq_true.mp all s (covers s))),z.2.2⟩

def hasSparse (p : Position) (pat : ChessSparseWalls.Pattern) (l : ChessSparseWalls.Level)
    (w b : Square) : Bool :=
  let f := ChessSparseWalls.shape pat l
  f.room .white w && f.room .black b && decide (p.enPassant = none) &&
    squares.all (fun s => decide (p.board s = ChessSealedPawns.board f w b s))

theorem hasSparse_sound {p : Position} {pat l w b} (h : hasSparse p pat l w b = true) :
    ChessSealedPawns.Sealed (ChessSparseWalls.shape pat l) p := by
  have covers : ∀ s : Square, s ∈ squares := by decide
  simp only [hasSparse,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  exact ⟨w,b,h.1.1.1,h.1.1.2,funext (fun s => h.2 s (covers s)),h.1.2⟩

def sparseTest (p : Position) : Bool :=
  let w := ChessBishopRetro.kingGuess p.board .white
  let b := ChessBishopRetro.kingGuess p.board .black
  (List.finRange 3).any (fun l => (List.finRange 9).any (fun pat => hasSparse p pat l w b))

theorem sparse_sound {p : Position} (h : sparseTest p = true) : Dead p := by
  obtain ⟨l,_,level⟩ := List.any_eq_true.mp h
  obtain ⟨pat,_,hit⟩ := List.any_eq_true.mp level
  exact ChessSparseWalls.dead pat l (hasSparse_sound hit)

def deadTest (p : Position) := (ChessBishopRetro.certified p || wallTest p) || sparseTest p
theorem dead_sound {p : Position} (h : deadTest p = true) : Dead p := by
  rcases Bool.or_eq_true_iff.mp h with basic | sparse
  · rcases Bool.or_eq_true_iff.mp basic with bishop | wall
    · exact ChessBishopRetro.certified_dead bishop
    · exact ChessPawnWall.dead (wall_sound wall)
  · exact sparse_sound sparse

theorem goal_mono {c : Color} {g : Game} {P Q : Outcome → Prop}
    (guarantee : Guarantees c P g) (f : ∀ o, P o → Q o) : Guarantees c Q g := by
  induction guarantee with
  | ended h goal => exact .ended h (f _ goal)
  | claim live turn claim goal => exact .claim live turn claim (f _ goal)
  | move m live turn hm _ ih => exact .move m live turn hm ih
  | reply live turn draw _ ih => exact .reply live turn (fun h => f _ (draw h)) ih

theorem draw_nonloss {c : Color} {g : Game} (d : ChessBishopRetro.ForcesDraw c g) :
    Guarantees c (nonloss c) g := by
  apply goal_mono d
  rintro o rfl
  cases c <;> simp [nonloss,winOf,Color.other]

def certificate (c : Color) (g : Game) := ChessEndgameSearch.certificate c g || deadTest g.pos

theorem certificate_sound {c : Color} {g : Game} (h : certificate c g = true) :
    Guarantees c (nonloss c) g := by
  rcases Bool.or_eq_true_iff.mp h with bare | draw
  · exact ChessEndgameSearch.certificate_sound bare
  · exact draw_nonloss (ChessBishopRetro.dead_draw _ (dead_sound draw))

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
end ChessDrawSearch
