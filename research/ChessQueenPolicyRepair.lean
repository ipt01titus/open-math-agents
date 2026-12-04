import ChessDefenseAdvanceRoot
import ChessSafetyGraph

/-! A queen-saving correction of the certified eight-ply policy. -/
namespace ChessQueenPolicyRepair
open OMA.S_wp_first_move_advantage_in_chess ChessDefenseAdvance ChessMoveDecisions ChessExecutable
open ChessBlackOpeningPolicy
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def p0 := initial.pos
def m1 : Move := ⟨(6,0),(5,2),none⟩
def p1 := ChessGuardedLine.snap #["RNBQKB.R","PPPPPPPP",".....N..","........","........","........","pppppppp","rnbqkbnr"] .black true true true true none
theorem edge1 : Legal p0 m1 ∧ play p0 m1 = p1 := by
  exact ⟨by decide, ChessSafetyGraph.posEq_sound (by decide)⟩
def m2 : Move := ⟨(1,7),(2,5),none⟩
def p2 := ChessGuardedLine.snap #["RNBQKB.R","PPPPPPPP",".....N..","........","........","..n.....","pppppppp","r.bqkbnr"] .white true true true true none
theorem edge2 : Legal p1 m2 ∧ play p1 m2 = p2 := by
  exact ⟨by decide, ChessSafetyGraph.posEq_sound (by decide)⟩
def m3 : Move := ⟨(5,2),(4,4),none⟩
def p3 := ChessGuardedLine.snap #["RNBQKB.R","PPPPPPPP","........","........","....N...","..n.....","pppppppp","r.bqkbnr"] .black true true true true none
theorem edge3 : Legal p2 m3 ∧ play p2 m3 = p3 := by
  exact ⟨by decide, ChessSafetyGraph.posEq_sound (by decide)⟩
def m4 : Move := ⟨(6,7),(5,5),none⟩
def p4 := ChessGuardedLine.snap #["RNBQKB.R","PPPPPPPP","........","........","....N...","..n..n..","pppppppp","r.bqkb.r"] .white true true true true none
theorem edge4 : Legal p3 m4 ∧ play p3 m4 = p4 := by
  exact ⟨by decide, ChessSafetyGraph.posEq_sound (by decide)⟩
def m5 : Move := ⟨(4,4),(2,5),none⟩
def p5 := ChessGuardedLine.snap #["RNBQKB.R","PPPPPPPP","........","........","........","..N..n..","pppppppp","r.bqkb.r"] .black true true true true none
theorem edge5 : Legal p4 m5 ∧ play p4 m5 = p5 := by
  exact ⟨by decide, ChessSafetyGraph.posEq_sound (by decide)⟩

def rg8 : Move := ⟨(7,7),(6,7),none⟩
def nxd8 : Move := ⟨(2,5),(3,7),none⟩
def bxc6 : Move := ⟨(1,6),(2,5),none⟩
def dxc6 : Move := ⟨(3,6),(2,5),none⟩

theorem on_policy : m2 = knightOut ∧ m4 = nf6 ∧ response p5 = rg8 := by decide +kernel

theorem permits_queen_capture : Legal p5 rg8 ∧ Legal (play p5 rg8) nxd8 ∧
    (play p5 rg8).board (3,7) = some ⟨.black,.queen⟩ ∧
    (play (play p5 rg8) nxd8).board (3,7) = some ⟨.white,.knight⟩ := by decide +kernel

def retainsQueen (p : Position) : Bool :=
  ChessSparseCandidates.allLegal p (fun m => decide (p.board m.dst ≠ some ⟨.black,.queen⟩))

theorem retainsQueen_spec (p : Position) : retainsQueen p = true ↔
    ∀ m, Legal p m → p.board m.dst ≠ some ⟨.black,.queen⟩ := by
  simp only [retainsQueen,ChessSparseCandidates.allLegal_spec,decide_eq_true_eq]

theorem precisely_two {m : Move} (hm : Legal p5 m) :
    retainsQueen (play p5 m) = true ↔ m = bxc6 ∨ m = dxc6 := by
  constructor
  · intro retained
    have exhaustive : ChessSparseCandidates.allLegal p5 (fun m =>
        sameMove m bxc6 || sameMove m dxc6 || !retainsQueen (play p5 m)) = true := by decide +kernel
    have h := (ChessSparseCandidates.allLegal_spec ..).mp exhaustive m hm
    simp only [retained,Bool.not_true,Bool.or_false,Bool.or_eq_true] at h
    exact h.imp sameMove_eq sameMove_eq
  · rintro (rfl | rfl) <;> decide +kernel

theorem both_repairs : Legal p5 bxc6 ∧ Legal p5 dxc6 ∧
    leaf (play p5 bxc6) = true ∧ leaf (play p5 dxc6) = true := by decide +kernel

def repaired (q : Position) := if ChessSafetyGraph.posEq q p5 then dxc6 else response q

theorem choice : repaired p5 = dxc6 := by decide +kernel

/-- At every board covered by the old policy, the new policy inherits its
entire fourth-White-move guarantee, including every legal White reply. -/
theorem transfer (q : Position)
    (old : Legal q (response q) ∧ ∀ w, Legal (play q (response q)) w →
      ¬ Checkmate (play (play q (response q)) w)) :
    Legal q (repaired q) ∧ ∀ w, Legal (play q (repaired q)) w →
      ¬ Checkmate (play (play q (repaired q)) w) := by
  unfold repaired
  split
  · rename_i h
    obtain rfl := ChessSafetyGraph.posEq_sound h
    exact ⟨both_repairs.2.1,fun _ hw => leaf_sound both_repairs.2.2.2 hw⟩
  · exact old

theorem all_openings (i : Fin 20) :
    let p := play initial.pos (opener i)
    Legal p knightOut ∧ ∀ b, Legal (play p knightOut) b →
      Legal (play (play p knightOut) b) nf6 ∧
      ∀ a, Legal (play (play (play p knightOut) b) nf6) a →
        let q := play (play (play (play p knightOut) b) nf6) a
        Legal q (repaired q) ∧ ∀ w, Legal (play q (repaired q)) w →
          ¬ Checkmate (play (play q (repaired q)) w) := by
  obtain ⟨out,second⟩ := ChessDefenseAdvanceRoot.all_prefixes i
  refine ⟨out,fun b hb => ?_⟩
  obtain ⟨legal,third⟩ := second b hb
  exact ⟨legal,fun a ha => transfer _ (third_sound third ha)⟩

#print axioms permits_queen_capture
#print axioms precisely_two
#print axioms both_repairs
#print axioms all_openings
end ChessQueenPolicyRepair
