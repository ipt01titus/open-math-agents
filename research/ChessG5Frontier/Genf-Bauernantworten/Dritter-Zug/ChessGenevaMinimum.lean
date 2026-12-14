import ChessGenevaBound
import ChessGenevaRows0
import ChessGenevaRows1
import ChessGenevaRows2
import ChessGenevaRows3
import ChessGenevaRows4
import ChessGenevaRows5
namespace ChessGenevaCover
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions ChessSparseCandidates
open ChessRestart ChessPawnChain ChessGenevaKnights ChessGenevaPawns
set_option maxRecDepth 28000
set_option maxHeartbeats 150000000

def seconds : List Move := [
  ⟨(0,1),(0,2),none⟩,
  ⟨(0,1),(0,3),none⟩,
  ⟨(1,0),(0,2),none⟩,
  ⟨(1,0),(2,2),none⟩,
  ⟨(1,1),(1,2),none⟩,
  ⟨(1,1),(1,3),none⟩,
  ⟨(2,1),(2,2),none⟩,
  ⟨(2,1),(2,3),none⟩,
  ⟨(3,0),(4,1),none⟩,
  ⟨(3,0),(5,2),none⟩,
  ⟨(3,0),(6,3),none⟩,
  ⟨(3,0),(7,4),none⟩,
  ⟨(3,1),(3,2),none⟩,
  ⟨(3,1),(3,3),none⟩,
  ⟨(4,0),(4,1),none⟩,
  ⟨(5,0),(0,5),none⟩,
  ⟨(5,0),(1,4),none⟩,
  ⟨(5,0),(2,3),none⟩,
  ⟨(5,0),(3,2),none⟩,
  ⟨(5,0),(4,1),none⟩,
  ⟨(5,1),(5,2),none⟩,
  ⟨(5,1),(5,3),none⟩,
  ⟨(6,0),(4,1),none⟩,
  ⟨(6,0),(5,2),none⟩,
  ⟨(6,0),(7,2),none⟩,
  ⟨(6,1),(6,2),none⟩,
  ⟨(6,1),(6,3),none⟩,
  ⟨(7,1),(7,2),none⟩,
  ⟨(7,1),(7,3),none⟩]
theorem second_mem (u : Move) (lu : Legal opening.pos u) : u ∈ seconds := by
  have h : allLegal ChessGenevaKnights.board (fun v => decide (v ∈ seconds)) = true := by decide +kernel
  rw [ChessGenevaKnights.actual] at lu
  exact of_decide_eq_true ((allLegal_spec ..).mp h u lu)

theorem checkedC (u : Move) (lu : Legal opening.pos u) :
    testAt (fastEnd opening 2 u).pos = true := by
  have h : seconds.all (rowAt ChessGenevaKnights.board c5) = true := by
    simp only [seconds,List.all_cons,Bool.and_eq_true,List.all_nil,and_true]
    exact ⟨cRow0,cRow1,cRow2,cRow3,cRow4,cRow5,cRow6,cRow7,cRow8,cRow9,cRow10,cRow11,cRow12,cRow13,cRow14,cRow15,cRow16,cRow17,cRow18,cRow19,cRow20,cRow21,cRow22,cRow23,cRow24,cRow25,cRow26,cRow27,cRow28⟩
  change rowAt opening.pos c5 u = true
  rw [ChessGenevaKnights.actual]
  exact List.all_eq_true.mp h u (second_mem u lu)
#print axioms checkedC
theorem checkedG (u : Move) (lu : Legal opening.pos u) :
    testAt (fastEnd opening 6 u).pos = true := by
  have h : seconds.all (rowAt ChessGenevaKnights.board g5) = true := by
    simp only [seconds,List.all_cons,Bool.and_eq_true,List.all_nil,and_true]
    exact ⟨gRow0,gRow1,gRow2,gRow3,gRow4,gRow5,gRow6,gRow7,gRow8,gRow9,gRow10,gRow11,gRow12,gRow13,gRow14,gRow15,gRow16,gRow17,gRow18,gRow19,gRow20,gRow21,gRow22,gRow23,gRow24,gRow25,gRow26,gRow27,gRow28⟩
  change rowAt opening.pos g5 u = true
  rw [ChessGenevaKnights.actual]
  exact List.all_eq_true.mp h u (second_mem u lu)
#print axioms checkedG

theorem minimum_iff {f : Fin 8} (hf : Relevant f) :
    (∃ S : Finset Move, S.card ≤ 3 ∧ Cover f S) ↔ ∃ d ∈ d7, Table f d := by
  have checked : ∀ u, Legal opening.pos u → testAt (fastEnd opening f u).pos = true := by
    rcases hf with rfl | rfl
    · exact checkedC
    · exact checkedG
  constructor
  · rintro ⟨S,small,c⟩
    obtain ⟨d,hd,eq⟩ := (rigid hf c small).2.1
    subst S
    exact ⟨d,hd,(table_iff checked hd).mp c⟩
  · rintro ⟨d,hd,t⟩
    have hq : q ∈ blockList f := by simp [blockList]
    exact ⟨{k,d,q},(sizeTest hf d q hd hq).le,(table_iff checked hd).mpr t⟩

#print axioms minimum_iff

theorem nine {f : Fin 8} {z : Move} (hf : Relevant f) (hz : z ∈ d7)
    (numerical : NoMate f z 12) :
    ChessBoundedSearch.Held .white 17 opening ∧ ChessBoundedSearch.Held .black 16 opening := by
  apply bothSides hf _ hz numerical
  rcases hf with rfl | rfl
  · exact checkedC
  · exact checkedG

theorem draw_of_table {f : Fin 8} {z : Move} (hf : Relevant f) (hz : z ∈ d7)
    (unbounded : Table f z) : Safe .white opening ∧ Safe .black opening := by
  obtain ⟨_,_,c⟩ := (minimum_iff hf).mpr ⟨z,hz,unbounded⟩
  exact openGame hf c

#print axioms nine
#print axioms draw_of_table
end ChessGenevaCover
