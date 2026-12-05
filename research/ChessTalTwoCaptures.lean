import ChessRankedTactics
import ChessTalTacticHistory
import ChessTalPolicyLogic
namespace ChessTalTwoCaptures
open OMA.S_wp_first_move_advantage_in_chess ChessTacticalTree ChessRankedTactics ChessTacticalClaims ChessRepetitionClock ChessCheckingMate ChessTalKristiansen ChessSparseCandidates ChessSafetyGraph ChessMoveDecisions ChessExecutable ChessRestart ChessTalTacticHistory
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def queenF : Move := ⟨(5,4),(5,7),none⟩
def queenC : Move := ⟨(5,4),(2,7),none⟩
def rookF : Move := ⟨(0,7),(5,7),none⟩
def rookC : Move := ⟨(0,7),(2,7),none⟩
def knightF : Move := ⟨(6,5),(5,7),none⟩

abbrev Win (g : Game) := Guarantees .black (fun o => o = .blackWins) g
def gF := g58.next queenF
def gC := g58.next queenC
def takenF := gF.next rookF
def takenC := gC.next rookC
def finalF := takenF.next knightF
def boardF := ChessDefenseAdvance.packed 0x75000000a0c00ac000000000c00b000000080c0050000006630060601000000 .black false false false false none
def boardC := ChessDefenseAdvance.packed 0x70009000a0c00ac050000000c00b000000080c0050000006630060601000000 .white false false false false none
private theorem ready58 : Ready g58 := afterPlay reached58 (fresh _)
private theorem readyF : Ready gF := nextReady ready58 (m := queenF) (by decide)
private theorem readyC : Ready gC := nextReady ready58 (m := queenC) (by decide)
private theorem readyTakenF : Ready takenF := nextReady readyF (m := rookF) (by decide)

theorem winReset {g : Game} {m : Move} {p n} (past : Ready g) (leg : Legal g.pos m)
    (reset : (g.next m).clock = 0) (same : (g.next m).pos = p) (h : Forced .black n p)
    (short : n < 100) : Win (g.next m) := by
  have cmp := ChessCompactSearch.next_agrees past.1 leg
  apply (cmp.guarantees _ _).mpr
  have eq : ChessCompactSearch.next g m = (⟨p,0,[]⟩ : Game) := by
    rw [ChessCompactSearch.next,if_pos reset]
    exact ChessGuardedLine.eqGame same reset rfl
  rw [eq]; exact freshWin h short

private theorem blackStep {g : Game} {m : Move} (ok : Ready g) (clock : g.clock < 16)
    (turn : g.pos.turn = .black) (leg : Legal g.pos m) (mate : CanMate (g.next m).pos)
    (next : Win (g.next m)) : Win g := by
  have live := ChessGuardedLine.live_of leg (fun d => d (step_mate leg rfl mate))
    (fun five => by have := repetition ok five; omega) (by omega)
  exact .move m live turn leg next

def repliesF := [knightF,⟨(0,1),(0,2),none⟩,⟨(0,1),(0,3),none⟩,⟨(2,1),(2,2),none⟩,⟨(2,1),(2,3),none⟩,⟨(6,0),(5,0),none⟩,⟨(6,0),(7,0),none⟩,⟨(6,2),(4,1),none⟩,⟨(6,2),(4,3),none⟩,⟨(6,2),(5,0),none⟩,⟨(6,2),(5,4),none⟩,⟨(6,2),(7,0),none⟩,⟨(6,2),(7,4),none⟩,⟨(6,5),(4,4),none⟩,⟨(6,5),(4,6),none⟩,⟨(6,5),(5,3),none⟩,⟨(6,5),(7,3),none⟩,⟨(6,5),(7,7),none⟩,⟨(7,1),(7,2),none⟩,⟨(7,1),(7,3),none⟩]
private theorem coverF {m : Move} (legal : Legal takenF.pos m) : m ∈ repliesF := by
  have ok : allLegal takenF.pos repliesF.contains = true := by decide +kernel
  exact List.contains_iff_mem.mp ((allLegal_spec ..).mp ok m legal)

theorem winF (wins : ∀ t ∈ ChessTalFrontier.known, ChessTalPolicyLogic.Won t) (f : Forced .black 17 boardF) : Win gF := by
  have eq : finalF.pos = boardF := posEq_sound (by decide +kernel)
  have last : Win finalF := winReset readyTakenF (m := knightF) (by decide) (by decide) eq f (by decide)
  have can : CanMate finalF.pos := eq.symm ▸ possible f
  have leg : Legal takenF.pos knightF := by decide
  have nd := step_mate leg rfl can
  apply blackStep readyF (by decide) rfl (m := rookF) (by decide) nd
  have zero : takenF.clock = 0 := by decide
  have live := ChessGuardedLine.live_of leg (fun d => d nd)
    (fun five => by have := repetition readyTakenF five; omega) (by omega)
  apply Guarantees.reply live (by decide) (fun cl => by have := claim readyTakenF cl; omega)
  intro m hm
  have mem := coverF hm
  simp only [repliesF,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact last
  · exact wins (⟨(5,4),(5,7),none⟩,⟨(0,7),(5,7),none⟩,⟨(0,1),(0,2),none⟩) (by decide +kernel)
  · exact wins (⟨(5,4),(5,7),none⟩,⟨(0,7),(5,7),none⟩,⟨(0,1),(0,3),none⟩) (by decide +kernel)
  · exact wins (⟨(5,4),(5,7),none⟩,⟨(0,7),(5,7),none⟩,⟨(2,1),(2,2),none⟩) (by decide +kernel)
  · exact wins (⟨(5,4),(5,7),none⟩,⟨(0,7),(5,7),none⟩,⟨(2,1),(2,3),none⟩) (by decide +kernel)
  · exact wins (⟨(5,4),(5,7),none⟩,⟨(0,7),(5,7),none⟩,⟨(6,0),(5,0),none⟩) (by decide +kernel)
  · exact wins (⟨(5,4),(5,7),none⟩,⟨(0,7),(5,7),none⟩,⟨(6,0),(7,0),none⟩) (by decide +kernel)
  · exact wins (⟨(5,4),(5,7),none⟩,⟨(0,7),(5,7),none⟩,⟨(6,2),(4,1),none⟩) (by decide +kernel)
  · exact wins (⟨(5,4),(5,7),none⟩,⟨(0,7),(5,7),none⟩,⟨(6,2),(4,3),none⟩) (by decide +kernel)
  · exact wins (⟨(5,4),(5,7),none⟩,⟨(0,7),(5,7),none⟩,⟨(6,2),(5,0),none⟩) (by decide +kernel)
  · exact wins (⟨(5,4),(5,7),none⟩,⟨(0,7),(5,7),none⟩,⟨(6,2),(5,4),none⟩) (by decide +kernel)
  · exact wins (⟨(5,4),(5,7),none⟩,⟨(0,7),(5,7),none⟩,⟨(6,2),(7,0),none⟩) (by decide +kernel)
  · exact wins (⟨(5,4),(5,7),none⟩,⟨(0,7),(5,7),none⟩,⟨(6,2),(7,4),none⟩) (by decide +kernel)
  · exact wins (⟨(5,4),(5,7),none⟩,⟨(0,7),(5,7),none⟩,⟨(6,5),(4,4),none⟩) (by decide +kernel)
  · exact wins (⟨(5,4),(5,7),none⟩,⟨(0,7),(5,7),none⟩,⟨(6,5),(4,6),none⟩) (by decide +kernel)
  · exact wins (⟨(5,4),(5,7),none⟩,⟨(0,7),(5,7),none⟩,⟨(6,5),(5,3),none⟩) (by decide +kernel)
  · exact wins (⟨(5,4),(5,7),none⟩,⟨(0,7),(5,7),none⟩,⟨(6,5),(7,3),none⟩) (by decide +kernel)
  · exact wins (⟨(5,4),(5,7),none⟩,⟨(0,7),(5,7),none⟩,⟨(6,5),(7,7),none⟩) (by decide +kernel)
  · exact wins (⟨(5,4),(5,7),none⟩,⟨(0,7),(5,7),none⟩,⟨(7,1),(7,2),none⟩) (by decide +kernel)
  · exact wins (⟨(5,4),(5,7),none⟩,⟨(0,7),(5,7),none⟩,⟨(7,1),(7,3),none⟩) (by decide +kernel)

theorem winC (f : Forced .black 16 boardC) : Win gC := by
  have eq : takenC.pos = boardC := posEq_sound (by decide +kernel)
  apply blackStep readyC (by decide) rfl (m := rookC) (by decide) (eq.symm ▸ possible f)
  exact winReset readyC (m := rookC) (by decide) (by decide) eq f (by decide)

def remaining30 := ChessTalRemaining.remaining.filter (fun m => decide (m ≠ queenF ∧ m ≠ queenC))
theorem count : remaining30.Nodup ∧ remaining30.length = 30 := by decide +kernel

theorem reduced (wins : ∀ t ∈ ChessTalFrontier.known, ChessTalPolicyLogic.Won t) (f : Forced .black 17 boardF) (c : Forced .black 16 boardC) :
    (Safe .white g58 ∧ Safe .black g58) ↔ ∀ m ∈ remaining30, Safe .black (g58.next m) := by
  rw [ChessTalRemaining.both58_iff]
  constructor
  · intro all m mem; exact all m (List.mem_filter.mp mem).1
  · intro todo m mem
    by_cases mf : m = queenF
    · subst m; exact ChessDrawSearch.goal_mono (winF wins f) (by rintro _ rfl; intro eq; cases eq)
    by_cases mc : m = queenC
    · subst m; exact ChessDrawSearch.goal_mono (winC c) (by rintro _ rfl; intro eq; cases eq)
    exact todo m (List.mem_filter.mpr ⟨mem,decide_eq_true ⟨mf,mc⟩⟩)
#print axioms winF
#print axioms winC
#print axioms reduced
end ChessTalTwoCaptures

