import ChessGenevaFourthA
import ChessGenevaFourthB
import ChessGenevaFourthC

namespace ChessGenevaMaterialFrontier
open OMA.S_wp_first_move_advantage_in_chess ChessGenevaPawnFrontier ChessGenevaMaterial ChessCheckingMate ChessRestart

private theorem deadAfter {g : Game} {m : Move} (l : Legal g.pos m) (d : Dead g.pos) :
    Safe .black (g.next m) := by
  have nd : Dead (g.next m).pos := fun c => d (step_mate l rfl c)
  have noMate : ¬ Checkmate (g.next m).pos := fun c => nd ⟨_,.refl,c⟩
  exact .ended (.inr ⟨noMate,rfl,.inr (.inl nd)⟩) (draw_ok .black)

private theorem followWhite {g : Game} {w : Move} (t : g.pos.turn = .white)
    (l : Legal g.pos w) (u : unique g) (early : g.clock < 99)
    (h : Safe .black g) : Safe .black (g.next w) := by
  by_cases can : CanMate g.pos
  · have running := ChessCheckingMate.live l can u early
    cases h with
    | ended e _ => exact (running _ e).elim
    | move _ _ eq _ _ => simp [t] at eq
    | claim _ eq _ _ => simp [t] at eq
    | reply _ _ _ all => exact all w l
  · exact deadAfter l can

private theorem chooseBlack {g : Game} {z : Move} (t : g.pos.turn = .black)
    (l : Legal g.pos z) (u : unique g) (early : g.clock < 99)
    (h : Safe .black g) : ∃ b, Legal g.pos b ∧ Safe .black (g.next b) := by
  by_cases can : CanMate g.pos
  · have running := ChessCheckingMate.live l can u early
    cases h with
    | ended e _ => exact (running _ e).elim
    | claim _ _ cl _ => exact (no_claim u early cl).elim
    | move m _ _ legal child => exact ⟨m,legal,child⟩
    | reply _ eq _ _ => exact (eq t).elim
  · exact ⟨z,l,deadAfter l can⟩

def Branch (g : Game) (w : Move) (trade : Bool) :=
  ∃ b, Legal (g.next w).pos b ∧
    shape trade ((g.next w).next b).pos = true ∧ Safe .black ((g.next w).next b)

private theorem nextBranch {g : Game} {w z : Move} {trade : Bool}
    (wt : g.pos.turn = .white) (bt : (g.next w).pos.turn = .black)
    (lw : Legal g.pos w) (lb : Legal (g.next w).pos z)
    (u : unique g) (u' : unique (g.next w)) (e : g.clock < 99) (e' : (g.next w).clock < 99)
    (armyOK : ∀ b, Legal (play g.pos w) b → shape trade (play (play g.pos w) b) = true)
    (safe : Safe .black g) : Branch g w trade := by
  obtain ⟨b,legal,child⟩ := chooseBlack bt lb u' e' (followWhite wt lw u e safe)
  exact ⟨b,legal,armyOK b legal,child⟩

theorem necessary (h : ChessGenevaPawns.Uniform 2) :
    Branch ChessGenevaFourthA.actual ChessGenevaFourthA.chosen false ∨
    Branch ChessGenevaFourthB.actual ChessGenevaFourthB.chosen false ∨
    Branch ChessGenevaFourthC.actual ChessGenevaFourthC.chosen true := by
  obtain ⟨m,hm,safe⟩ := uniformC h
  simp only [keptC,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · left
    exact nextBranch (z := ⟨(1,7),(2,5),none⟩) rfl rfl ChessGenevaFourthA.optimal.1.1
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      ChessGenevaFourthA.inventory safe
  · right; left
    exact nextBranch (z := ⟨(4,6),(5,5),none⟩) rfl rfl ChessGenevaFourthB.optimal.1.1
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      ChessGenevaFourthB.inventory safe
  · right; right
    exact nextBranch (z := ⟨(5,7),(4,6),none⟩) rfl rfl ChessGenevaFourthC.optimal.1.1
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      ChessGenevaFourthC.inventory safe

#print axioms necessary
end ChessGenevaMaterialFrontier
