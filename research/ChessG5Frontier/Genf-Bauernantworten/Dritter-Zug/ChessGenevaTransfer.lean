import ChessGenevaCover

namespace ChessGenevaCover
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions ChessSparseCandidates
open ChessRestart ChessCheckingMate ChessPawnChain ChessGenevaKnights ChessGenevaPawns
open ChessGenevaMaterial ChessPawnRepairs
set_option maxHeartbeats 150000000
set_option maxRecDepth 22000

def witnessA : Move := ⟨(0,1),(0,2),none⟩
def witnessH : Move := ⟨(7,1),(7,2),none⟩

private theorem hasThird {f : Fin 8} (hf : Relevant f) (u : Move) (l : Legal opening.pos u) :
    Legal (fastEnd opening f u).pos witnessA ∨ Legal (fastEnd opening f u).pos witnessH := by
  have cert : allLegal opening.pos (fun v =>
      decide (Legal (play (play opening.pos v) (blackMove (d f))) witnessA ∨
              Legal (play (play opening.pos v) (blackMove (d f))) witnessH)) = true := by
    rw [ChessGenevaKnights.actual]
    rcases hf with rfl | rfl <;> decide +kernel
  exact of_decide_eq_true ((allLegal_spec ..).mp cert u l)

theorem toUniform {S : Finset Move} {f : Fin 8} (hf : Relevant f) (c : Cover f S) :
    Uniform f := by
  intro u l
  have all : ∀ w, Legal (fastEnd opening f u).pos w →
      Safe .black ((fastEnd opening f u).next w) := by
    intro w lw
    obtain ⟨b,_,lb,s⟩ := c u l w lw
    exact pick rfl lb s
  rcases hasThird hf u l with l' | l'
  · exact face (by intro h; cases h) l' all
  · exact face (by intro h; cases h) l' all

theorem openGame {S : Finset Move} {f : Fin 8} (hf : Relevant f) (c : Cover f S) :
    Safe .white opening ∧ Safe .black opening := by
  have h := toUniform hf c
  rcases hf with rfl | rfl
  · exact drawFromEither (.inl h)
  · exact drawFromEither (.inr h)

/-- Remaining hypotheses are the other 18 first moves and the e3 e6 centre. -/
theorem initialFromCover {S : Finset Move} {f : Fin 8} (hf : Relevant f) (c : Cover f S)
    (other : ∀ m, Legal initial.pos m → m ≠ whiteMove (s 4) → m ≠ whiteMove (d 4) →
      Safe .black (fastEnd initial 4 m))
    (middle : Safe .white (centre initial 4) ∧ Safe .black (centre initial 4)) :
    type_of% @OMA.S_wp_first_move_advantage_in_chess.main := by
  apply pivot rfl ChessIrreversible.initial_past ChessChainE.check0 _ middle
  intro m hm hs
  by_cases eq : m = whiteMove (d 4)
  · subst m; exact (openGame hf c).2
  · exact other m hm hs eq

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

def trade := ChessGenevaFourthC.actual.next ChessGenevaFourthC.chosen
def captures : List Move := [⟨(6,7),(4,6),none⟩,⟨(5,7),(4,6),none⟩,⟨(4,7),(4,6),none⟩]

theorem recaptures (b : Move) : Legal trade.pos b ↔ b ∈ captures := by
  have pos : trade.pos = ChessGenevaFourthC.mid := by
    change play ChessGenevaFourthC.actual.pos ChessGenevaFourthC.chosen = _
    rw [ChessGenevaFourthC.boardEq,ChessGenevaFourthC.stepEq]
  rw [pos]
  have all : allLegal ChessGenevaFourthC.mid (fun m => decide (m ∈ captures)) = true := by decide +kernel
  have ok : captures.all (fun m => decide (Legal ChessGenevaFourthC.mid m)) = true := by decide +kernel
  exact ⟨fun h => of_decide_eq_true ((allLegal_spec ..).mp all b h),
    fun h => of_decide_eq_true (List.all_eq_true.mp ok b h)⟩

theorem threeInsteadOf49 {S : Finset Move} (c : Cover 2 S) (small : S.card ≤ 3) :
    ∃ b ∈ captures, shape true (trade.next b).pos = true ∧ Safe .black (trade.next b) := by
  have safe : Safe .black ChessGenevaFourthC.actual := (rigid (.inl rfl) c small).2.2.1
  have after : Safe .black trade :=
    followWhite rfl ChessGenevaFourthC.optimal.1.1 (by decide +kernel) (by decide +kernel) safe
  have legal : Legal trade.pos ⟨(5,7),(4,6),none⟩ := (recaptures _).mpr (by decide +kernel)
  obtain ⟨b,l,child⟩ := chooseBlack rfl legal (by decide +kernel) (by decide +kernel) after
  exact ⟨b,(recaptures b).mp l,ChessGenevaFourthC.inventory b l,child⟩

#print axioms toUniform
#print axioms openGame
#print axioms initialFromCover
#print axioms recaptures
#print axioms threeInsteadOf49
end ChessGenevaCover
