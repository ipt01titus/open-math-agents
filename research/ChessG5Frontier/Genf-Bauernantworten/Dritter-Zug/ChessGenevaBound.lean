import ChessGenevaRule
import ChessFiniteFrontier

/-! Conditional interface between the board-only searches and the official game.
The reflection lemma is reused from ChessPivotalNine in the earlier evidence package. -/
namespace ChessGenevaCover
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions ChessSparseCandidates
open ChessBoundedSearch ChessRankSwap ChessFiniteFrontier ChessPawnRepairs
open ChessGenevaKnights ChessGenevaPawns ChessClockAttack
open ChessClockSearch
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000
private theorem reflectTest (c : Color) (n : Nat) (p : Position) (k : Nat)
    (yes : test c n p k = true) : test c.other n (pos p) k = true := by
  induction n generalizing p k with
  | zero => contradiction
  | succ n ih =>
    by_cases turn : p.turn = c
    · have flipped : (pos p).turn = c.other := congrArg Color.other turn
      apply (ChessClockBounded.defender flipped).mpr
      rcases (ChessClockBounded.defender turn).mp yes with mate | ⟨⟨lim,m,leg⟩,all⟩
      · exact .inl (mateF mate)
      · refine .inr ⟨⟨lim,_,legalF leg⟩,?_⟩
        intro a ha
        obtain ⟨clk,child⟩ := all (mv a) (backLegal ha)
        have e := ih _ _ child
        rw [← playF,← clockF,mv2] at e
        rw [← clockF p (mv a),mv2] at clk
        exact ⟨clk,e⟩
    · have flipped : (pos p).turn ≠ c.other := fun h => turn (color_inj.mp h)
      obtain ⟨lim,m,hm,ch⟩ := (ChessClockBounded.attacker turn).mp yes
      apply (ChessClockBounded.attacker flipped).mpr
      refine ⟨lim,mv m,legalF hm,?_⟩
      rw [playF,clockF]; exact ih _ _ ch

private theorem holdMove {g : Game} {c : Color} {n : Nat} {m : Move}
    (t : g.pos.turn = c) (leg : Legal g.pos m) (h : Held c n (g.next m)) : Held c (n+1) g := by
  refine ⟨fun mat => (mat.2 ⟨m,leg⟩).elim,fun _ => ?_⟩
  rw [if_pos t]; exact .inr ⟨m,leg,h⟩
private theorem holdAll {g : Game} {c : Color} {n : Nat} (t : g.pos.turn ≠ c)
    (h : ∀ m, Legal g.pos m → Held c n (g.next m)) : Held c (n+1) g := by
  refine ⟨fun _ => t,fun _ => ?_⟩
  rw [if_neg t]; exact h


/-- Precisely the numerical premise checked on the selected replies. -/
def NoMate (f : Fin 8) (z : Move) (n : Nat) :=
  ∀ u, Legal opening.pos u → ∀ w, Legal (ChessPawnChain.fastEnd opening f u).pos w →
    ¬ BoardMate .black n ((line f u w).next (selectReply z w)).pos

theorem afterTwo {f : Fin 8} {z : Move} {n : Nat}
    (checked : ∀ u, Legal opening.pos u → testAt (ChessPawnChain.fastEnd opening f u).pos = true)
    (hd : z ∈ d7) (numerical : NoMate f z n) (u : Move) (lu : Legal opening.pos u) :
    test .black (n+2) (ChessPawnChain.fastEnd opening f u).pos 0 ≠ true := by
  intro yes
  have turn : (ChessPawnChain.fastEnd opening f u).pos.turn ≠ .black := by intro e; cases e
  obtain ⟨_,w,lw,forced⟩ := (ChessClockBounded.attacker turn).mp yes
  have t : (line f u w).pos.turn = .black := rfl
  have mem : selectReply z w ∈ ({k,z,q} : Finset Move) := by
    unfold selectReply
    split
    · simp
    · split <;> simp
  have l := (only_legal (checked _ lu) lw hd mem).mpr rfl
  rcases (ChessClockBounded.defender t).mp forced with mate | ⟨_,all⟩
  · exact mate.2 ⟨_,l⟩
  · exact numerical u lu w lw (boardNecessary (all _ l).2)

theorem bothSides {f : Fin 8} {z : Move} {n : Nat}
    (hf : Relevant f)
    (checked : ∀ u, Legal opening.pos u → testAt (ChessPawnChain.fastEnd opening f u).pos = true)
    (hd : z ∈ d7) (numerical : NoMate f z n) :
    Held .white (n+5) opening ∧ Held .black (n+4) opening := by
  have ok : ChessPawnChain.test opening f = true := by
    rcases hf with rfl | rfl
    · exact testC
    · exact testG
  obtain ⟨step,pairs⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨start,fast⟩ := Bool.and_eq_true_iff.mp step
  obtain ⟨leg,_⟩ := of_decide_eq_true start
  have prior := afterTwo checked hd numerical
  constructor
  · apply holdMove rfl leg
    apply holdAll (by intro e; cases e)
    intro v lv
    change Legal (ChessPawnChain.slow opening f).pos v at lv
    have pv := (allLegal_spec ..).mp pairs v lv
    have good : ChessPawnChain.pair opening f v = true := by simpa [lv] using pv
    obtain ⟨facts,same⟩ := Bool.and_eq_true_iff.mp good
    obtain ⟨lu,_,ls,_,zs⟩ := of_decide_eq_true facts
    apply holdMove rfl ls
    apply ChessClockBounded.holds
    change test .white (n+2) (ChessPawnChain.slowEnd opening f v).pos
        (ChessPawnChain.slowEnd opening f v).clock ≠ true
    rw [zs]
    intro yes
    have sw := (ChessClockBounded.respects (c := .white) (ChessFrontierSame.sound same)).mpr yes
    have back := reflectTest .white (n+2) _ 0 sw
    exact prior _ lu (by simpa only [pos2,Color.other] using back)
  · apply holdAll (by intro e; cases e)
    intro u lu
    apply holdMove rfl (of_decide_eq_true ((allLegal_spec ..).mp fast u lu))
    apply ChessClockBounded.holds
    intro yes
    exact prior u lu (ChessClockBounded.monotone (Nat.le_refl _) (Nat.zero_le _) yes)

#print axioms afterTwo
#print axioms bothSides
end ChessGenevaCover
