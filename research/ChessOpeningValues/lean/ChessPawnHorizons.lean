import ChessPawnRepairs
import ChessClockBounded

/-! Transfer bounded defences to both colours in the ordinary initial position. -/
namespace ChessPawnHorizons
open OMA.S_wp_first_move_advantage_in_chess ChessPawnRepairs ChessPawnScores ChessClockSearch ChessBoundedSearch
open ChessClockAttack ChessRankSwap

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

set_option maxHeartbeats 9600000 in
set_option maxRecDepth 8192 in
private theorem checks : ∀ (f : File) (u : Opening), checkPair f u = true := by decide +kernel

theorem transfer (f : File) (n : Nat) (holds : ∀ u : Opening, test .black n (direct f u).pos 0 ≠ true) :
    Held .black (n+2) initial ∧ Held .white (n+3) initial := by
  have ds (u : Opening) : cell u (d f) = direct f u := by
    rw [cell_eq]; change ChessPairIndex.start (20*u.val + (singleIndex f+1)) = _; rw [← Nat.add_assoc]; rfl
  have ss (u : Opening) : cell (s f) u = slow f u := cell_eq ..
  constructor
  · apply holdAll (by intro h; cases h)
    intro m hm
    obtain ⟨u,rfl⟩ := whiteCovered m hm
    apply holdMove (m := blackMove (d f)) rfl (legal u (d f)).2
    change Held .black n (cell u (d f))
    rw [ds]
    apply ChessClockBounded.holds
    have ok := of_decide_eq_true (Bool.and_eq_true_iff.mp (checks f u)).1
    rw [ok.1]; exact holds u
  · apply holdMove (m := whiteMove (s f)) rfl (legal (s f) 0).1
    apply holdAll (by intro h; cases h)
    intro m hm
    obtain ⟨u,rfl⟩ := blackCovered (s f) m hm
    change Held .white (n+1) (cell (s f) u)
    rw [ss]
    obtain ⟨check,same⟩ := Bool.and_eq_true_iff.mp (checks f u)
    obtain ⟨_,turn,_,leg,zero⟩ := of_decide_eq_true check
    apply holdMove turn leg
    apply ChessClockBounded.holds
    rw [zero]
    intro win
    have mirrored := (ChessClockBounded.respects (c := .white) (ChessFrontierSame.sound same)).mpr win
    have returned := reflectTest .white n _ 0 mirrored
    exact holds u (by simpa only [pos2, Color.other] using returned)

/-- The extra final unit of `Held` inspects checkmate at the last board. -/
theorem throughNine (holds : ∀ u : Opening, test .black 16 (direct 4 u).pos 0 ≠ true) :
    Held .black 18 initial ∧ Held .white 19 initial := transfer 4 16 holds
#print axioms transfer
#print axioms throughNine
end ChessPawnHorizons
