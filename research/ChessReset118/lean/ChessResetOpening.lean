import ChessResetBlocks

/-! Initial position checks for the local test. Credit: @ipt01titus.
Use a strict boundary which still checks mate on the final reset.
-/
namespace ChessResetOpening
open OMA.S_wp_first_move_advantage_in_chess ChessResetBlocks
open ChessExecutable ChessMoveDecisions

def Ends (d : Color) (p : Position) := p.turn = d → ¬ Checkmate p

def go (d : Color) : Move :=
  match d with
  | .white => ⟨(4,1),(4,2),none⟩
  | .black => ⟨(4,6),(4,5),none⟩

def follow (d : Color) : Move :=
  match d with
  | .white => ⟨(3,1),(3,2),none⟩
  | .black => ⟨(3,6),(3,5),none⟩

set_option maxHeartbeats 16000000
set_option maxRecDepth 65536

theorem white_first : Legal initial.pos (go .white) ∧ Reset initial.pos (go .white) := by
  decide +kernel

theorem white_next :
    ∀ m, Legal (play initial.pos (go .white)) m →
      let q := play (play initial.pos (go .white)) m
      Legal q (follow .white) ∧ Reset q (follow .white) := by
  decide +kernel

theorem black_first :
    ∀ u, Legal initial.pos u →
      Legal (play initial.pos u) (go .black) ∧ Reset (play initial.pos u) (go .black) := by
  decide +kernel

theorem black_next :
    ∀ u, Legal initial.pos u → ¬ Reset initial.pos u →
      ∀ m, Legal (play (play initial.pos u) (go .black)) m →
        let q := play (play (play initial.pos u) (go .black)) m
        Legal q (follow .black) ∧ Reset q (follow .black) := by
  decide +kernel

theorem other {d : Color} {p : Position} (t : p.turn = d) (m : Move) :
    (play p m).turn ≠ d := by
  change p.turn.other ≠ d
  rw [t]
  cases d <;> decide

theorem take {d : Color} {S : Position → Prop} {p : Position} {m : Move}
    (n : Nat) (t : p.turn = d) (l : Legal p m) (r : Reset p m)
    (s : S (play p m)) : Block d S (n+1) p := by
  rw [Block,if_pos t]
  exact ⟨fun _ mat => mat.2 ⟨m,l⟩,fun _ => ⟨m,l,by rwa [Edge,if_pos r]⟩⟩

theorem second {d : Color} {p : Position} (t : p.turn ≠ d)
    (h : ∀ m, Legal p m → Legal (play p m) (follow d) ∧ Reset (play p m) (follow d)) :
    layers d (Ends d) 1 p := by
  rw [layers, layers, Block, if_neg t]
  refine ⟨fun e => (t e).elim,fun _ m l => ?_⟩
  obtain ⟨leg,zero⟩ := h m l
  have turn : (play p m).turn = d := by
    change p.turn.other = d
    revert t; cases p.turn <;> cases d <;> decide
  unfold Edge
  split
  · exact fun _ mat => mat.2 ⟨_,leg⟩
  · exact take 98 turn leg zero (fun e => (other turn _ e).elim)

theorem white_two : layers .white (Ends .white) 2 initial.pos := by
  rw [layers]
  exact take 99 rfl white_first.1 white_first.2 (second (other rfl _) white_next)

theorem black_two : layers .black (Ends .black) 2 initial.pos := by
  have t : initial.pos.turn ≠ .black := by decide
  rw [layers,Block,if_neg t]
  refine ⟨fun e => (t e).elim,fun _ u l => ?_⟩
  obtain ⟨leg,zero⟩ := black_first u l
  have turn : (play initial.pos u).turn = .black := rfl
  unfold Edge
  split
  · rw [layers,layers]
    exact take 99 turn leg zero (fun e => (other turn _ e).elim)
  · next quiet => exact take 98 turn leg zero (second (other turn _) (black_next u l quiet))

#print axioms white_two
#print axioms black_two
end ChessResetOpening
