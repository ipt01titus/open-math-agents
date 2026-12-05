import ChessMasterOpeningHistory

namespace ChessOrderProof
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessIrreversible
open ChessReachableHistory ChessCompactSearch

/-- Move lists are in reverse chronological order so prefixes share their proofs. -/
def game : List Move → Game
  | [] => initial
  | m::ms => (game ms).next m

def legalLine : List Move → Prop
  | [] => True
  | m::ms => legalLine ms ∧ Legal (game ms).pos m

structure Link (ms : List Move) (g : Game) : Prop where
  past : Past g
  agrees : Agrees (game ms) g
  legal : legalLine ms

theorem start : Link [] initial := ⟨initial_past,⟨rfl,rfl,fun _ _ => rfl⟩,trivial⟩

theorem step {ms g m q} (h : Link ms g) (legal : Legal g.pos m)
    (eq : ChessCompactSearch.next g m = q) : Link (m::ms) q := by
  subst q
  have real : Legal (game ms).pos m := h.agrees.pos ▸ legal
  have a := h.agrees.next m real
  have b := next_agrees h.past legal
  refine ⟨next_past h.past legal, ⟨a.pos.trans b.pos,a.clock.trans b.clock,?_⟩,h.legal,real⟩
  intro p reach
  exact (a.seen p reach).trans (b.seen p (a.pos ▸ reach))

theorem same {a b rep} (h : Link a rep) (k : Link b rep) (c : Color) (P : Outcome → Prop) :
    Guarantees c P (game a) ↔ Guarantees c P (game b) :=
  (h.agrees.guarantees c P).trans (k.agrees.guarantees c P).symm

theorem nextPos {g : Game} {m q} {clock : Nat} (board : ChessSafetyGraph.posEq (play g.pos m) q = true)
    (clk : (g.next m).clock = clock) : ChessCompactSearch.next g m =
      ⟨q,clock,if clock = 0 then [] else g.pos::g.earlier⟩ := by
  by_cases zero : clock = 0 <;> simp only [ChessCompactSearch.next,clk,zero,↓reduceIte] <;>
    exact ChessGuardedLine.eqGame (ChessSafetyGraph.posEq_sound board) (by first | exact clk | rfl) rfl
end ChessOrderProof
