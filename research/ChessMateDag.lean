import ChessClockBounded
import ChessE5Line
import ChessDefenseAdvance

/-! A rank-decreasing, position-indexed proof of bounded forced mate. Each
edge must match official play, and opponent nodes cover all legal moves. -/
namespace ChessMateDag
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions
open ChessCheckingMate ChessClockAttack ChessClockSearch

def Good (n : Nat) (p : Position) := ∀ k, k+n < 100 → test .black (n+1) p k = true

private theorem next_le (p : Position) (m : Move) (k : Nat) : nextClock p m k ≤ k+1 := by
  unfold nextClock
  split <;> omega

theorem leaf {p : Position} (turn : p.turn = .black) (check : InCheck p.board .black)
    (none : ChessSparseCandidates.allLegal p (fun _ => false) = true) : Good 0 p := by
  intro k _
  exact (ChessClockBounded.defender turn).mpr (.inl (isMate (turn ▸ check) none))

theorem pick {p q : Position} {m : Move} {n : Nat}
    (turn : p.turn = .white) (legal : Legal p m) (board : play p m = q)
    (sub : Good n q) : Good (n+1) p := by
  intro k hk
  apply (ChessClockBounded.attacker (by simp [turn] : p.turn ≠ .black)).mpr
  refine ⟨by omega,m,legal,?_⟩
  rw [board]
  exact sub _ (by have := next_le p m k; omega)

structure Edge where
  move : Move
  pos : Position
  depth : Nat

def matchesEdge (p : Position) (n : Nat) (e : Edge) : Bool :=
  decide (e.depth ≤ n) && ChessSafetyGraph.posEq (play p e.move) e.pos

inductive Children : List Edge → Prop where
  | nil : Children []
  | cons {e es} : Good e.depth e.pos → Children es → Children (e::es)

private theorem child {es : List Edge} {e : Edge} (hs : Children es) (mem : e ∈ es) :
    Good e.depth e.pos := by
  induction hs with
  | nil => cases mem
  | cons g _ ih =>
    rcases List.mem_cons.mp mem with rfl | rest
    · exact g
    · exact ih rest

theorem reply {p : Position} {sample : Move} (n : Nat) (es : List Edge)
    (turn : p.turn = .black) (legal : Legal p sample)
    (complete : ChessSparseCandidates.allLegal p (fun m => decide (m ∈ es.map Edge.move)) = true)
    (edges : es.all (matchesEdge p n) = true) (tree : Children es) : Good (n+1) p := by
  intro k hk
  apply (ChessClockBounded.defender turn).mpr
  refine Or.inr ⟨⟨by omega, sample,legal⟩,?_⟩
  intro m hm
  obtain ⟨e,inside,rfl⟩ := List.mem_map.mp (ChessFifthMoveBranches.covers complete hm)
  obtain ⟨d,eq⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp edges e inside)
  have short : e.depth ≤ n := of_decide_eq_true d
  have limit := next_le p e.move k
  refine ⟨by omega,?_⟩
  rw [ChessSafetyGraph.posEq_sound eq]
  exact ChessClockBounded.monotone (by omega : e.depth+1 ≤ n+1) (Nat.le_refl _)
    (child tree inside _ (by omega))

#print axioms reply
end ChessMateDag
