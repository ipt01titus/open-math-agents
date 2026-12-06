import ChessFastFrontier
import ChessClockBounded

/-! Lift a table of bounded mate exclusions by the exact length of a certified opening policy. -/
namespace ChessFiniteFrontier
open OMA.S_wp_first_move_advantage_in_chess ChessOpeningFrontier ChessClockSearch ChessMoveDecisions ChessSafetyGraph ChessSparseCandidates

def shape : Nat → Tree → Bool
  | 0,.leaf _ => true
  | n+1,.node edges => edges.all (fun e => shape n e.2.2)
  | _,_ => false

def Excludes (c : Color) (base : Nat) (table : Table) :=
  ∀ i p k, table i = some (p,k) → test c base p k ≠ true

theorem bound (c : Color) (base : Nat) (table : Table) (owed : Excludes c base table)
    (depth : Nat) (p : Position) (k : Nat) (tree : Tree) (sh : shape depth tree = true)
    (ok : verify c table depth p k tree = true) : test c (base+depth) p k ≠ true := by
  induction depth generalizing p k tree with
  | zero =>
    cases tree with
    | node es => contradiction
    | leaf i =>
      simp only [verify] at ok
      split at ok
      · contradiction
      · rename_i q j hit
        obtain ⟨le,same⟩ := Bool.and_eq_true_iff.mp ok
        intro yes
        have eq := ChessClockBounded.respects (c := c) (n := base) (k := j) (of_decide_eq_true same)
        exact owed i q j hit (eq.mpr (ChessClockBounded.monotone (Nat.le_refl base) (of_decide_eq_true le) yes))
  | succ n ih =>
    cases tree with
    | leaf i => contradiction
    | node es =>
      cases es with
      | nil => contradiction
      | cons a rest =>
        simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
        have leg := ok.1
        have next (e : Move × Position × Tree) (mem : e ∈ a::rest)
            (same : posEq (play p e.1) e.2.1 = true)
            (hit : verify c table n e.2.1 (clockAfter p k e.1) e.2.2 = true) :
            test c (base+n) (play p e.1) (ChessClockAttack.nextClock p e.1 k) ≠ true := by
          have child := ih e.2.1 (clockAfter p k e.1) e.2.2 (List.all_eq_true.mp sh e mem) hit
          rw [← posEq_sound same] at child
          exact child
        by_cases turn : p.turn = c
        · rw [if_pos turn] at ok
          obtain ⟨eq,hit⟩ := Bool.and_eq_true_iff.mp ok.2
          intro yes
          rcases (ChessClockBounded.defender turn).mp yes with mat | ⟨_,all⟩
          · exact mat.2 ⟨_,leg⟩
          · exact next a List.mem_cons_self eq hit (all _ leg).2
        · rw [if_neg turn] at ok
          obtain ⟨edges,all⟩ := Bool.and_eq_true_iff.mp ok.2
          intro yes
          obtain ⟨_,m,hm,child⟩ := (ChessClockBounded.attacker turn).mp yes
          obtain ⟨e,mem,matchMove⟩ := List.any_eq_true.mp ((allLegal_spec ..).mp all m hm)
          obtain rfl := of_decide_eq_true matchMove
          obtain ⟨eq,hit⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp edges e mem)
          exact next e mem eq hit child

/-- Unrestricted board-only mate search. Defender draw claims and automatic draws may only reduce an attack. -/
def BoardMate (c : Color) : Nat → Position → Prop
  | 0,_ => False
  | n+1,p => if p.turn = c then Checkmate p ∨ ((∃ m, Legal p m) ∧ ∀ m, Legal p m → BoardMate c n (play p m))
             else ∃ m, Legal p m ∧ BoardMate c n (play p m)

theorem boardNecessary {c : Color} {n : Nat} {p : Position} {k : Nat} (yes : test c n p k = true) : BoardMate c n p := by
  induction n generalizing p k with
  | zero => contradiction
  | succ n ih =>
    by_cases turn : p.turn = c
    · rw [BoardMate,if_pos turn]
      rcases (ChessClockBounded.defender turn).mp yes with mat | ⟨⟨_,has⟩,all⟩
      · exact .inl mat
      · exact .inr ⟨has,fun m hm => ih (all m hm).2⟩
    · rw [BoardMate,if_neg turn]
      obtain ⟨_,m,hm,ch⟩ := (ChessClockBounded.attacker turn).mp yes
      exact ⟨m,hm,ih ch⟩

#print axioms boardNecessary
#print axioms bound
end ChessFiniteFrontier
