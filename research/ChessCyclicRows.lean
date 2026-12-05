import ChessMasterMaterial

namespace ChessCyclicRows
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessBareKing
open ChessBoundedSearch ChessRestart ChessSparseCandidates ChessSafetyGraph

structure Arrow where
  move : Move
  target : Option Nat

def edge (pos : Nat → Position) (size : Nat) (c : Color) (p : Position) (e : Arrow) :=
  match e.target with
  | none => bareTest c.other (play p e.move).board
  | some i => decide (i < size) && posEq (play p e.move) (pos i)

def check (pos : Nat → Position) (size : Nat) (c : Color) (p : Position) (arrows : List Arrow) :=
  match arrows with
  | [] => allLegal p (fun _ => false) && decide (p.turn ≠ c ∨ ¬ InCheck p.board p.turn)
  | a :: rest =>
    let es := a :: rest
    if p.turn = c then es.any (fun e => decide (Legal p e.move) && edge pos size c p e)
    else decide (Legal p a.move) && es.all (edge pos size c p) &&
      allLegal p (fun m => es.any (fun e => decide (e.move = m)))

theorem sound {pos : Nat → Position} {size} {c : Color} {arrows : Nat → List Arrow}
    (pass : ∀ i, i < size → check pos size c (pos i) (arrows i) = true)
    {i g} (bound : i < size) (same : g.pos = pos i) : ChessRestart.Safe c g := by
  have invariant (n : Nat) : ∀ j, j < size → ∀ x : Game, x.pos = pos j → Held c n x := by
    induction n with
    | zero => intro _ _ _ _; trivial
    | succ n ih =>
      intro j jb x xeq
      have valid := pass j jb
      rw [← xeq] at valid
      have child (e : Arrow) (leg : Legal x.pos e.move) (ok : edge pos size c x.pos e = true) :
          Held c n (x.next e.move) := by
        cases e with
        | mk m target =>
          cases target with
          | none => exact necessary c _ (checked_successor leg c ok)
          | some k =>
            obtain ⟨less,eq⟩ := Bool.and_eq_true_iff.mp ok
            exact ih k (of_decide_eq_true less) _ (posEq_sound eq)
      cases edges : arrows j with
      | nil =>
        rw [edges,check] at valid
        obtain ⟨no,ok⟩ := Bool.and_eq_true_iff.mp valid
        have empty : ¬ ∃ m, Legal x.pos m := fun ⟨m,l⟩ => Bool.noConfusion ((allLegal_spec ..).mp no m l)
        by_cases attack : InCheck x.pos.board x.pos.turn
        · have neq := (of_decide_eq_true ok).resolve_right (fun na => na attack)
          have fin : Ended x (winOf x.pos.turn.other) := .inl ⟨⟨attack,empty⟩,rfl⟩
          apply ended_held _ _ fin
          cases col : x.pos.turn <;> cases c <;> simp_all [nonloss,winOf,Color.other]
        · exact ended_held _ _ (.inr ⟨fun mat => attack mat.1,rfl,.inl ⟨attack,empty⟩⟩) (draw_ok c)
      | cons a rest =>
        rw [edges,check] at valid
        by_cases turn : x.pos.turn = c
        · simp only [turn,if_true] at valid
          obtain ⟨e,_,v⟩ := List.any_eq_true.mp valid
          obtain ⟨l,ok⟩ := Bool.and_eq_true_iff.mp v
          have legal := of_decide_eq_true l
          exact (Step.pick turn legal (child e legal ok)).bound
        · simp only [if_neg turn,Bool.and_eq_true,decide_eq_true_eq] at valid
          obtain ⟨⟨legal,all⟩,cover⟩ := valid
          apply Step.bound (Step.cover turn legal ?_)
          intro m hm
          obtain ⟨e,mem,eq⟩ := List.any_eq_true.mp ((allLegal_spec ..).mp cover m hm)
          obtain rfl := of_decide_eq_true eq
          exact child e hm (List.all_eq_true.mp all e mem)
  exact (exact_at c g).mpr (invariant _ i bound g same)
#print axioms sound
end ChessCyclicRows
