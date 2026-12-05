import ChessCyclicRows
import ChessRepetitionClock
import ChessGuardedLine

namespace ChessTacticalTree
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions
open ChessCheckingMate ChessSparseCandidates ChessSafetyGraph ChessRepetitionClock
open ChessBoundedSearch (nonloss)
open ChessRestart (Safe)

inductive Forced (c : Color) : Nat → Position → Prop where
  | mate {p n} : p.turn ≠ c → Checkmate p → Forced c n p
  | pick {p n} (m : Move) : p.turn = c → Legal p m → Forced c n (play p m) → Forced c (n+1) p
  | cover {p n} (a : Move) : p.turn ≠ c → Legal p a →
      (∀ m, Legal p m → Forced c n (play p m)) → Forced c (n+1) p

inductive Plan where
  | mate
  | row (es : List (Move × Position × Plan))

def check (c : Color) : Nat → Position → Plan → Bool
  | _,p,.mate => decide (p.turn ≠ c) && decide (InCheck p.board p.turn) && allLegal p (fun _ => false)
  | 0,_,.row _ => false
  | _+1,_,.row [] => false
  | n+1,p,.row (a :: rest) =>
    let edge := fun (e : Move × Position × Plan) => posEq (play p e.1) e.2.1 && check c n e.2.1 e.2.2
    decide (Legal p a.1) && (if p.turn = c then edge a else
      (a :: rest).all edge && allLegal p (fun m => (a :: rest).any (fun e => decide (e.1 = m))))

theorem sound (c : Color) (n : Nat) (p : Position) (plan : Plan)
    (yes : check c n p plan = true) : Forced c n p := by
  induction n generalizing p plan with
  | zero =>
    cases plan with
    | row => contradiction
    | mate =>
      simp only [check,Bool.and_eq_true,decide_eq_true_eq] at yes
      exact .mate yes.1.1 ⟨yes.1.2,fun ⟨m,l⟩ => Bool.noConfusion ((allLegal_spec ..).mp yes.2 m l)⟩
  | succ n ih =>
    cases plan with
    | mate =>
      simp only [check,Bool.and_eq_true,decide_eq_true_eq] at yes
      exact .mate yes.1.1 ⟨yes.1.2,fun ⟨m,l⟩ => Bool.noConfusion ((allLegal_spec ..).mp yes.2 m l)⟩
    | row es =>
      cases es with
      | nil => contradiction
      | cons a rest =>
        simp only [check,Bool.and_eq_true,decide_eq_true_eq] at yes
        have child (e : Move × Position × Plan)
            (eq : posEq (play p e.1) e.2.1 = true) (next : check c n e.2.1 e.2.2 = true) :
            Forced c n (play p e.1) := posEq_sound eq ▸ ih _ _ next
        by_cases turn : p.turn = c
        · rw [if_pos turn] at yes
          obtain ⟨l,ok⟩ := yes
          obtain ⟨eq,next⟩ := Bool.and_eq_true_iff.mp ok
          exact .pick a.1 turn l (child a eq next)
        · rw [if_neg turn] at yes
          obtain ⟨l,ok⟩ := yes
          obtain ⟨edges,all⟩ := Bool.and_eq_true_iff.mp ok
          apply Forced.cover a.1 turn l
          intro m hm
          obtain ⟨e,mem,eq⟩ := List.any_eq_true.mp ((allLegal_spec ..).mp all m hm)
          obtain rfl := of_decide_eq_true eq
          obtain ⟨same,nxt⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp edges e mem)
          exact child e same nxt

theorem possible {c n p} (h : Forced c n p) : CanMate p := by
  induction h with
  | mate _ mat => exact ⟨_,.refl,mat⟩
  | pick m _ l _ ih => exact step_mate l rfl ih
  | cover a _ l _ ih => exact step_mate l rfl (ih a l)

private theorem winner {c t : Color} (ne : t ≠ c) : winOf t.other = winOf c := by
  cases t <;> cases c <;> simp_all [Color.other]
private theorem good (c : Color) : nonloss c (winOf c) := by cases c <;> simp [nonloss,winOf,Color.other]

theorem safe {c n p} (h : Forced c n p) : ∀ g : Game, g.pos = p → Safe c g := by
  induction h with
  | mate turn mat =>
    rintro g rfl
    exact .ended (.inl ⟨mat,rfl⟩) (winner turn ▸ good c)
  | pick m turn l _ ih =>
    rintro g rfl
    by_cases fin : ∃ o, Ended g o
    · obtain ⟨o,fin⟩ := fin
      apply Guarantees.ended fin
      rcases fin with ⟨mat,_⟩ | ⟨_,rfl,_⟩
      · exact (mat.2 ⟨m,l⟩).elim
      · exact ChessRestart.draw_ok c
    · exact .move m (fun o ho => fin ⟨o,ho⟩) turn l (ih (g.next m) rfl)
  | cover a turn l _ ih =>
    rintro g rfl
    by_cases fin : ∃ o, Ended g o
    · obtain ⟨o,fin⟩ := fin
      apply Guarantees.ended fin
      rcases fin with ⟨mat,_⟩ | ⟨_,rfl,_⟩
      · exact (mat.2 ⟨a,l⟩).elim
      · exact ChessRestart.draw_ok c
    · exact .reply (fun o ho => fin ⟨o,ho⟩) turn (fun _ => ChessRestart.draw_ok c)
        (fun m hm => ih m hm (g.next m) rfl)

private theorem incr (g : Game) (m : Move) : (g.next m).clock ≤ g.clock+1 := by
  change (if _ then 0 else g.clock+1) ≤ g.clock+1
  split <;> simp

theorem winEarly {c n p} (h : Forced c n p) : ∀ g : Game, g.pos = p → Ready g → g.clock+n ≤ 7 →
    Guarantees c (fun o => o = winOf c) g := by
  induction h with
  | mate turn mat =>
    rintro g rfl _ _
    exact .ended (.inl ⟨mat,rfl⟩) (winner turn)
  | pick m turn l act ih =>
    rintro g rfl ok bound
    have nd := step_mate l rfl (possible act)
    have live := ChessGuardedLine.live_of l (fun d => d nd) (fun five => by
      have := repetition ok five; omega) (by omega)
    exact .move m live turn l (ih _ rfl (nextReady ok l) (by have := incr g m; omega))
  | cover a turn l act ih =>
    rintro g rfl ok bound
    have nd := step_mate l rfl (possible (act a l))
    have live := ChessGuardedLine.live_of l (fun d => d nd) (fun five => by
      have := repetition ok five; omega) (by omega)
    exact .reply live turn (fun cl => by have := claim ok cl; omega)
      (fun m hm => ih m hm _ rfl (nextReady ok hm) (by have := incr g m; omega))

#print axioms sound
#print axioms safe
#print axioms winEarly
end ChessTacticalTree
