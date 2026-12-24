import BlackH2
import EarlyReply

/-! Exact logical interface of the finite survival search. No assumption
about any external run is used for the three-move result. -/
namespace BlackH2
open OMA.S_wp_first_move_advantage_in_chess FirstCapture TwoCapture
open ChessBoundedSearch

/-- Count White moves. Ignore all draw mechanisms except a lack of moves.
Only apply at a White-to-move position. -/
def Survives : Nat → Position → Prop
  | 0, _ => True
  | n+1, p => ∀ m, Legal p m → ¬ Checkmate (play p m) ∧
      ((∃ r, Legal (play p m) r) →
        ∃ r, Legal (play p m) r ∧ Survives n (play (play p m) r))

theorem implies_held {n : Nat} {g : Game} (turn : g.pos.turn = .white)
    (ok : Survives n g.pos) : Held .black (2*n+1) g := by
  induction n generalizing g with
  | zero =>
    simp [Held,turn]
  | succ n ih =>
    rw [Nat.mul_succ,Held]
    refine ⟨fun _ => by rw [turn]; decide,?_⟩
    intro _
    rw [if_neg (show g.pos.turn ≠ .black by rw [turn]; decide)]
    intro m l
    rw [Survives] at ok
    obtain ⟨safe,reply⟩ := ok m l
    have t : (g.next m).pos.turn = .black := congrArg Color.other turn
    rw [Held]
    refine ⟨fun mat => (safe mat).elim,?_⟩
    intro active
    rw [if_pos t]
    have has : ∃ r, Legal (g.next m).pos r := by
      by_contra absent
      have noCheck : ¬ InCheck (g.next m).pos.board (g.next m).pos.turn :=
        fun check => safe ⟨check,absent⟩
      exact active.2.1 ⟨noCheck,absent⟩
    obtain ⟨r,lr,more⟩ := reply has
    exact .inr ⟨r,lr,ih (congrArg Color.other t) more⟩

theorem finite_test (h : Survives 10 initial.pos) : Held .black 21 initial :=
  implies_held rfl h

private theorem answered {p : Position} {m r : Move} {n : Nat}
    (l : Legal (play p m) r) (more : Survives n (play (play p m) r)) :
    ¬ Checkmate (play p m) ∧ ((∃ s, Legal (play p m) s) →
      ∃ s, Legal (play p m) s ∧ Survives n (play (play p m) s)) :=
  ⟨fun mat => mat.2 ⟨r,l⟩,fun _ => ⟨r,l,more⟩⟩

private theorem after_setup {p : Position} (st : StartPos .black p) : Survives 1 p := by
  have state := TwoCapture.init st
  rw [Survives]
  intro m l
  by_cases near : TwoCapture.inside .black m.dst
  · obtain ⟨hit,openSq,_⟩ := inbound state l near
    have trig : trigger .black 0 false m.dst := by
      exact ⟨near,noKing state l,openSq,fun late => by contradiction,
        fun stop => by have := stop.1; contradiction⟩
    obtain ⟨legal,_⟩ := TwoCapture.take hit (table _ _ _ _ trig).1
    exact answered legal trivial
  · obtain ⟨_,fit⟩ := outside state l near
    have turn : (play p m).turn = .black := congrArg Color.other state.turn
    obtain ⟨r,w,j,leg,_⟩ := quiet turn fit
    exact answered leg trivial

theorem three_white_moves : Survives 3 initial.pos := by
  rw [Survives]
  intro m l
  refine answered (black_ready m l).2.2.1 ?_
  rw [Survives]
  intro r lr
  have ans := black_setup m l r lr
  unfold answer at ans
  split at ans
  · rename_i cap
    refine answered ans.1 ?_
    have none := early_cert m l r lr cap
    rw [Survives]
    intro x lx
    refine ⟨fun mat => none x lx mat.1,?_⟩
    rintro ⟨reply,valid⟩
    exact ⟨reply,valid,trivial⟩
  · exact answered ans.1 (after_setup ans.2.2)

theorem seven_positions : Held .black 7 initial :=
  implies_held rfl three_white_moves

#print axioms seven_positions
#print axioms finite_test
end BlackH2
