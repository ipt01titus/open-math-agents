import Layout
import NoHit
import Forbidden
import Early

/-! Local effects of an opposing move. Credit: @ipt01titus. -/
namespace TwoCapture
open OMA.S_wp_first_move_advantage_in_chess
open FirstCapture (lone capture opposite opp2)

structure Hit (d : Color) (b : Board) (p : Position) (s : Square) : Prop where
  turn : p.turn = d
  here : inside d s
  same : ∀ x, inside d x → x ≠ s → b x = p.board x
  remote : away d p.board
  enemy : ∃ pc, p.board s = some pc ∧ pc.color = d.other
  king : FirstCapture.lone d p.board

variable {d : Color} {v : Mode} {i : Bool} {p : Position} {m : Move}

private theorem preserveAway (w : State d v i p) (l : Legal p m) :
    away d (play p m).board := by
  intro x out eq
  cases h : (play p m).board x with
  | none => rw [h] at eq; contradiction
  | some pc =>
    rw [h,Option.map_some] at eq
    have old := oldFriend w.turn w.ep l h (Option.some.inj eq)
    exact w.fit.remote x out (by rw [old,Option.map_some]; exact eq)

private theorem localSame (w : State d v i p) (l : Legal p m) :
    ∀ x, inside d x → x ≠ m.dst → shell d v i x = (play p m).board x := by
  intro x hn ne
  rw [w.fit.eq x hn]
  cases h : p.board x with
  | none => exact (empty w.turn w.ep l (near_of hn) h ne).symm
  | some pc =>
    have col : pc.color = d := by
      by_contra neq
      exact zone (shell_ok d v i) w.fit.eq x pc h (opposite neq) hn
    obtain ⟨c,k⟩ := pc
    change c = d at col
    subst c
    exact (persist w.turn w.ep l (near_of hn) h ne).symm

theorem inbound (w : State d v i p) (l : Legal p m) (n : inside d m.dst) :
    Hit d (shell d v i) (play p m) m.dst ∧ ¬ shut d (shell d v i) m.dst ∧
    (FirstCapture.capture p m ↔ shell d v i m.dst ≠ none) := by
  refine ⟨⟨?_,n,localSame w l,preserveAway w l,arrived w.turn w.ep l (near_of n),?_⟩,?_,?_⟩
  · exact (congrArg Color.other w.turn).trans (opp2 d)
  · intro x e
    exact one (shell_ok d v i) w.fit x (oldFriend w.turn w.ep l e rfl)
  · intro shutHere
    exact forbidden w.turn l (zone (shell_ok d v i) w.fit.eq) (shut_congr w.fit.eq shutHere)
  · rw [w.fit.eq _ n]
    exact hits w.turn w.ep l

theorem outside (w : State d v i p) (l : Legal p m) (n : ¬ inside d m.dst) :
    ¬ FirstCapture.capture p m ∧ Fits d (shell d v i) (play p m).board := by
  refine ⟨?_,⟨?_,preserveAway w l⟩⟩
  · intro take
    have notEmpty := (hits w.turn w.ep l).mp take
    obtain ⟨_,_,_,different,_⟩ := l.1
    cases e : p.board m.dst with
    | none => exact notEmpty e
    | some pc =>
      have col : pc.color = d := by
        by_contra neq
        exact different pc e ((opposite neq).trans w.turn.symm)
      exact w.fit.remote _ n (by rw [e,Option.map_some,col])
  · intro x hn
    exact localSame w l x hn (fun eq => n (eq ▸ hn))

theorem benign (w : State d v i p) (l : Legal p m)
    (h : Hit d (shell d v i) (play p m) m.dst)
    (u : harmless d (shell d v i) m.dst (exposed v && decide (double d m.dst))) :
    ¬ Checkmate (play p m) := by
  have localEnemy : ∀ a pc, (play p m).board a = some pc → pc.color = d.other →
      inside d a → a = m.dst := by
    intro a pc eq col hn
    by_contra ne
    exact (shell_ok d v i).1 a hn (by rw [h.same a hn ne,eq,Option.map_some,col])
  have full : (play p m).board m.dst ≠ none := by
    obtain ⟨pc,e,_⟩ := h.enemy
    rw [e]
    simp
  have noJump : (exposed v && decide (double d m.dst)) = true →
      (play p m).board m.dst ≠ some ⟨d.other,.knight⟩ := by
    intro cond
    obtain ⟨exp,land⟩ := Bool.and_eq_true_iff.mp cond
    exact noKnight w.turn w.ep l (w.clear exp) (of_decide_eq_true land)
  have noCheck := safeExcept h.king localEnemy
    (blocked_except h.same full (shell_ok d v i).2.2)
    (notReach (harmless_congr h.same u) noJump)
  intro mate
  have check := mate.1
  rw [h.turn] at check
  exact noCheck check

#print axioms inbound
#print axioms outside
#print axioms benign
end TwoCapture
