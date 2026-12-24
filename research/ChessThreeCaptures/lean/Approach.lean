import FortressReply
import Certificate

/-!
Approaching the settled position. If the opponent stays outside the region,
the defender plays Nc3, d3, Qd2, e3, Nf3 with the option of interchanging
the third and fourth moves. For Black we reflect ranks. We retain all game
history. The one-square pawn argument adapts ChessTwoCaptures/lean/Quiet.
-/
namespace Fortress.Approach
open OMA.S_wp_first_move_advantage_in_chess FirstCapture ChessMoveDecisions

private def pushPlan (d : Color) (b c : Board) (a s : Square) :=
  inside d a ∧ inside d s ∧ b a = some ⟨d,.pawn⟩ ∧ b s = none ∧
  a.1 = s.1 ∧ rankOf s = rankOf a + forward d ∧ s.2 ≠ lastRank d ∧
  rankDist a s ≠ 2 ∧ localEq d c (put b a s ⟨d,.pawn⟩)

private instance (d : Color) (b c : Board) (a s : Square) :
    Decidable (pushPlan d b c a s) := by
  unfold pushPlan
  infer_instance

private theorem push {d : Color} {b c : Board} {p : Position} {s a : Square}
    (t : p.turn = d) (fit : Fits d b p.board) (o : ok d c) (plan : pushPlan d b c a s) :
    let m : Move := ⟨a,s,none⟩
    Legal p m ∧ ¬ capture p m ∧ Fortress.Ready d c (play p m) := by
  obtain ⟨si,di,src,dst,file,step,off,short,result⟩ := plan
  rw [fit.eq _ si] at src
  rw [fit.eq _ di] at dst
  let m : Move := ⟨a,s,none⟩
  have board : (play p m).board = put p.board a s ⟨d,.pawn⟩ := by
    simp [m,play,src,dst,t,put,file]
  have post : Fits d c (play p m).board := by
    rw [board]
    constructor
    · intro x localX
      rw [result _ localX]
      unfold put
      by_cases ds : x = s
      · rw [ds,Function.update_self,Function.update_self]
      rw [Function.update_of_ne ds,Function.update_of_ne ds]
      by_cases ss : x = a
      · rw [ss,Function.update_self,Function.update_self]
      rw [Function.update_of_ne ss,Function.update_of_ne ss,fit.eq _ localX]
    · intro x far
      have ds : x ≠ s := fun e => far (e.symm ▸ di)
      have ss : x ≠ a := fun e => far (e.symm ▸ si)
      rw [put,Function.update_of_ne ds,Function.update_of_ne ss]
      exact fit.remote x far
  refine ⟨⟨?_,?_⟩,?_,congrArg Color.other t,?_,post,o⟩
  · refine ⟨⟨d,.pawn⟩,src,t.symm,?_,?_⟩
    · intro q e; change p.board s = some q at e; rw [dst] at e; cases e
    · change PawnMove p m
      rw [PawnMove,t,if_neg (show m.dst.2 ≠ lastRank d from off)]
      exact ⟨.inl ⟨by unfold fileOf; dsimp only [m]; rw [file],step,dst⟩,rfl⟩
  · rw [t]
    exact safe (one o post) (zone o post.eq) (blocked_congr post.eq o.2.2)
  · rintro (hit | ⟨_,diag⟩)
    · exact hit dst
    · exact diag file
  · simp [play,short]

/-- Number of quiet defensive moves played so far. The Boolean records
whether the e-pawn went first. Both orders converge after move four. -/
def formation (d : Color) (i : Nat) (e : Bool) : Board :=
  let b : Board := fun x =>
    if x.2 = homeRank d then some ⟨d,backRank x.1⟩
    else if x.2 = pawnRank d then some ⟨d,.pawn⟩ else none
  let c := put b (home d 1) (third d 2) ⟨d,.knight⟩
  let r := put c (row d 3) (third d 3) ⟨d,.pawn⟩
  let q := put r (home d 3) (row d 3) ⟨d,.queen⟩
  let f := put q (row d 4) (third d 4) ⟨d,.pawn⟩
  match i with
  | 0 => b
  | 1 => c
  | 2 => r
  | 3 => if e then put r (row d 4) (third d 4) ⟨d,.pawn⟩ else q
  | 4 => f
  | _ => put f (home d 6) (third d 5) ⟨d,.knight⟩

def action (d : Color) (i : Nat) (e : Bool) : Move × Kind :=
  let q : Move × Kind := (⟨home d 3,row d 3,none⟩,.queen)
  let pawn : Move × Kind := (⟨row d 4,third d 4,none⟩,.pawn)
  match i with
  | 0 => (⟨home d 1,third d 2,none⟩,.knight)
  | 1 => (⟨row d 3,third d 3,none⟩,.pawn)
  | 2 => if e then pawn else q
  | 3 => if e then q else pawn
  | _ => (⟨home d 6,third d 5,none⟩,.knight)

private def Plan (d : Color) (b c : Board) (m : Move) (k : Kind) :=
  ok d c ∧ m.promotion = none ∧
    (pushPlan d b c m.src m.dst ∨ waitPlan d b c m.src m.dst k)
private instance (d : Color) (b c : Board) (m : Move) (k : Kind) :
    Decidable (Plan d b c m k) := by unfold Plan; infer_instance

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem plans (d : Color) : ∀ i : Fin 5, ∀ e : Bool,
    Plan d (formation d i e) (formation d (i.val+1) e) (action d i e).1 (action d i e).2 := by
  cases d <;> decide +kernel

theorem advance {d : Color} {i : Nat} {e : Bool} {p : Position}
    (bound : i < 5) (t : p.turn = d) (fit : Fits d (formation d i e) p.board) :
    let m := (action d i e).1
    Legal p m ∧ ¬ capture p m ∧ Fortress.Ready d (formation d (i+1) e) (play p m) := by
  have run {m : Move} {k : Kind} (plan : Plan d (formation d i e) (formation d (i+1) e) m k) :
      Legal p m ∧ ¬ capture p m ∧ Fortress.Ready d (formation d (i+1) e) (play p m) := by
    obtain ⟨a,s,prom⟩ := m
    obtain ⟨o,pr,how⟩ := plan
    change prom = none at pr
    subst prom
    rcases how with pushHere | waitHere
    · exact push t fit o pushHere
    · exact waitMove t fit o waitHere
  exact run (plans d ⟨i,bound⟩ e)

private theorem initialFits (d : Color) :
    Fits d (formation d 0 false) initial.pos.board := by
  constructor
  · unfold localEq
    cases d <;> decide +kernel
  · unfold away
    cases d <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem firstOutside : ∀ m, Legal initial.pos m → ¬ inside .black m.dst := by
  decide +kernel

/-- Consult the choice function once, before the third defensive move.
True selects e3 before Qd2, false selects the opposite order. -/
def branch (choose : Position → Bool) (i : Nat) (e : Bool) (p : Position) :=
  if i = 2 then choose p else e

def playNext (d : Color) (choose : Position → Bool) (i : Nat) (e : Bool) (g : Game) :=
  g.next (action d i (branch choose i e g.pos)).1

/-- Reachable defensive turns along the prescribed opening, before any
opponent has entered the local region. Both intermediate games must be live. -/
inductive Visit (d : Color) (choose : Position → Bool) : Nat → Bool → Game → Prop where
  | white : d = .white → Visit d choose 0 false initial
  | black (m : Move) : d = .black → (∀ o, ¬ Ended initial o) → Legal initial.pos m →
      Visit d choose 0 false (initial.next m)
  | next {i e g} (m : Move) :
      Visit d choose i e g → i < 4 → (∀ o, ¬ Ended g o) →
      Legal g.pos (action d i (branch choose i e g.pos)).1 →
      (∀ o, ¬ Ended (playNext d choose i e g) o) →
      Legal (playNext d choose i e g).pos m → ¬ inside d m.dst →
      Visit d choose (i+1) (branch choose i e g.pos) ((playNext d choose i e g).next m)

/-- The only remaining obligation concerns the first entry after one
of the first four defensive moves. An entry need not be a capture. -/
def Early (d : Color) (choose : Position → Bool) : Prop :=
  ∀ i e g, Visit d choose i e g → i < 4 → (∀ o, ¬ Ended g o) →
    Legal g.pos (action d i (branch choose i e g.pos)).1 →
    let a := playNext d choose i e g
    (∀ o, ¬ Ended a o) → ∀ m, Legal a.pos m → inside d m.dst →
      stages d (if capture a.pos m then 2 else 3) (a.next m)

/-- All legal replies outside the region permit the next prescribed move.
After five such defensive moves the verified formation is reached. -/
theorem reduction (d : Color) (choose : Position → Bool) (early : Early d choose)
    (close : ∀ g : Game, Fortress.Ready d (formation d 5 false) g.pos → stages d 3 g) :
    stages d 3 initial := by
  have build (i : Nat) (e : Bool) (g : Game) (v : Visit d choose i e g)
      (bound : i < 5) (t : g.pos.turn = d)
      (fit : Fits d (formation d i e) g.pos.board) : stages d 3 g := by
    induction eq : 4 - i using Nat.strong_induction_on generalizing i e g with
    | h k ih =>
      let next := branch choose i e g.pos
      have pre : Fits d (formation d i next) g.pos.board := by
        by_cases third : i = 2
        · subst i
          exact fit
        · simpa only [next,branch,if_neg third] using fit
      obtain ⟨l,q,ready⟩ := advance bound t pre
      apply TwoCapture.ownStep t l
      intro live
      rw [if_neg q]
      by_cases last : i = 4
      · subst i
        exact close _ ready
      have lt : i < 4 := by omega
      let a := playNext d choose i e g
      have st : Fortress.Ready d (formation d (i+1) next) a.pos := ready
      change stages d 3 a
      apply TwoCapture.otherStep (fun z => opp d (st.turn.symm.trans z))
      intro m lm active
      by_cases entry : inside d m.dst
      · exact early i e g v lt live l active m lm entry
      obtain ⟨nc,post⟩ := outside st lm entry
      rw [if_neg nc]
      have back : (a.next m).pos.turn = d :=
        (congrArg Color.other st.turn).trans (opp2 d)
      have visit : Visit d choose (i+1) next (a.next m) :=
        .next m v lt live l active lm entry
      exact ih (4 - (i+1)) (by omega) _ _ _ visit (by omega) back post rfl
  cases d with
  | white => exact build 0 false initial (.white rfl) (by decide) rfl (initialFits .white)
  | black =>
    apply TwoCapture.otherStep (by decide)
    intro m l live
    have start : Fortress.Ready .black (formation .black 0 false) initial.pos :=
      ⟨rfl,rfl,initialFits .black,by decide +kernel⟩
    obtain ⟨nc,fit⟩ := outside start l (firstOutside m l)
    rw [if_neg nc]
    exact build 0 false _ (.black m rfl live l) (by decide) rfl fit

#print axioms firstOutside
#print axioms advance
#print axioms reduction
end Fortress.Approach
