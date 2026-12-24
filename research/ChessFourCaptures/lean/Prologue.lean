import FortressReply
import Certificate

/-!
Approach to a four-capture candidate. The opening is expressed relative
to the defender. The entire first three ranks form the protected region.
The 22-square geometry of ChessThreeCaptures suffices for king safety.
We separately preserve the two empty wing squares. The one-square pawn
lemma is adapted from ChessThreeCaptures/lean/Approach.lean.
-/
namespace FourCapture
open OMA.S_wp_first_move_advantage_in_chess FirstCapture ChessMoveDecisions Fortress

local instance (d : Color) (s : Square) : Decidable (near d s) := by
  unfold near; infer_instance

/-- All 24 protected squares agree and all friendly pieces are local. -/
def matchesBoard (d : Color) (b c : Board) :=
  (∀ x, near d x → b x = c x) ∧ (∀ x, ¬ near d x → (c x).map Piece.color ≠ some d)

def wings (d : Color) (b : Board) :=
  ∀ x, near d x → ¬ inside d x → b x = none
instance (d : Color) (b : Board) : Decidable (wings d b) := by
  unfold wings; infer_instance

private theorem matching {d : Color} {b c : Board} (fit : Fits d b c)
    (base : wings d b) (other : wings d c) : matchesBoard d b c := by
  refine ⟨?_,fun x far => fit.remote x (fun h => far (near_of h))⟩
  intro x hn
  by_cases h : inside d x
  · exact fit.eq _ h
  · exact (base _ hn h).trans (other _ hn h).symm

private theorem retain {d : Color} {p : Position} {m : Move}
    (t : p.turn = d) (h : wings d p.board) (u : inside d m.dst)
    (k : m.src ≠ home d 4) : wings d (play p m).board := by
  intro x n out
  have ne : x ≠ m.dst := fun e => out (e.symm ▸ u)
  have old := h x n out
  simp only [play,t,show m.src ≠ (4,homeRank d) from k,
    false_and,and_false,if_false]
  split
  · by_cases eq : x = (m.dst.1, m.src.2)
    · rw [eq,Function.update_self]
    rw [Function.update_of_ne eq,Function.update_of_ne ne]
    by_cases a : x = m.src
    · rw [a,Function.update_self]
    rwa [Function.update_of_ne a]
  · rw [Function.update_of_ne ne]
    by_cases a : x = m.src
    · rw [a,Function.update_self]
    rwa [Function.update_of_ne a]

def pushPlan (d : Color) (b c : Board) (a s : Square) :=
  inside d a ∧ inside d s ∧ b a = some ⟨d,.pawn⟩ ∧ b s = none ∧
  a.1 = s.1 ∧ rankOf s = rankOf a + forward d ∧ s.2 ≠ lastRank d ∧
  rankDist a s ≠ 2 ∧ localEq d c (put b a s ⟨d,.pawn⟩)

instance (d : Color) (b c : Board) (a s : Square) :
    Decidable (pushPlan d b c a s) := by
  unfold pushPlan
  infer_instance

theorem push {d : Color} {b c : Board} {p : Position} {s a : Square}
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


/-- The opening in order, from the perspective of White. For a Black
defender all ranks are reflected, preserving the files. -/
def action (d : Color) (i : Nat) : Move × Kind :=
  match i with
  | 0 => (⟨home d 1,third d 2,none⟩,.knight)
  | 1 => (⟨row d 4,third d 4,none⟩,.pawn)
  | 2 => (⟨home d 6,third d 5,none⟩,.knight)
  | 3 => (⟨home d 7,home d 6,none⟩,.rook)
  | 4 => (⟨home d 5,third d 3,none⟩,.bishop)
  | 5 => (⟨third d 2,row d 4,none⟩,.knight)
  | 6 => (⟨row d 4,third d 6,none⟩,.knight)
  | _ => (⟨home d 3,row d 4,none⟩,.queen)

/-- Friendly placement after i prescribed moves. -/
def formation (d : Color) : Nat → Board
  | 0 => fun x =>
    if x.2 = homeRank d then some ⟨d,backRank x.1⟩
    else if x.2 = pawnRank d then some ⟨d,.pawn⟩ else none
  | n+1 =>
    let (m,k) := action d n
    put (formation d n) m.src m.dst ⟨d,k⟩

private def Plan (d : Color) (b c : Board) (m : Move) (k : Kind) :=
  ok d c ∧ m.promotion = none ∧ inside d m.dst ∧ m.src ≠ home d 4 ∧
    (pushPlan d b c m.src m.dst ∨ waitPlan d b c m.src m.dst k)
private instance (d : Color) (b c : Board) (m : Move) (k : Kind) :
    Decidable (Plan d b c m k) := by unfold Plan; infer_instance

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem plans (d : Color) : ∀ i : Fin 8,
    Plan d (formation d i) (formation d (i.val+1)) (action d i).1 (action d i).2 := by
  cases d <;> decide +kernel

theorem advance {d : Color} {i : Nat} {p : Position}
    (bound : i < 8) (t : p.turn = d) (fit : Fits d (formation d i) p.board)
    (edge : wings d p.board) :
    let m := (action d i).1
    Legal p m ∧ ¬ capture p m ∧ Ready d (formation d (i+1)) (play p m) ∧
    wings d (play p m).board := by
  have run {m : Move} {k : Kind} (plan : Plan d (formation d i) (formation d (i+1)) m k) :
      Legal p m ∧ ¬ capture p m ∧ Ready d (formation d (i+1)) (play p m) ∧
        wings d (play p m).board := by
    obtain ⟨a,s,prom⟩ := m
    obtain ⟨o,pr,di,off,how⟩ := plan
    change prom = none at pr
    subst prom
    have e := retain t edge di off
    rcases how with pushHere | waitHere
    · obtain ⟨l,q,r⟩ := push t fit o pushHere
      exact ⟨l,q,r,e⟩
    · obtain ⟨l,q,r⟩ := waitMove t fit o waitHere
      exact ⟨l,q,r,e⟩
  exact run (plans d ⟨i,bound⟩)

private theorem initialFits (d : Color) :
    Fits d (formation d 0) initial.pos.board := by
  constructor
  · unfold localEq
    cases d <;> decide +kernel
  · unfold away
    cases d <;> decide +kernel

private theorem initialWings (d : Color) : wings d initial.pos.board := by
  cases d <;> decide +kernel

private theorem preserve {d : Color} {p : Position} {m : Move}
    (t : p.turn = d.other) (ep : p.enPassant = none) (l : Legal p m)
    (h : wings d p.board) (out : ¬ near d m.dst) : wings d (play p m).board := by
  intro x n e
  exact TwoCapture.empty t ep l n (h x n e) (fun eq => out (eq ▸ n))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem firstOutside : ∀ m, Legal initial.pos m → ¬ near .black m.dst := by
  decide +kernel


/-- The intended eight-move target, read as ranks one to three:
R.B.K.R., PPPPQPPP, ...BPNN. in defender coordinates. -/
def target (d : Color) (s : Square) : Option Piece :=
  let f := s.1
  if s.2 = homeRank d then
    match f.val with
    | 0 | 6 => some ⟨d,.rook⟩
    | 2 => some ⟨d,.bishop⟩
    | 4 => some ⟨d,.king⟩
    | _ => none
  else if s.2 = pawnRank d then
    if f = 4 then some ⟨d,.queen⟩ else some ⟨d,.pawn⟩
  else if s.2 = passedRank d then
    match f.val with
    | 3 => some ⟨d,.bishop⟩
    | 4 => some ⟨d,.pawn⟩
    | 5 | 6 => some ⟨d,.knight⟩
    | _ => none
  else none

theorem reached (d : Color) : formation d 8 = target d := by
  apply funext
  cases d <;> decide +kernel

private theorem targetWings (d : Color) : wings d (target d) := by
  cases d <;> decide +kernel

def playNext (d : Color) (i : Nat) (g : Game) := g.next (action d i).1

/-- Reachable defensive turns along the prescribed opening, with no enemy
entry onto the first three ranks. The original game history is retained. -/
inductive Visit (d : Color) : Nat → Game → Prop where
  | white : d = .white → Visit d 0 initial
  | black (m : Move) : d = .black → (∀ o, ¬ Ended initial o) → Legal initial.pos m →
      Visit d 0 (initial.next m)
  | next {i g} (m : Move) :
      Visit d i g → i < 7 → (∀ o, ¬ Ended g o) → Legal g.pos (action d i).1 →
      (∀ o, ¬ Ended (playNext d i g) o) → Legal (playNext d i g).pos m →
      ¬ near d m.dst → Visit d (i+1) ((playNext d i g).next m)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem whiteFirst : ∀ m, Legal (playNext .white 0 initial).pos m → ¬ near .white m.dst := by
  decide +kernel

/-- Only the first enemy entry during the approach remains to be handled.
The number of defensive moves played is i+1. For White those entries
can occur after moves 2 through 7, for Black after moves 1 through 7. -/
def Contacts (d : Color) : Prop :=
  ∀ i g, Visit d i g → i < 7 → (d = .white → 1 ≤ i) →
    (∀ o, ¬ Ended g o) → Legal g.pos (action d i).1 →
    let a := playNext d i g
    (∀ o, ¬ Ended a o) → ∀ m, Legal a.pos m → near d m.dst →
      stages d (if capture a.pos m then 3 else 4) (a.next m)

/-- Independent closure obligation at the stated three-rank target. -/
def Closure (d : Color) : Prop :=
  ∀ g : Game, g.pos.turn = d.other → g.pos.enPassant = none →
    matchesBoard d (target d) g.pos.board → stages d 4 g

/-- Any opponent reply staying outside all 24 squares lets us advance.
At the eighth defensive move the exact target is attained. -/
theorem reduction (d : Color) (early : Contacts d) (close : Closure d) :
    stages d 4 initial := by
  have build (i : Nat) (g : Game) (v : Visit d i g) (bound : i < 8)
      (t : g.pos.turn = d) (fit : Fits d (formation d i) g.pos.board)
      (edge : wings d g.pos.board) : stages d 4 g := by
    induction eq : 7 - i using Nat.strong_induction_on generalizing i g with
    | h k ih =>
      obtain ⟨l,q,ready,e⟩ := advance bound t fit edge
      apply TwoCapture.ownStep t l
      intro live
      rw [if_neg q]
      by_cases last : i = 7
      · subst i
        have atEnd : Ready d (target d) (playNext d 7 g).pos := by
          rw [← reached]
          exact ready
        exact close _ atEnd.turn atEnd.ep (matching atEnd.fit (targetWings d) e)
      have lt : i < 7 := by omega
      let a := playNext d i g
      have st : Ready d (formation d (i+1)) a.pos := ready
      change stages d 4 a
      apply TwoCapture.otherStep (fun z => opp d (st.turn.symm.trans z))
      intro m lm active
      by_cases entry : near d m.dst
      · have allowed : d = .white → 1 ≤ i := by
          intro w
          by_contra fail
          have zero : i = 0 := by omega
          subst i
          subst d
          cases v with
          | white _ => exact whiteFirst m lm entry
          | black _ bad _ _ => contradiction
        exact early i g v lt allowed live l active m lm entry
      obtain ⟨nc,post⟩ := outside st lm (fun z => entry (near_of z))
      rw [if_neg nc]
      have back : (a.next m).pos.turn = d :=
        (congrArg Color.other st.turn).trans (opp2 d)
      have visit : Visit d (i+1) (a.next m) := .next m v lt live l active lm entry
      have edge' := preserve st.turn st.ep lm e entry
      exact ih (7 - (i+1)) (by omega) _ _ visit (by omega) back post edge' rfl
  cases d with
  | white =>
    exact build 0 _ (.white rfl) (by decide) rfl (initialFits .white) (initialWings .white)
  | black =>
    apply TwoCapture.otherStep (by decide)
    intro m l live
    have start : Ready .black (formation .black 0) initial.pos :=
      ⟨rfl,rfl,initialFits .black,by decide +kernel⟩
    have outsideMove := firstOutside m l
    obtain ⟨nc,fit⟩ := outside start l (fun z => outsideMove (near_of z))
    rw [if_neg nc]
    have edge := preserve start.turn start.ep l (initialWings .black) outsideMove
    exact build 0 _ (.black m rfl live l) (by decide) rfl fit edge

theorem conditional_both (early : ∀ d, Contacts d) (close : ∀ d, Closure d) :
    stages .white 4 initial ∧ stages .black 4 initial :=
  ⟨reduction .white (early .white) (close .white),
   reduction .black (early .black) (close .black)⟩

#print axioms firstOutside
#print axioms whiteFirst
#print axioms advance
#print axioms reached
#print axioms reduction
#print axioms conditional_both
end FourCapture
