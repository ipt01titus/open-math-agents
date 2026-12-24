import Prologue
import EarlyContact

/-!
Seven-move approach using exactly the 22-square region of Fortress.
The a- and h-files of the third rank may contain arbitrary enemies.
The two premises are independent: reachability before the first entry
is separated from closure after the seventh move.
-/
namespace FourCapture.Seven
open OMA.S_wp_first_move_advantage_in_chess FirstCapture ChessMoveDecisions Fortress

def action (d : Color) (i : Nat) : Move × Kind :=
  match i with
  | 0 => (⟨row d 4,third d 4,none⟩,.pawn)
  | 1 => (⟨home d 5,third d 3,none⟩,.bishop)
  | 2 => (⟨home d 3,row d 4,none⟩,.queen)
  | 3 => (⟨home d 6,third d 5,none⟩,.knight)
  | 4 => (⟨home d 7,home d 6,none⟩,.rook)
  | 5 => (⟨home d 1,third d 2,none⟩,.knight)
  | _ => (⟨row d 4,home d 5,none⟩,.queen)

/-- Friendly placement after i prescribed moves. -/
def formation (d : Color) : Nat → Board
  | 0 => fun x =>
    if x.2 = homeRank d then some ⟨d,backRank x.1⟩
    else if x.2 = pawnRank d then some ⟨d,.pawn⟩ else none
  | n+1 =>
    let (m,k) := action d n
    put (formation d n) m.src m.dst ⟨d,k⟩

private def Plan (d : Color) (b c : Board) (m : Move) (k : Kind) :=
  ok d c ∧ m.promotion = none ∧
    (pushPlan d b c m.src m.dst ∨ waitPlan d b c m.src m.dst k)
private instance (d : Color) (b c : Board) (m : Move) (k : Kind) :
    Decidable (Plan d b c m k) := by unfold Plan; infer_instance

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem plans (d : Color) : ∀ i : Fin 7,
    Plan d (formation d i) (formation d (i.val+1)) (action d i).1 (action d i).2 := by
  cases d <;> decide +kernel

theorem advance {d : Color} {i : Nat} {p : Position}
    (bound : i < 7) (t : p.turn = d) (fit : Fits d (formation d i) p.board) :
    let m := (action d i).1
    Legal p m ∧ ¬ capture p m ∧ Ready d (formation d (i+1)) (play p m) := by
  have run {m : Move} {k : Kind} (plan : Plan d (formation d i) (formation d (i+1)) m k) :
      Legal p m ∧ ¬ capture p m ∧ Ready d (formation d (i+1)) (play p m) := by
    obtain ⟨a,s,prom⟩ := m
    obtain ⟨o,pr,how⟩ := plan
    change prom = none at pr
    subst prom
    rcases how with pushHere | waitHere
    · exact push t fit o pushHere
    · exact waitMove t fit o waitHere
  exact run (plans d ⟨i,bound⟩)

private theorem initialFits (d : Color) :
    Fits d (formation d 0) initial.pos.board := by
  constructor
  · unfold localEq
    cases d <;> decide +kernel
  · unfold away
    cases d <;> decide +kernel


/-- R.B.KQR., PPPP.PPP and ..NBPN.. in defender coordinates. -/
def target (d : Color) (s : Square) : Option Piece :=
  let f := s.1
  if s.2 = homeRank d then
    match f.val with
    | 0 | 6 => some ⟨d,.rook⟩
    | 2 => some ⟨d,.bishop⟩
    | 4 => some ⟨d,.king⟩
    | 5 => some ⟨d,.queen⟩
    | _ => none
  else if s.2 = pawnRank d then
    if f = 4 then none else some ⟨d,.pawn⟩
  else if s.2 = passedRank d then
    match f.val with
    | 3 => some ⟨d,.bishop⟩
    | 4 => some ⟨d,.pawn⟩
    | 2 | 5 => some ⟨d,.knight⟩
    | _ => none
  else none

theorem reached (d : Color) : formation d 7 = target d := by
  apply funext
  cases d <;> decide +kernel

def playNext (d : Color) (i : Nat) (g : Game) := g.next (action d i).1

/-- Reachable defensive turns along the prescribed opening, with no enemy
entry onto the 22 local squares. The original game history is retained. -/
inductive Visit (d : Color) : Nat → Game → Prop where
  | white : d = .white → Visit d 0 initial
  | black (m : Move) : d = .black → (∀ o, ¬ Ended initial o) → Legal initial.pos m →
      Visit d 0 (initial.next m)
  | next {i g} (m : Move) :
      Visit d i g → i < 6 → (∀ o, ¬ Ended g o) → Legal g.pos (action d i).1 →
      (∀ o, ¬ Ended (playNext d i g) o) → Legal (playNext d i g).pos m →
      ¬ inside d m.dst → Visit d (i+1) ((playNext d i g).next m)


-- Opening distance argument adapted from ChessThreeCaptures/lean/EarlyContact.lean.
private def fourth : Color → Fin 8
  | .white => 3
  | .black => 4

private def back (c : Color) (a : Square) := a.2 = homeRank c
private def knight (c : Color) (a : Square) := back c a ∨ a.2 = passedRank c
private def pawn (c : Color) (a : Square) :=
  a.2 = pawnRank c ∨ a.2 = passedRank c ∨ a.2 = fourth c
private def bishop (c : Color) (a : Square) := back c a ∧ (a.1 = 2 ∨ a.1 = 5)
private def heavy (c : Color) (a : Square) := back c a ∧ (a.1 = 0 ∨ a.1 = 3 ∨ a.1 = 7)
private def screen (c : Color) (b : Board) (a : Square) :=
  b (a.1,pawnRank c) ≠ none ∨ b (a.1,passedRank c) ≠ none ∨ b (a.1,fourth c) ≠ none

private def stationed (c : Color) (b : Board) (a : Square) : Kind → Prop
  | .king => back c a
  | .queen => (heavy c a ∧ screen c b a) ∧ a.1 = 3
  | .rook => heavy c a ∧ screen c b a
  | .bishop => bishop c a
  | .knight => knight c a
  | .pawn => pawn c a
private instance (c : Color) (b : Board) (a : Square) (k : Kind) :
    Decidable (stationed c b a k) := by
  cases k <;> simp only [stationed,heavy,screen,bishop,knight,pawn,back] <;> infer_instance

private def guards (p : Position) (a : Square) :=
  match p.board a with
  | none => True
  | some pc => pc.color = p.turn → stationed p.turn p.board a pc.kind
private instance (p : Position) (a : Square) : Decidable (guards p a) := by
  unfold guards
  cases p.board a <;> infer_instance

private def distant (d : Color) (p : Position) :=
  p.turn = d.other ∧ ∀ a, guards p a
private instance (d : Color) (p : Position) : Decidable (distant d p) := by
  unfold distant
  infer_instance

set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 512

private theorem short (d : Color) : ∀ a : Square,
    (back d.other a → ∀ s, inside d s → ¬ KingStep a s) ∧
    (knight d.other a → ∀ s, inside d s → ¬ KnightJump a s) ∧
    (bishop d.other a → ∀ s, inside d s → ¬ BishopLine a s) := by
  unfold bishop knight back KingStep KnightJump BishopLine
  cases d <;> decide +kernel

private theorem advanceLimit (d : Color) : ∀ a : Square,
    pawn d.other a → ∀ s, inside d s →
      rankOf s ≠ rankOf a + forward d.other ∧
      (a.2 = pawnRank d.other → rankOf s ≠ rankOf a + 2 * forward d.other) := by
  unfold pawn
  cases d <;> decide +kernel

private theorem onFile (d : Color) : ∀ a : Square,
    heavy d.other a → ∀ s, inside d s →
      (RookLine a s ∨ (a.1 = 3 ∧ BishopLine a s)) →
        Between a (a.1,pawnRank d.other) s ∧
        Between a (a.1,passedRank d.other) s ∧ Between a (a.1,fourth d.other) s := by
  unfold heavy back RookLine BishopLine
  cases d <;> decide +kernel

private theorem misses {d : Color} {p : Position} {m : Move}
    (h : distant d p) (l : Legal p m) : ¬ inside d m.dst := by
  intro n
  obtain ⟨pc,src,col,_,how⟩ := l.1
  have guard := h.2 m.src
  rw [guards,src] at guard
  have shape := guard col
  rw [h.1] at shape
  by_cases isPawn : pc.kind = .pawn
  · rw [if_pos isPawn] at how
    rw [isPawn] at shape
    have r := advanceLimit d m.src shape m.dst n
    have way := how.1
    rw [h.1] at way
    rcases way with x|x|x
    · exact r.1 x.2.1
    · exact r.2 x.2.1 x.2.2.1
    · exact r.1 x.1.2
  rw [if_neg isPawn] at how
  have stop (u : heavy d.other m.src ∧ screen d.other p.board m.src)
      (ray : RookLine m.src m.dst ∨ (m.src.1 = 3 ∧ BishopLine m.src m.dst))
      (clear : Clear p.board m.src m.dst) : False := by
    obtain ⟨a,b,c⟩ := onFile d m.src u.1 m.dst n ray
    rcases u.2 with x | x | x
    · exact x (clear _ a)
    · exact x (clear _ b)
    · exact x (clear _ c)
  rcases how.2 with reach | ⟨_,castle⟩
  · obtain ⟨k,j,b⟩ := short d m.src
    cases kind : pc.kind <;> rw [kind] at shape <;> rw [Reaches,kind] at reach
    · exact k shape _ n reach
    · exact stop shape.1 (reach.1.imp id (fun line => ⟨shape.2,line⟩)) reach.2
    · exact stop shape (.inl reach.1) reach.2
    · exact b shape _ n reach.1
    · exact j shape _ n reach
    · exact isPawn kind
  · have far : ∀ f, ¬ inside d (f,homeRank d.other) := by cases d <;> decide
    rcases castle with c|c
    · rw [c.2.1,h.1] at n; exact far 6 n
    · rw [c.2.1,h.1] at n; exact far 2 n

set_option maxHeartbeats 32000000
set_option maxRecDepth 65536
set_option synthInstance.maxSize 512

private theorem white : distant .white (play initial.pos (action .white 0).1) := by
  decide +kernel

private theorem black : ∀ m, Legal initial.pos m →
    distant .black (play (play initial.pos m) (action .black 0).1) := by
  decide +kernel

private theorem whiteSecond : ∀ m, Legal (play initial.pos (action .white 0).1) m →
    distant .white (play (play (play initial.pos (action .white 0).1) m)
      (action .white 1).1) := by
  decide +kernel

theorem afterFirst {d : Color} {g : Game}
    (v : Visit d 0 g) (m : Move)
    (l : Legal (playNext d 0 g).pos m) : ¬ inside d m.dst := by
  cases v with
  | white eq => subst d; exact misses white l
  | black r eq _ lr =>
    subst d
    exact misses (black r lr) l

theorem afterSecond {g : Game}
    (v : Visit .white 1 g) (m : Move)
    (l : Legal (playNext .white 1 g).pos m) : ¬ inside .white m.dst := by
  cases v with
  | next r prev _ _ _ _ lr _ =>
    cases prev with
    | white _ => exact misses (whiteSecond r lr) l
    | black _ eq _ _ => contradiction


/-- The outstanding first entries occur after defensive moves 3–6 against
White or 2–6 against Black. The prior moves are required to be live. -/
def Contacts (d : Color) : Prop :=
  ∀ i g, Visit d i g → 1 ≤ i → i < 6 → (d = .white → 2 ≤ i) →
    (∀ o, ¬ Ended g o) → Legal g.pos (action d i).1 →
    let a := playNext d i g
    (∀ o, ¬ Ended a o) → ∀ m, Legal a.pos m → inside d m.dst →
      stages d (if capture a.pos m then 3 else 4) (a.next m)

/-- Independent closure obligation at the stated target. -/
def Closure (d : Color) : Prop :=
  ∀ g : Game, g.pos.turn = d.other → g.pos.enPassant = none →
    Fits d (target d) g.pos.board → stages d 4 g

/-- All other replies permit the next prescribed move. -/
theorem reduction (d : Color) (early : Contacts d) (close : Closure d) :
    stages d 4 initial := by
  have build (i : Nat) (g : Game) (v : Visit d i g) (bound : i < 7)
      (t : g.pos.turn = d) (fit : Fits d (formation d i) g.pos.board) :
      stages d 4 g := by
    induction eq : 6 - i using Nat.strong_induction_on generalizing i g with
    | h k ih =>
      obtain ⟨l,q,ready⟩ := advance bound t fit
      apply TwoCapture.ownStep t l
      intro live
      rw [if_neg q]
      by_cases last : i = 6
      · subst i
        have atEnd : Ready d (target d) (playNext d 6 g).pos := by
          rw [← reached]
          exact ready
        exact close _ atEnd.turn atEnd.ep atEnd.fit
      have lt : i < 6 := by omega
      let a := playNext d i g
      have st : Ready d (formation d (i+1)) a.pos := ready
      change stages d 4 a
      apply TwoCapture.otherStep (fun z => opp d (st.turn.symm.trans z))
      intro m lm active
      by_cases entry : inside d m.dst
      · have one : 1 ≤ i := by
          by_contra fail
          have z : i = 0 := by omega
          subst i
          exact afterFirst v m lm entry
        have two : d = .white → 2 ≤ i := by
          intro w
          subst w
          by_contra fail
          have z : i = 1 := by omega
          subst i
          exact afterSecond v m lm entry
        exact early i g v one lt two live l active m lm entry
      obtain ⟨nc,post⟩ := outside st lm entry
      rw [if_neg nc]
      have back : (a.next m).pos.turn = d :=
        (congrArg Color.other st.turn).trans (opp2 d)
      have visit : Visit d (i+1) (a.next m) := .next m v lt live l active lm entry
      exact ih (6 - (i+1)) (by omega) _ _ visit (by omega) back post rfl
  cases d with
  | white =>
    exact build 0 _ (.white rfl) (by decide) rfl (initialFits .white)
  | black =>
    apply TwoCapture.otherStep (by decide)
    intro m l live
    have start : Ready .black (formation .black 0) initial.pos :=
      ⟨rfl,rfl,initialFits .black,by decide +kernel⟩
    obtain ⟨nc,fit⟩ := outside start l (Fortress.Approach.firstOutside m l)
    rw [if_neg nc]
    exact build 0 _ (.black m rfl live l) (by decide) rfl fit

theorem conditional_both (early : ∀ d, Contacts d) (close : ∀ d, Closure d) :
    stages .white 4 initial ∧ stages .black 4 initial :=
  ⟨reduction .white (early .white) (close .white),
   reduction .black (early .black) (close .black)⟩

#print axioms afterFirst
#print axioms afterSecond
#print axioms advance
#print axioms reached
#print axioms reduction
#print axioms conditional_both
end FourCapture.Seven
