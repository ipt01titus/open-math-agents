import Five

/-!
Soundness of a variable local mask. Each row describes the known squares,
including any remaining intruders. The unobserved squares are arbitrary,
except that all defending pieces stay within the mask. Only the opponent's
home rank must be excluded, so extra observations such as h4 are possible.

This file proves the general reduction, not validity of any external table.
-/
namespace FourCapture.Masked
open OMA.S_wp_first_move_advantage_in_chess FirstCapture ChessMoveDecisions ThreeCapture

structure Mask (d : Color) where
  cell : Square → Prop
  bound : ∀ x, cell x → x.2 ≠ homeRank d.other

def inner (d : Color) : Mask d :=
  ⟨Fortress.inside d, by
    intro x h
    have := Fortress.near_of h
    cases d <;> simp [near,Color.other,homeRank,pawnRank,passedRank] at * <;> omega⟩

def wide (d : Color) : Mask d :=
  ⟨near d, by
    intro x h
    cases d <;> simp [near,Color.other,homeRank,pawnRank,passedRank] at * <;> omega⟩

variable {d : Color} {z u : Mask d} {b c a : Board} {p : Position} {m : Move}

structure Covers (z : Mask d) (b c : Board) : Prop where
  eq : ∀ x, z.cell x → b x = c x
  remote : ∀ x, ¬ z.cell x → (c x).map Piece.color ≠ some d

/-- A new row may forget any known cells without defending pieces. -/
def Weaker (z : Mask d) (b : Board) (u : Mask d) (a : Board) : Prop :=
  (∀ x, u.cell x → z.cell x ∧ a x = b x) ∧
  (∀ x, z.cell x → ¬ u.cell x → (b x).map Piece.color ≠ some d)

theorem shrink (fit : Covers z b c) (h : Weaker z b u a) : Covers u a c := by
  constructor
  · intro x member
    have ⟨old,same⟩ := h.1 _ member
    exact same.trans (fit.eq _ old)
  · intro x out
    by_cases mem : z.cell x
    · rw [← fit.eq x mem]; exact h.2 x mem out
    · exact fit.remote x mem

/-- Reveal one arbitrary unknown square. -/
def observe (z : Mask d) (s : Square) (off : s.2 ≠ homeRank d.other) : Mask d :=
  ⟨fun x => x = s ∨ z.cell x, fun x h =>
    h.elim (fun e => e.symm ▸ off) (z.bound x)⟩

theorem reveal (fit : Covers z b c) (s : Square) (off : s.2 ≠ homeRank d.other) :
    Covers (observe z s off) (Function.update b s (c s)) c := by
  constructor
  · intro x hx
    by_cases eq : x = s
    · rw [eq,Function.update_self]
    · rw [Function.update_of_ne eq]; exact fit.eq _ (hx.resolve_left eq)
  · intro x hx; exact fit.remote _ (fun h => hx (.inr h))

/-- Unknown squares are transparent to attacks and opaque to replies. -/
noncomputable def fill (z : Mask d) (b : Board) (v : Option Piece) : Board := by
  classical
  exact fun x => if z.cell x then b x else v

private theorem reachMono {pc : Piece} {s t : Square}
    (lift : ∀ x, b x = none → c x = none) (h : Reaches b pc s t) :
    Reaches c pc s t := by
  have clear (u : Clear b s t) : Clear c s t := fun x hx => lift x (u x hx)
  cases q : pc.kind <;> rw [Reaches,q] at h ⊢
  · exact h
  · exact ⟨h.1,clear h.2⟩
  · exact ⟨h.1,clear h.2⟩
  · exact ⟨h.1,clear h.2⟩
  · exact h
  · exact h

theorem mayReach {pc : Piece} {s t : Square} (fit : Covers z b c)
    (h : Reaches c pc s t) : Reaches (fill z b none) pc s t := by
  apply reachMono _ h
  intro x empty
  unfold fill
  split
  · rename_i mem; exact (fit.eq x mem).trans empty
  · rfl

theorem mustReach {pc : Piece} {s t : Square} (fit : Covers z b c)
    (h : Reaches (fill z b (some ⟨d,.king⟩)) pc s t) : Reaches c pc s t := by
  apply reachMono _ h
  intro x empty
  unfold fill at empty
  split at empty
  · rename_i mem; exact (fit.eq x mem).symm.trans empty
  · contradiction

/-- This test includes threats from every possible piece outside the mask. -/
def Safe (z : Mask d) (b : Board) :=
  ∀ s, z.cell s → b s = some ⟨d,.king⟩ →
    ∀ x k, (z.cell x → b x = some ⟨d.other,k⟩) →
      ¬ Reaches (fill z b none) ⟨d.other,k⟩ x s

theorem noCheck (fit : Covers z b c) (safe : Safe z b) : ¬ InCheck c d := by
  rintro ⟨s,e,x,⟨col,k⟩,atX,hcol,hit⟩
  change col = d.other at hcol
  subst col
  have mem : z.cell s := by
    by_contra out
    exact fit.remote s out (by rw [e]; rfl)
  exact safe s mem ((fit.eq _ mem).trans e) x k
    (fun hx => (fit.eq _ hx).trans atX) (mayReach fit hit)

/-- A king cannot end its move on a square certainly attacked by us. -/
def KingOK (z : Mask d) (b : Board) :=
  ∀ s, z.cell s → b s = some ⟨d.other,.king⟩ →
    ∀ x k, z.cell x → b x = some ⟨d,k⟩ →
      ¬ Reaches (fill z b (some ⟨d,.king⟩)) ⟨d,k⟩ x s

theorem kingOK (fit : Covers z b c) (h : ¬ InCheck c d.other) : KingOK z b := by
  intro s mem king x k here src hit
  apply h
  refine ⟨s,(fit.eq s mem).symm.trans king,x,⟨d,k⟩,(fit.eq x here).symm.trans src,?_,
    mustReach fit hit⟩
  exact (opp2 d).symm

/-! The opponent's local effect, including departures and promotions. -/

def hit (z : Mask d) (b : Board) (s : Square) := z.cell s ∧ b s ≠ none

theorem charge (fit : Covers z b p.board) (t : p.turn = d.other)
    (ep : p.enPassant = none) (l : Legal p m) :
    capture p m ↔ hit z b m.dst := by
  rw [TwoCapture.hits t ep l]
  constructor
  · intro take
    have mem : z.cell m.dst := by
      by_contra out
      obtain ⟨_,_,_,diff,_⟩ := l.1
      cases eq : p.board m.dst with
      | none => exact take eq
      | some pc =>
        have col : pc.color = d := by
          by_contra ne
          exact diff pc eq ((opposite ne).trans t.symm)
        exact fit.remote _ out (by rw [eq,Option.map_some,col])
    exact ⟨mem,by rw [fit.eq _ mem]; exact take⟩
  · rintro ⟨mem,full⟩; rw [← fit.eq _ mem]; exact full

def landed (d : Color) (m : Move) (k : Kind) : Piece :=
  ⟨d.other,m.promotion.getD k⟩

def result (d : Color) (b : Board) (m : Move) (k : Kind) : Board :=
  Fortress.put b m.src m.dst (landed d m k)

private theorem localEffect (t : p.turn = d.other) (ep : p.enPassant = none)
    (l : Legal p m) {x : Square} (off : x.2 ≠ homeRank d.other) :
    (play p m).board x = changed p m x := by
  have no : ¬ (p.board m.src = some ⟨p.turn,.pawn⟩ ∧
      m.src.1 ≠ m.dst.1 ∧ p.board m.dst = none) :=
    fun h => (TwoCapture.hits t ep l).mp (.inr ⟨h.1,h.2.1⟩) h.2.2
  have diff (f : Fin 8) : x ≠ (f,homeRank p.turn) :=
    fun e => off ((congrArg Prod.snd e).trans (congrArg homeRank t))
  simp only [play, if_neg no, changed]
  split
  · simp only [Function.update_of_ne (diff _)]; rfl
  · split
    · simp only [Function.update_of_ne (diff _)]; rfl
    · rfl

theorem project (fit : Covers z b p.board) (t : p.turn = d.other)
    (ep : p.enPassant = none) (l : Legal p m) {k : Kind}
    (src : p.board m.src = some ⟨d.other,k⟩) :
    Covers z (result d b m k) (play p m).board := by
  constructor
  · intro x mem
    rw [localEffect t ep l (z.bound _ mem),changed,src,Option.map_some,result,Fortress.put]
    by_cases ds : x = m.dst
    · rw [ds,Function.update_self,Function.update_self]
      unfold landed; cases m.promotion <;> rfl
    rw [Function.update_of_ne ds,Function.update_of_ne ds]
    by_cases ss : x = m.src
    · rw [ss,Function.update_self,Function.update_self]
    rw [Function.update_of_ne ss,Function.update_of_ne ss,fit.eq _ mem]
  · intro x out eq
    cases h : (play p m).board x with
    | none => rw [h] at eq; contradiction
    | some pc =>
      rw [h,Option.map_some] at eq
      have old := TwoCapture.oldFriend t ep l h (Option.some.inj eq)
      exact fit.remote x out (by rw [old,Option.map_some]; exact eq)

noncomputable def transparent (z : Mask d) (b : Board) : Position :=
  ⟨fill z b none,d.other,fun _ => false,fun _ => false,none⟩

private theorem pawnShape (fit : Covers z b p.board) (t : p.turn = d.other)
    (ep : p.enPassant = none) (pawn : PawnMove p m) :
    PawnMove (transparent z b) m := by
  have empty (x : Square) (h : p.board x = none) : (transparent z b).board x = none := by
    unfold transparent fill
    dsimp only
    split
    · rename_i mem; exact (fit.eq _ mem).trans h
    · rfl
  have tt : p.turn = (transparent z b).turn := t
  unfold PawnMove at pawn
  rw [tt] at pawn
  refine ⟨?_,pawn.2⟩
  rcases pawn.1 with h|h|h
  · exact .inl ⟨h.1,h.2.1,empty _ h.2.2⟩
  · exact .inr (.inl ⟨h.1,h.2.1,h.2.2.1,empty _ h.2.2.2.1,empty _ h.2.2.2.2⟩)
  · refine .inr (.inr ⟨h.1,.inl ?_⟩)
    rcases h.2 with ⟨q,e,col⟩|bad
    · have mem : z.cell m.dst := by
        by_contra out
        have qc := col.trans (opp2 d)
        exact fit.remote _ out (by rw [e,Option.map_some,qc])
      refine ⟨q,?_,col⟩
      change fill z b none m.dst = _
      rw [fill,if_pos mem,fit.eq _ mem,e]
    · rw [ep] at bad; contradiction

/-- All tests here involve the mask, a piece type and two squares. For
external sources we allow every kind. Opposing castling cannot touch
the mask. The pawn test keeps promotions and both forward moves. -/
structure Candidate (z : Mask d) (b : Board) (m : Move) (k : Kind) : Prop where
  touches : z.cell m.src ∨ z.cell m.dst
  source : z.cell m.src → b m.src = some ⟨d.other,k⟩
  target : z.cell m.dst → ∀ pc, b m.dst = some pc → pc.color ≠ d.other
  motion : if k = .pawn then PawnMove (transparent z b) m
           else m.promotion = none ∧ Reaches (fill z b none) ⟨d.other,k⟩ m.src m.dst
  royal : KingOK z (result d b m k)

theorem candidate (fit : Covers z b p.board) (t : p.turn = d.other)
    (ep : p.enPassant = none) (l : Legal p m) (touches : z.cell m.src ∨ z.cell m.dst) :
    ∃ k, Candidate z b m k ∧ Covers z (result d b m k) (play p m).board := by
  obtain ⟨⟨col,k⟩,src,color,diff,shape⟩ := l.1
  have eq : col = d.other := color.trans t
  subst col
  have post := project fit t ep l src
  refine ⟨k,⟨touches,fun h => (fit.eq _ h).trans src,?_,?_,kingOK post ?_⟩,post⟩
  · intro mem pc he hc
    exact diff _ ((fit.eq _ mem).symm.trans he) (hc.trans t.symm)
  · dsimp only at shape
    by_cases pawn : k = .pawn
    · rw [if_pos pawn] at shape ⊢
      exact pawnShape fit t ep shape
    rw [if_neg pawn] at shape ⊢
    refine ⟨shape.1,?_⟩
    rcases shape.2 with reach|⟨_,castle⟩
    · exact mayReach fit reach
    have impossible {i j : Fin 8} (a : m.src = (i,homeRank p.turn))
        (s : m.dst = (j,homeRank p.turn)) : False := by
      rcases touches with mem|mem
      · exact z.bound _ mem ((congrArg Prod.snd a).trans (congrArg homeRank t))
      · exact z.bound _ mem ((congrArg Prod.snd s).trans (congrArg homeRank t))
    rcases castle with h|h <;> exact (impossible h.1 h.2.1).elim
  · rw [← t]; exact l.2

theorem misses (fit : Covers z b p.board) (t : p.turn = d.other)
    (ep : p.enPassant = none) (l : Legal p m) (outside : ¬ (z.cell m.src ∨ z.cell m.dst)) :
    ¬ capture p m ∧ Covers z b (play p m).board := by
  obtain ⟨⟨col,k⟩,src,color,_⟩ := l.1
  have eq : col = d.other := color.trans t
  subst col
  have post := project fit t ep l src
  refine ⟨fun h => outside (.inr (((charge fit t ep l).mp h).1)),?_,post.remote⟩
  intro x mem
  have ns : x ≠ m.src := fun e => outside (.inl (e ▸ mem))
  have nd : x ≠ m.dst := fun e => outside (.inr (e ▸ mem))
  rw [← post.eq x mem,result,Fortress.put,Function.update_of_ne nd,Function.update_of_ne ns]

/-! Certified replies never castle, promote, or double-step. -/

def moved (d : Color) (b : Board) (x s : Square) (k : Kind) :=
  Fortress.put b x s ⟨d,k⟩

structure Reply (z : Mask d) (b : Board) (x s : Square) (k : Kind) : Prop where
  start : z.cell x
  stop : z.cell s
  src : b x = some ⟨d,k⟩
  dst : ∀ q, b s = some q → q.color ≠ d
  pawn : k = .pawn → s.2 ≠ lastRank d ∧ rankDist x s ≠ 2 ∧
    (if b s = none then x.1 = s.1 ∧ rankOf s = rankOf x + forward d
     else PawnDiagonal d x s)
  piece : k ≠ .pawn → Reaches (fill z b (some ⟨d,.king⟩)) ⟨d,k⟩ x s
  short : ¬ (k = .king ∧ x = (4,homeRank d) ∧ s = (6,homeRank d))
  long : ¬ (k = .king ∧ x = (4,homeRank d) ∧ s = (2,homeRank d))
  safe : Safe z (moved d b x s k)

theorem defend {x s : Square} {k : Kind} (fit : Covers z b p.board) (t : p.turn = d)
    (r : Reply z b x s k) :
    let m : Move := ⟨x,s,none⟩
    Legal p m ∧ (capture p m ↔ b s ≠ none) ∧ (play p m).enPassant = none ∧
      Covers z (moved d b x s k) (play p m).board := by
  let m : Move := ⟨x,s,none⟩
  have src : p.board x = some ⟨d,k⟩ := (fit.eq _ r.start).symm.trans r.src
  have dst := fit.eq _ r.stop
  have noEP : ¬ (k = .pawn ∧ x.1 ≠ s.1 ∧ p.board s = none) := by
    rintro ⟨kind,diag,empty⟩
    exact diag ((if_pos (dst.trans empty)).mp (r.pawn kind).2.2).1
  have noDouble : ¬ (k = .pawn ∧ x.2 = pawnRank d ∧ rankDist x s = 2) :=
    fun h => (r.pawn h.1).2.1 h.2.2
  have board : (play p m).board = moved d p.board x s k := by
    simp [m,play,t,src,r.short,r.long,noEP,moved,Fortress.put]
  have post : Covers z (moved d b x s k) (play p m).board := by
    rw [board]
    constructor
    · intro u hu
      unfold moved Fortress.put
      by_cases ds : u = s
      · rw [ds,Function.update_self,Function.update_self]
      rw [Function.update_of_ne ds,Function.update_of_ne ds]
      by_cases ss : u = x
      · rw [ss,Function.update_self,Function.update_self]
      rw [Function.update_of_ne ss,Function.update_of_ne ss,fit.eq _ hu]
    · intro u out
      have ds : u ≠ s := fun e => out (e.symm ▸ r.stop)
      have ss : u ≠ x := fun e => out (e.symm ▸ r.start)
      rw [moved,Fortress.put,Function.update_of_ne ds,Function.update_of_ne ss]
      exact fit.remote u out
  refine ⟨⟨⟨⟨d,k⟩,src,t.symm,?_,?_⟩,?_⟩,?_,?_,post⟩
  · intro q e h
    exact r.dst q (dst.trans e) (h.trans t)
  · dsimp only
    by_cases pawn : k = .pawn
    · rw [if_pos pawn]
      have hp := r.pawn pawn
      change PawnMove p m
      rw [PawnMove,t,if_neg (show m.dst.2 ≠ lastRank d from hp.1)]
      refine ⟨?_,rfl⟩
      cases eq : b s with
      | none =>
        have ⟨file,step⟩ := (if_pos eq).mp hp.2.2
        exact .inl ⟨by unfold fileOf; dsimp only [m]; rw [file],step,dst.symm.trans eq⟩
      | some q =>
        have full : b s ≠ none := by rw [eq]; simp
        exact .inr (.inr ⟨(if_neg full).mp hp.2.2,
          .inl ⟨q,dst.symm.trans eq,opposite (r.dst q eq)⟩⟩)
    · rw [if_neg pawn]
      exact ⟨rfl,.inl (mustReach fit (r.piece pawn))⟩
  · rw [t]; exact noCheck post r.safe
  · constructor
    · rintro (cap | ⟨piece,diag⟩)
      · exact fun empty => cap (dst.symm.trans empty)
      · change p.board x = some ⟨p.turn,.pawn⟩ at piece
        rw [src,t] at piece
        exact fun empty => noEP ⟨congrArg Piece.kind (Option.some.inj piece),diag,dst.symm.trans empty⟩
    · intro full; exact .inl (fun empty => full (dst.trans empty))
  · simp [play,src,t,noDouble]

theorem notKing {k : Kind} (safe : Safe z b) (u : Candidate z b m k)
    (mem : z.cell m.dst) : b m.dst ≠ some ⟨d,.king⟩ := by
  intro eq
  apply safe _ mem eq m.src k u.source
  have shape := u.motion
  by_cases pawn : k = .pawn
  · rw [if_pos pawn] at shape
    have full : (transparent z b).board m.dst ≠ none := by
      change fill z b none m.dst ≠ none
      rw [fill,if_pos mem,eq]; simp
    rw [pawn]
    rcases shape.1 with h|h|h
    · exact (full h.2.2).elim
    · exact (full h.2.2.2.1).elim
    · exact h.1
  · rw [if_neg pawn] at shape
    exact shape.2

/-! All recursive uses of table rows occur after a legal move, so a cycle
needs no separate bound on the number of quiet replies. -/

abbrev Table (d : Color) := Nat → Mask d → Board → Prop
variable {T : Table d} {n : Nat}

def stays (T : Table d) (n : Nat) (z : Mask d) (b : Board) :=
  n = 0 ∨ ∃ u a, T n u a ∧ Weaker z b u a

/-- At zero we may show the king unthreatened or exhibit an escape.
For positive budgets, every reply either exhausts the budget or reaches
another row. Inspection and weakening are optional changes of information,
and do not themselves represent chess moves. -/
inductive Prepared (T : Table d) : Nat → Mask d → Board → Prop where
  | safe {z : Mask d} {b : Board} : Safe z b → Prepared T 0 z b
  | reply {n : Nat} {z : Mask d} {b : Board} {x s : Square} {k : Kind} : Reply z b x s k →
      stays T (if b s = none then n else n - 1) z (moved d b x s k) →
      Prepared T n z b
  | forget {n : Nat} {z : Mask d} {b : Board} {u : Mask d} {a : Board} : Weaker z b u a → Prepared T n u a → Prepared T n z b
  | inspect {n : Nat} {z : Mask d} {b : Board} (s : Square) (off : s.2 ≠ homeRank d.other) :
      ¬ z.cell s → (∀ v : Option Piece, v.map Piece.color ≠ some d →
        KingOK (observe z s off) (Function.update b s v) →
        Prepared T n (observe z s off) (Function.update b s v)) →
      Prepared T n z b

def invariant (T : Table d) (n : Nat) (p : Position) :=
  p.enPassant = none ∧ ∃ z b, T n z b ∧ Covers z b p.board

private theorem restore (st : stays T n z b) (pos : n ≠ 0)
    (ep : p.enPassant = none) (fit : Covers z b p.board) : invariant T n p := by
  obtain ⟨u,a,row,weak⟩ := st.resolve_left pos
  exact ⟨ep,u,a,row,shrink fit weak⟩

theorem prepared (h : Prepared T n z b) (fit : Covers z b p.board)
    (t : p.turn = d) (ok : ¬ InCheck p.board d.other) : Answer (invariant T) n p := by
  induction h with
  | safe u =>
    exact answer_last (fun mate => noCheck fit u (by rw [← t]; exact mate.1))
  | @reply n z b x s k r st =>
    obtain ⟨legal,charge,ep,post⟩ := defend fit t r
    cases n with
    | zero => exact answer_last (fun mate => mate.2 ⟨_,legal⟩)
    | succ n =>
      by_cases empty : b s = none
      · rw [if_pos empty] at st
        exact answer_quiet legal (fun c => charge.mp c empty)
          (restore st (Nat.succ_ne_zero n) ep post)
      · rw [if_neg empty] at st
        by_cases last : n = 0
        · subst n
          exact answer_finish legal (charge.mpr empty)
        · exact answer_take legal (charge.mpr empty) (restore st last ep post)
  | forget weak _ ih => exact ih (shrink fit weak)
  | inspect s off out _ ih =>
    have new := reveal fit s off
    exact ih _ (fit.remote s out) (kingOK new ok) new

/-- These obligations use only board geometry. A row is required at every
positive budget attained just before the opponent moves. -/
structure Checked (T : Table d) : Prop where
  safe : ∀ n z b, T (n+1) z b → Safe z b
  wait : ∀ n z b, T (n+1) z b → Prepared T (n+1) z b
  respond : ∀ n z b, T (n+1) z b → ∀ m k, Candidate z b m k →
    (z.cell m.dst → b m.dst ≠ some ⟨d,.king⟩) →
    (hit z b m.dst → Prepared T n z (result d b m k)) ∧
    (¬ hit z b m.dst → Prepared T (n+1) z (result d b m k))

theorem sound (check : Checked T) (g : Game) (t : g.pos.turn = d.other)
    (ep : g.pos.enPassant = none) (row : T n z b) (fit : Covers z b g.pos.board) :
    stages d n g := by
  apply alternating d (invariant T) _ g n t ⟨ep,z,b,row,fit⟩
  rintro j p ⟨clear,u,a,h,cover⟩ turn m legal
  have back : (play p m).turn = d := (congrArg Color.other turn).trans (opp2 d)
  have ok : ¬ InCheck (play p m).board d.other := by rw [← turn]; exact legal.2
  by_cases touches : u.cell m.src ∨ u.cell m.dst
  · obtain ⟨k,cand,after⟩ := candidate cover turn clear legal touches
    have plan := check.respond _ _ _ h m k cand (notKing (check.safe _ _ _ h) cand)
    have cap := charge cover turn clear legal
    by_cases takes : capture p m
    · rw [if_pos takes]; exact prepared (plan.1 (cap.mp takes)) after back ok
    · rw [if_neg takes]; exact prepared (plan.2 (fun hc => takes (cap.mpr hc))) after back ok
  · obtain ⟨quiet,after⟩ := misses cover turn clear legal touches
    rw [if_neg quiet]
    exact prepared (check.wait _ _ _ h) after back ok

theorem closureFive (check : Checked T) (root : T 4 (inner d) (Five.target d)) :
    Five.Closure d := by
  intro g turn ep fit
  exact sound check g turn ep root ⟨fit.eq,fit.remote⟩

theorem closureEight (check : Checked T) (root : T 4 (wide d) (FourCapture.target d)) :
    FourCapture.Closure d := by
  intro g turn ep fit
  exact sound check g turn ep root ⟨fit.1,fit.2⟩

theorem conditional_both (early : ∀ d, Five.Contacts d)
    (tables : ∀ d, ∃ T : Table d, Checked T ∧ T 4 (inner d) (Five.target d)) :
    stages .white 4 initial ∧ stages .black 4 initial := by
  apply Five.conditional_both early
  intro d
  obtain ⟨_,check,root⟩ := tables d
  exact closureFive check root

#print axioms project
#print axioms candidate
#print axioms defend
#print axioms prepared
#print axioms sound
#print axioms closureFive
#print axioms closureEight
#print axioms conditional_both
end FourCapture.Masked
