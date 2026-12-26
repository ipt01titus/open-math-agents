import Iteration

/-! A concrete, nonempty family of certified starting points for the
Boolean backward computation. If White has only kings, and a legally
previous White move has left no White king in check, White cannot mate.
Castling and promotions must be excluded explicitly. -/
namespace ChessStaticThreshold
open ChessB7Rules

def WhiteKings (b : Board) : Prop :=
  ∀ s pc, b s = some pc → pc.color = .white → pc.kind = .king

theorem whiteKings_update (b : Board) (s : Square) (v : Option Piece)
    (h : WhiteKings b) (hv : ∀ pc, v = some pc → pc.color = .white → pc.kind = .king) :
    WhiteKings (boardUpdate b s v) := by
  intro t pc hp hc
  by_cases eq : t = s
  · exact hv pc (by simpa [boardUpdate,eq] using hp) hc
  · exact h t pc (by simpa [boardUpdate,eq] using hp) hc

theorem whiteKings_erase (b : Board) (s : Square) (h : WhiteKings b) :
    WhiteKings (boardUpdate b s none) :=
  whiteKings_update b s none h (by simp)

theorem whiteKings_play (p : Position) (m : Move) (h : WhiteKings p.board) (hm : Legal p m) :
    WhiteKings (play p m).board := by
  obtain ⟨pc,ha,hc,hd,hmove⟩ := hm.1
  let v : Option Piece := (p.board m.src).map fun pc => match m.promotion with
    | some k => ⟨pc.color,k⟩
    | none => pc
  let b1 := boardUpdate (boardUpdate p.board m.src none) m.dst v
  have vgood : ∀ x, v = some x → x.color = .white → x.kind = .king := by
    intro x hx hxw
    have hc' : pc.color = .white := by
      unfold v at hx
      rw [ha] at hx
      cases ht : m.promotion <;> simp [ht] at hx
      · rwa [← hx] at hxw
      · subst x; exact hxw
    have k : pc.kind = .king := h m.src pc ha hc'
    have prom : m.promotion = none := by
      rw [k] at hmove
      exact hmove.1
    have heq : pc = x := by simpa [v,ha,prom] using hx
    simpa [← heq] using k
  have h1 : WhiteKings b1 := whiteKings_update _ _ _ (whiteKings_erase _ _ h) vgood
  let b2 : Board := if p.board m.src = some ⟨p.turn,.pawn⟩ ∧
        m.src.1 ≠ m.dst.1 ∧ p.board m.dst = none then
      boardUpdate b1 (m.dst.1,m.src.2) none else b1
  have h2 : WhiteKings b2 := by
    unfold b2
    split
    · exact whiteKings_erase _ _ h1
    · exact h1
  change WhiteKings (if p.board m.src = some ⟨p.turn,.king⟩ ∧
      m.src = (4,homeRank p.turn) ∧ m.dst = (6,homeRank p.turn) then
      boardUpdate (boardUpdate b2 (7,homeRank p.turn) none) (5,homeRank p.turn) (some ⟨p.turn,.rook⟩)
    else if p.board m.src = some ⟨p.turn,.king⟩ ∧
      m.src = (4,homeRank p.turn) ∧ m.dst = (2,homeRank p.turn) then
      boardUpdate (boardUpdate b2 (0,homeRank p.turn) none) (3,homeRank p.turn) (some ⟨p.turn,.rook⟩)
    else b2)
  have noWhiteCastle (f : Fin 8) (hr : p.board (f,homeRank p.turn) = some ⟨p.turn,.rook⟩) :
      p.turn ≠ .white := by
    intro ht
    have k := h _ _ hr ht
    exact (by decide : Kind.rook ≠ Kind.king) k
  split
  · next cs =>
    have notW := noWhiteCastle 7 ((castle_rook p m hm.1 cs.1 cs.2.1).1 cs.2.2)
    apply whiteKings_update _ _ _ (whiteKings_erase _ _ h2)
    intro x hx hw
    have e : (⟨p.turn,.rook⟩ : Piece) = x := Option.some.inj hx
    subst x
    exact (notW hw).elim
  · split
    · next cs =>
      have notW := noWhiteCastle 0 ((castle_rook p m hm.1 cs.1 cs.2.1).2 cs.2.2)
      apply whiteKings_update _ _ _ (whiteKings_erase _ _ h2)
      intro x hx hw
      have e : (⟨p.turn,.rook⟩ : Piece) = x := Option.some.inj hx
      subst x
      exact (notW hw).elim
    · exact h2

theorem kingStep_symm (a b : Square) : KingStep a b → KingStep b a := by
  rintro ⟨hne,hf,hr⟩
  refine ⟨Ne.symm hne, ?_, ?_⟩
  · unfold fileDist at hf ⊢
    omega
  · unfold rankDist at hr ⊢
    omega

theorem bare_king_check (b : Board) (h : WhiteKings b) (hb : InCheck b .black) :
    InCheck b .white := by
  obtain ⟨k,hk,a,pc,ha,hc,reach⟩ := hb
  change pc.color = .white at hc
  have knd := h a pc ha hc
  have pcs : pc = ⟨.white,.king⟩ := by cases pc; simp_all
  subst pc
  refine ⟨a,ha,k,⟨.black,.king⟩,hk,rfl,?_⟩
  exact kingStep_symm _ _ reach

def KingSeed (p : Position) : Prop :=
  WhiteKings p.board ∧ (p.turn = .black → ¬ InCheck p.board .white)

theorem kingSeed_noLoss (p : Position) (h : KingSeed p) : NotLost p := by
  intro mate black
  exact h.2 black (bare_king_check p.board h.1 (by simpa [black] using mate.1))

theorem kingSeed_next (p : Position) (m : Move) (h : KingSeed p) (hm : Legal p m) :
    KingSeed (play p m) := by
  refine ⟨whiteKings_play p m h.1 hm,fun turn => ?_⟩
  have wt : p.turn = .white := by
    cases t : p.turn
    · rfl
    · simp [play,t,Color.other] at turn
  simpa [wt] using hm.2

-- No limit on the number, identity or placement of Black pieces.
theorem kingSeed_segment (Z : Position → Prop)
    (includeSeed : ∀ p, KingSeed p → Z p) (n : Nat) (p : Position) (h : KingSeed p) :
    Segment Z n p := by
  induction n generalizing p with
  | zero => exact kingSeed_noLoss p h
  | succ n ih =>
    refine ⟨kingSeed_noLoss p h,?_⟩
    have next (m : Move) (hm : Legal p m) :
        if reset p m then Z (play p m) else Segment Z n (play p m) := by
      have seed := kingSeed_next p m h hm
      split
      · exact includeSeed _ seed
      · exact ih _ seed
    split
    · rintro ⟨m,hm⟩
      exact ⟨m,hm,next m hm⟩
    · exact next

theorem kingSeed_postfixed (p : Position) (h : KingSeed p) : Step KingSeed p :=
  kingSeed_segment KingSeed (fun _ => id) 100 p h

theorem kingSeed_in_fixed (Z : Position → Prop) (h : ∀ p, Z p ↔ Step Z p)
    (p : Position) (k : KingSeed p) : Z p :=
  postfixed_subset kingSeed_postfixed (fun q => (h q).mpr) p k

#print axioms whiteKings_play
#print axioms kingSeed_postfixed
#print axioms kingSeed_in_fixed
end ChessStaticThreshold
