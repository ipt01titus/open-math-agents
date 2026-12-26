import Segments
/-! Explicit witness of board_descent, porting the proof from Irreversible
with pawn weights reduced by one (distance to promotion plus one).
Naming the witness permits a
numerical stabilization bound for the actual initial position. -/
namespace ChessStaticThreshold
open ChessB7Rules

def squareWeight (s : Square) (x : Option Piece) : Nat := match x with
  | none => 0
  | some pc => if pc.kind = .pawn then
      (if pc.color = .white then 8 - s.2.val else 1 + s.2.val) else 1

def weight (b : Board) : Nat := (squares.map fun s => squareWeight s (b s)).sum

theorem pawn_drop_tight (p : Position) (m : Move) (h : PawnMove p m)
    (w : Square → Option Piece → Nat)
    (spec : ∀ s c k, w s (some ⟨c,k⟩) =
      if k = .pawn then (if c = .white then 8 - s.2.val else 1 + s.2.val) else 1) :
    w m.dst (some (match m.promotion with
      | some k => ⟨p.turn,k⟩
      | none => ⟨p.turn,.pawn⟩)) < w m.src (some ⟨p.turn,.pawn⟩) := by
  have progress : rankOf m.dst = rankOf m.src + forward p.turn ∨
      rankOf m.dst = rankOf m.src + 2 * forward p.turn := by
    rcases h.1 with ha | hb | hc
    · exact .inl ha.2.1
    · exact .inr hb.2.2.1
    · exact .inl hc.1.2
  have hp := h.2
  split at hp
  · next atLast =>
    have rankLast := congrArg Fin.val atLast
    rcases hp with hp | hp | hp | hp <;>
      cases ht : p.turn <;>
      simp [hp, spec, ht, rankOf, forward, lastRank] at progress rankLast ⊢ <;> omega
  · rw [hp]
    cases ht : p.turn <;> simp [rankOf, ht, forward, spec] at progress ⊢ <;> omega

set_option maxHeartbeats 4000000 in
theorem explicit_board_descent :
    ∀ (g : Game) (m : Move), Legal g.pos m →
      weight (g.next m).pos.board ≤ weight g.pos.board ∧
      (weight (g.next m).pos.board = weight g.pos.board →
        g.clock ≤ (g.next m).clock ∧ (g.next m).pos.enPassant = none) := by
  let w : Square → Option Piece → Nat := fun s x => match x with
    | none => 0
    | some pc => if pc.kind = .pawn then
        (if pc.color = .white then 8 - s.2.val else 1 + s.2.val) else 1
  let B : Board → Nat := weight
  change ∀ (g : Game) (m : Move), Legal g.pos m →
    B (g.next m).pos.board ≤ B g.pos.board ∧
      (B (g.next m).pos.board = B g.pos.board → g.clock ≤ (g.next m).clock ∧ (g.next m).pos.enPassant = none)
  have change_one (b : Board) (s : Square) (v : Option Piece) :
      B (boardUpdate b s v) + w s (b s) = B b + w s v :=
    weight_update w b s v
  clear_value B
  have drop (b : Board) (s : Square) : B (boardUpdate b s none) + w s (b s) = B b :=
    change_one b s none
  have rook (b : Board) (a d : Square) (c : Color) (ha : b a = some ⟨c,.rook⟩) :
      B (boardUpdate (boardUpdate b a none) d (some ⟨c,.rook⟩)) ≤ B b := by
    have h := drop b a
    rw [ha] at h
    have t := change_one (boardUpdate b a none) d (some ⟨c,.rook⟩)
    change B _ + 1 = B b at h
    change B _ + _ = B _ + 1 at t
    omega
  rintro ⟨p, c, l⟩ m hm
  change Legal p m at hm
  obtain ⟨⟨col,k⟩, ha, hcol, hd, move⟩ := hm.1
  change col = p.turn at hcol
  subst col
  have ne : m.dst ≠ m.src := by
    intro e
    exact hd _ (e.symm ▸ ha) rfl
  let v : Option Piece := (p.board m.src).map fun pc =>
    match m.promotion with
    | some t => ⟨pc.color,t⟩
    | none => pc
  let b : Board := boardUpdate (boardUpdate p.board m.src none) m.dst v
  let b' : Board :=
    if p.board m.src = some ⟨p.turn, .pawn⟩ ∧ m.src.1 ≠ m.dst.1 ∧ p.board m.dst = none then
      boardUpdate b (m.dst.1, m.src.2) none
    else b
  have h₁ : B b + w m.dst (p.board m.dst) + w m.src (p.board m.src) =
      B p.board + w m.dst v := by
    have put := change_one (boardUpdate p.board m.src none) m.dst v
    have upd : boardUpdate p.board m.src none m.dst = p.board m.dst := by simp [boardUpdate,ne]
    rw [upd] at put
    change B b + _ = B _ + _ at put
    have erase := drop p.board m.src
    omega
  have h₂ : B b' ≤ B b := by
    unfold b'
    split
    · exact Nat.le.intro (drop b _)
    · exact Nat.le_refl _
  have h₃ : B (play p m).board ≤ B b' := by
    change B (if p.board m.src = some ⟨p.turn, .king⟩ ∧ m.src = (4, homeRank p.turn) ∧
        m.dst = (6, homeRank p.turn) then
      boardUpdate (boardUpdate b' (7, homeRank p.turn) none) (5, homeRank p.turn)
        (some ⟨p.turn, .rook⟩)
    else if p.board m.src = some ⟨p.turn, .king⟩ ∧ m.src = (4, homeRank p.turn) ∧
        m.dst = (2, homeRank p.turn) then
      boardUpdate (boardUpdate b' (0, homeRank p.turn) none) (3, homeRank p.turn)
        (some ⟨p.turn, .rook⟩)
    else b') ≤ B b'
    split
    · next h =>
      obtain ⟨king, src, dst⟩ := h
      apply rook
      have see := (castle_rook p m hm.1 king src).1 dst
      unfold b'
      rw [if_neg (fun e => by have h' := e.1; simp [king] at h')]
      simp [b, src, dst, boardUpdate, see]
    · split
      · next h =>
        obtain ⟨king, src, dst⟩ := h
        apply rook
        have see := (castle_rook p m hm.1 king src).2 dst
        unfold b'
        rw [if_neg (fun e => by have h' := e.1; simp [king] at h')]
        simp [b, src, dst, boardUpdate, see]
      · exact Nat.le_refl _
  have nonpawn : B (play p m).board ≤ B p.board ∧
      (B (play p m).board = B p.board →
        p.board m.src ≠ some ⟨p.turn,.pawn⟩ ∧ p.board m.dst = none) := by
    rw [ha] at h₁
    by_cases pawn : k = .pawn
    · subst k
      have hp : PawnMove p m := by simpa using move
      have decrease : w m.dst v < w m.src (some ⟨p.turn,.pawn⟩) := by
        unfold v
        rw [ha, Option.map_some]
        exact pawn_drop_tight p m hp w (fun _ _ _ => rfl)
      constructor
      · omega
      · intro eq
        omega
    · simp only [if_neg pawn] at move
      have prom : m.promotion = none := move.1
      have same : w m.dst v = w m.src (some ⟨p.turn,k⟩) := by
        simp [v, ha, prom, w, pawn]
      refine ⟨by omega, fun eq => ⟨by simp [ha, pawn], ?_⟩⟩
      have zero : w m.dst (p.board m.dst) = 0 := by omega
      cases hd' : p.board m.dst with
      | none => rfl
      | some pc =>
        rw [hd'] at zero
        simp only [w] at zero
        split at zero
        · split at zero <;> omega
        · omega
  refine ⟨nonpawn.1, fun eq => ?_⟩
  obtain ⟨h, d⟩ := nonpawn.2 eq
  simp [Game.next, play, h, d]

theorem weight_ranked : Ranked weight := by
  intro p m hm
  obtain ⟨down,keep⟩ := explicit_board_descent ⟨p,1,[]⟩ m hm
  refine ⟨down,fun resetM => ?_⟩
  change weight (play p m).board ≤ weight p.board at down
  have neq : weight (play p m).board ≠ weight p.board := by
    intro eq
    have hc := (keep eq).1
    unfold reset at resetM
    simp [Game.next,resetM] at hc
  omega

theorem weight_initial : weight initial.pos.board = 128 := by decide

#print axioms weight_ranked
#print axioms weight_initial
end ChessStaticThreshold
