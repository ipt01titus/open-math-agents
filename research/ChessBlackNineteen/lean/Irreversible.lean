import StaticThreshold

/-! Port of the board-descent lemma from the accepted R2.H2.R1
reduction by @winsid96. Changes: finite List.sum instead of Mathlib
Finset.sum, boardUpdate specialized to Board, and core Lean tactics.
Explicitly not a new proof of R2.H2. -/
namespace ChessStaticThreshold
open ChessB7Rules

theorem weight_update_list (w : Square → Option Piece → Nat) (b : Board)
    (a : Square) (v : Option Piece) (xs : List Square)
    (hm : a ∈ xs) (hn : xs.Nodup) :
    (xs.map (fun s => w s (boardUpdate b a v s))).sum + w a (b a) =
      (xs.map (fun s => w s (b s))).sum + w a v := by
  induction xs with
  | nil => simp at hm
  | cons x xs ih =>
    obtain ⟨notmem,nodup⟩ := List.nodup_cons.mp hn
    by_cases e : x = a
    · subst x
      have es : xs.map (fun s => w s (boardUpdate b a v s)) =
          xs.map (fun s => w s (b s)) := by
        apply List.map_congr_left
        intro s hs
        have hne : s ≠ a := fun e => notmem (e ▸ hs)
        simp [boardUpdate,hne]
      simp only [List.map_cons,List.sum_cons]
      rw [es]
      simp [boardUpdate]
      omega
    · have hmem : a ∈ xs := (List.mem_cons.mp hm).resolve_left (Ne.symm e)
      have t := ih hmem nodup
      simp only [List.map_cons,List.sum_cons,boardUpdate,if_neg e]
      simp only [boardUpdate] at t
      omega

theorem squares_nodup : squares.Nodup := by
  unfold squares
  have rows (fs : List (Fin 8)) (hn : fs.Nodup) :
      (fs.flatMap (fun f => (List.finRange 8).map (fun r => (f,r)))).Nodup := by
    induction fs with
    | nil => simp
    | cons f fs ih =>
      obtain ⟨hnf,hnfs⟩ := List.nodup_cons.mp hn
      rw [List.flatMap_cons,List.nodup_append]
      refine ⟨?_,ih hnfs,?_⟩
      · change List.Pairwise (fun a b : Square => a ≠ b) _
        rw [List.pairwise_map]
        exact (List.nodup_finRange 8).imp (fun h e => h (congrArg Prod.snd e))
      · intro a ha b hb eq
        obtain ⟨r,_,rfl⟩ := List.mem_map.mp ha
        obtain ⟨g,hg,hb⟩ := List.mem_flatMap.mp hb
        obtain ⟨s,_,rfl⟩ := List.mem_map.mp hb
        have e : f = g := congrArg Prod.fst eq
        exact hnf (e.symm ▸ hg)
  exact rows _ (List.nodup_finRange 8)

theorem weight_update (w : Square → Option Piece → Nat) (b : Board)
    (a : Square) (v : Option Piece) :
    (squares.map (fun s => w s (boardUpdate b a v s))).sum + w a (b a) =
      (squares.map (fun s => w s (b s))).sum + w a v :=
  weight_update_list w b a v squares (squares_all a) squares_nodup

theorem pawn_drop (p : Position) (m : Move) (h : PawnMove p m)
    (w : Square → Option Piece → Nat)
    (spec : ∀ s c k, w s (some ⟨c,k⟩) =
      if k = .pawn then (if c = .white then 9 - s.2.val else 2 + s.2.val) else 1) :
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
  · rcases hp with hp | hp | hp | hp <;> simp [hp, spec] <;> split <;> omega
  · rw [hp]
    cases ht : p.turn <;> simp [rankOf, ht, forward, spec] at progress ⊢ <;> omega

theorem castle_rook (p : Position) (m : Move) (hm : PseudoLegal p m)
    (hk : p.board m.src = some ⟨p.turn, .king⟩)
    (hs : m.src = (4, homeRank p.turn)) :
    (m.dst = (6, homeRank p.turn) → p.board (7, homeRank p.turn) = some ⟨p.turn,.rook⟩) ∧
    (m.dst = (2, homeRank p.turn) → p.board (0, homeRank p.turn) = some ⟨p.turn,.rook⟩) := by
  obtain ⟨pc, ha, _, _, mov⟩ := hm
  have eq := Option.some.inj (ha.symm.trans hk)
  subst pc
  simp only [if_neg (by decide : Kind.king ≠ Kind.pawn), Reaches] at mov
  rcases mov.2 with step | ⟨_, short | long⟩
  · have dist := step.2.1
    constructor <;> intro hd <;> rw [hs, hd] at dist <;> change 2 ≤ 1 at dist <;> omega
  · exact ⟨fun _ => short.2.2.2.2.1, fun hd => by
      have e := short.2.1.symm.trans hd
      exact absurd (congrArg Prod.fst e) (by decide : (6 : Fin 8) ≠ 2)⟩
  · exact ⟨fun hd => by
      have e := long.2.1.symm.trans hd
      exact absurd (congrArg Prod.fst e) (by decide : (2 : Fin 8) ≠ 6),
      fun _ => long.2.2.2.2.1⟩

/- Reversible moves cannot create an en passant field. Every clock
reset strictly decreases a function of the board alone. -/
set_option maxHeartbeats 4000000 in
theorem board_descent :
    ∃ B : Board → Nat, ∀ (g : Game) (m : Move), Legal g.pos m →
      B (g.next m).pos.board ≤ B g.pos.board ∧
      (B (g.next m).pos.board = B g.pos.board →
        g.clock ≤ (g.next m).clock ∧ (g.next m).pos.enPassant = none) := by
  let w : Square → Option Piece → Nat := fun s x => match x with
    | none => 0
    | some pc => if pc.kind = .pawn then
        (if pc.color = .white then 9 - s.2.val else 2 + s.2.val) else 1
  let B : Board → Nat := fun b => (squares.map fun s => w s (b s)).sum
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
  refine ⟨B, ?_⟩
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
        exact pawn_drop p m hp w (fun _ _ _ => rfl)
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


#print axioms board_descent
end ChessStaticThreshold
