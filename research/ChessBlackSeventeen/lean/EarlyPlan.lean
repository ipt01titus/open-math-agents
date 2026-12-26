import B7King

/-! Legal moves in the new early-capture handoffs.  All lower-rank
    squares are universally quantified.  The charged-event game
    search is a separate certificate, not a result of this file. -/
namespace ChessEarlySeventeen
open ChessB7Rules ChessB7Decisions
open ChessB7Retreat (upper exteriorWhite e8)
open ChessB7Sixteen (upperMatches emptyLower)
set_option maxHeartbeats 32000000
set_option maxRecDepth 10000

abbrev Step := Fin 10
abbrev Case := Step
def black (k : Kind) : Option Piece := some ⟨.black,k⟩
def white (k : Kind) : Option Piece := some ⟨.white,k⟩

-- Board immediately before White's fourth turn in the opening.
def base (s : Square) : Option Piece :=
  match s.1.val, s.2.val with
  | 0,7 | 7,7 => black .rook
  | 3,7 => black .queen
  | 4,7 => black .king
  | 5,7 => black .bishop
  | 6,7 => black .knight
  | 0,6 | 1,6 | 2,6 | 4,6 | 5,6 | 6,6 | 7,6 | 3,5 => black .pawn
  | 2,5 => black .knight
  | 4,5 => black .bishop
  | _,_ => none

def relocate (b : Board) (s t : Square) (k : Kind) : Board :=
  boardUpdate (boardUpdate b s none) t (black k)

def q0 : Board := boardUpdate base (4,6) (white .queen)
def q1 : Board := relocate q0 (3,7) (4,6) .queen
def q2 : Board := relocate q1 (6,7) (5,5) .knight
def q3 : Board := relocate q2 (4,6) (3,6) .queen
def q4 : Board := relocate q3 (0,7) (2,7) .rook
def b0 : Board := boardUpdate base (3,5) (white .bishop)
def b1 : Board := relocate b0 (2,6) (3,5) .pawn
def b2 : Board := relocate b1 (6,7) (5,5) .knight
def b3 : Board := relocate b2 (3,7) (3,6) .queen
def b4 : Board := relocate b3 (0,7) (2,7) .rook

def pre (r : Case) : Board :=
  match r.val with
  | 0 => q0 | 1 => q1 | 2 => q2 | 3 => q3 | 4 => q4
  | 5 => b0 | 6 => b1 | 7 => b2 | 8 => b3 | _ => b4
def src (r : Case) : Square :=
  match r.val with
  | 0 | 7 => (3,7) | 1 | 6 => (6,7) | 2 => (4,6)
  | 3 | 8 => (0,7) | 4 | 9 => (2,7) | _ => (2,6)
def dst (r : Case) : Square :=
  match r.val with
  | 0 => (4,6) | 1 | 6 => (5,5) | 2 | 7 => (3,6)
  | 3 | 8 => (2,7) | 4 | 9 => (0,7) | _ => (3,5)
def moving (r : Case) : Piece :=
  ⟨.black, match r.val with
  | 0 | 2 | 7 => .queen | 1 | 6 => .knight | 5 => .pawn | _ => .rook⟩
def victim (r : Case) : Option Piece :=
  match r.val with
  | 0 => white .queen | 5 => white .bishop | _ => none
def post (r : Case) : Board :=
  boardUpdate (boardUpdate (pre r) (src r) none) (dst r) (some (moving r))
def response (r : Case) : Move := ⟨src r,dst r,none⟩
theorem src_upper : ∀ r : Case, upper (src r) := by decide
theorem dst_upper : ∀ r : Case, upper (dst r) := by decide
theorem pre_src : ∀ r : Case, pre r (src r) = some (moving r) := by decide
theorem pre_dst : ∀ r : Case, pre r (dst r) = victim r := by decide
theorem path_clear : ∀ (r : Case) (s : Square), Between (src r) s (dst r) →
    upper s ∧ pre r s = none := by decide
theorem pre_reaches : ∀ r : Case, Reaches (pre r) (moving r) (src r) (dst r) := by decide
theorem moving_black (r : Case) : (moving r).color = .black := rfl
theorem moving_not_king : ∀ r : Case, (moving r).kind ≠ .king := by decide
theorem pawn_case : ∀ r : Case, (moving r).kind = .pawn → r = 5 := by decide
theorem post_empty (r : Case) : emptyLower (post r) := by
  have hh : ∀ (r : Case) (s : Square), ¬ upper s → post r s = none := by decide
  exact hh r

theorem post_king : ∀ (r : Case) (s : Square), post r s = some ⟨.black,.king⟩ → s = e8 := by decide


theorem outside_no_check (k : Kind) : ∀ (r : Case) (s : Square),
    ¬ upper s → ¬ Reaches (post r) ⟨.white,k⟩ s e8 := by
  cases k <;> decide
theorem inside_no_check (k : Kind) : ∀ (r : Case) (s : Square),
    upper s → post r s = some ⟨.white,k⟩ →
      ¬ Reaches (post r) ⟨.white,k⟩ s e8 := by
  cases k <;> decide
theorem kingSafe (b : Board) (r : Case) (hm : upperMatches b (post r))
    (hw : exteriorWhite b) : ¬ InCheck b .black :=
  ChessB7King.projected_safe b (post r) e8 hm (post_empty r) hw
    (post_king r) (fun k s => outside_no_check k r s)
    (fun k s => inside_no_check k r s)

theorem board_after (g : Position) (r : Case) (ht : g.turn = .black)
    (hm : upperMatches g.board (pre r)) :
    (play g (response r)).board =
      boardUpdate (boardUpdate g.board (src r) none) (dst r) (some (moving r)) := by
  have hs := (hm (src r) (src_upper r)).trans (pre_src r)
  have hd := (hm (dst r) (dst_upper r)).trans (pre_dst r)
  have hnk := moving_not_king r
  have noep : ¬ (g.board (src r) = some ⟨.black,.pawn⟩ ∧
        (src r).1 ≠ (dst r).1 ∧ g.board (dst r) = none) := by
    rw [hs,hd]
    intro h
    have hp : (moving r).kind = .pawn := congrArg Piece.kind (Option.some.inj h.1)
    have h6 := pawn_case r hp
    subst r
    have hbad := h.2.2
    contradiction
  have notKing : g.board (src r) ≠ some ⟨.black,.king⟩ := by
    rw [hs]
    intro h
    exact hnk (congrArg Piece.kind (Option.some.inj h))
  have noep' : ¬ (moving r = ⟨.black,.pawn⟩ ∧
        (src r).1 ≠ (dst r).1 ∧ g.board (dst r) = none) := by
    intro h
    exact noep ⟨hs.trans (congrArg some h.1),h.2⟩
  have notKing' : moving r ≠ ⟨.black,.king⟩ := by
    intro h
    exact notKing (hs.trans (congrArg some h))
  simp [play,response,hs,ht,noep',notKing']

theorem legal_response (g : Position) (r : Case) (ht : g.turn = .black)
    (hm : upperMatches g.board (pre r)) (hw : exteriorWhite g.board) :
    Legal g (response r) ∧ upperMatches (play g (response r)).board (post r) ∧ exteriorWhite (play g (response r)).board := by
  have hs := (hm (src r) (src_upper r)).trans (pre_src r)
  have hd := (hm (dst r) (dst_upper r)).trans (pre_dst r)
  have hc : Clear g.board (src r) (dst r) := by
    intro s h
    obtain ⟨hu,he⟩ := path_clear r s h
    exact (hm s hu).trans he
  have rr := pre_reaches r
  have reaches : Reaches g.board (moving r) (src r) (dst r) := by
    cases hk : (moving r).kind <;> simp only [Reaches,hk] at rr ⊢
    all_goals first | exact rr | exact ⟨rr.1,hc⟩
  have hb := board_after g r ht hm
  have hnext : upperMatches (play g (response r)).board (post r) := by
    intro s hu
    rw [hb]
    simp [post,boardUpdate,hm s hu]
  have low {s : Square} (h : ¬ upper s) : (play g (response r)).board s = g.board s := by
    rw [hb]
    have hn : s ≠ src r := fun e => h (e ▸ src_upper r)
    have hd' : s ≠ dst r := fun e => h (e ▸ dst_upper r)
    simp [boardUpdate,hn,hd']
  have hwhite : exteriorWhite (play g (response r)).board := by
    intro s pc hu hp
    rw [low hu] at hp
    exact hw s pc hu hp
  refine ⟨⟨?_,?_⟩,hnext,hwhite⟩
  · refine ⟨moving r,hs,ht.symm,?_,?_⟩
    · intro q hq
      change g.board (dst r) = some q at hq
      rw [hd] at hq
      rw [ht]
      have hv : ∀ r : Case, (victim r).map Piece.color ≠ some .black := by decide
      intro hqcol
      exact hv r (by rw [hq]; simp [hqcol])
    · split
      · next hp =>
        have h6 := pawn_case r hp
        subst r
        -- This is the ordinary c7xd6 capture, not en passant.
        unfold PawnMove
        refine ⟨Or.inr (Or.inr ⟨?_,Or.inl ⟨⟨.white,.bishop⟩,hd,?_⟩⟩),?_⟩
        · rw [ht]; unfold PawnDiagonal; decide
        · rw [ht]; rfl
        · rw [ht]; decide
      · exact ⟨rfl,Or.inl reaches⟩
  · rw [ht]
    exact kingSafe _ r hnext hwhite

def next (r : Step) : Step :=
  match r.val with
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 3
  | 5 => 6 | 6 => 7 | 7 => 8 | 8 => 9 | _ => 8

theorem chain : ∀ (r : Step) (s : Square), post r s = pre (next r) s := by decide
theorem post_black : ∀ (r : Step) (s : Square) (p : Piece),
    post r s = some p → p.color = .black := by decide

def goodBoard (b : Board) (p : Board) : Prop :=
  upperMatches b p ∧ exteriorWhite b

theorem update_lower {b : Board} {p : Board} {x : Square} {v : Option Piece}
    (h : goodBoard b p) (hx : ¬ upper x)
    (hv : ∀ pc, v = some pc → pc.color = .white) :
    goodBoard (boardUpdate b x v) p := by
  constructor
  · intro s hs
    have ne : s ≠ x := fun e => hx (e ▸ hs)
    simp [boardUpdate,ne,h.1 s hs]
  · intro s pc hs hpc
    by_cases e : s = x
    · subst s
      exact hv pc (by simpa [boardUpdate] using hpc)
    · exact h.2 s pc hs (by simpa [boardUpdate,e] using hpc)

/-- A legal White move to its own half cannot change any upper square,
    even if it is a castling move or an en-passant capture. -/
theorem white_lower_preserves (g : Position) (p : Board) (m : Move)
    (ht : g.turn = .white) (h : goodBoard g.board p)
    (hblack : ∀ s pc, p s = some pc → pc.color = .black)
    (hl : PseudoLegal g m) (hd : ¬ upper m.dst) :
    goodBoard (play g m).board p := by
  obtain ⟨pc,hsrc,hcolor,_,_⟩ := hl
  have hw : pc.color = .white := hcolor.trans ht
  have hs : ¬ upper m.src := by
    intro hu
    have hb := hblack m.src pc ((h.1 m.src hu).symm.trans hsrc)
    rw [hw] at hb
    contradiction
  let moved : Option Piece := (g.board m.src).map fun pc =>
    match m.promotion with
    | some k => ⟨pc.color,k⟩
    | none => pc
  let b1 := boardUpdate (boardUpdate g.board m.src none) m.dst moved
  have h1 : goodBoard b1 p := by
    apply update_lower (update_lower h hs (by simp)) hd
    intro q hq
    unfold moved at hq
    rw [hsrc] at hq
    cases hp : m.promotion <;> simp [hp] at hq <;> subst q <;> exact hw
  let b2 := if g.board m.src = some ⟨g.turn,.pawn⟩ ∧
      m.src.1 ≠ m.dst.1 ∧ g.board m.dst = none then
      boardUpdate b1 (m.dst.1,m.src.2) none else b1
  have h2 : goodBoard b2 p := by
    unfold b2
    split
    · exact update_lower h1 hs (by simp)
    · exact h1
  have home : ∀ f : Fin 8, ¬ upper (f,homeRank g.turn) := by
    intro f
    rw [ht]
    simp [upper,homeRank]
  change goodBoard
    (if g.board m.src = some ⟨g.turn,.king⟩ ∧
        m.src = (4,homeRank g.turn) ∧ m.dst = (6,homeRank g.turn) then
      boardUpdate (boardUpdate b2 (7,homeRank g.turn) none)
        (5,homeRank g.turn) (some ⟨g.turn,.rook⟩)
     else if g.board m.src = some ⟨g.turn,.king⟩ ∧
        m.src = (4,homeRank g.turn) ∧ m.dst = (2,homeRank g.turn) then
      boardUpdate (boardUpdate b2 (0,homeRank g.turn) none)
        (3,homeRank g.turn) (some ⟨g.turn,.rook⟩)
     else b2) p
  split
  · apply update_lower (update_lower h2 (home 7) (by simp)) (home 5)
    intro q hq; cases Option.some.inj hq; exact ht
  · split
    · apply update_lower (update_lower h2 (home 0) (by simp)) (home 3)
      intro q hq; cases Option.some.inj hq; exact ht
    · exact h2


/-- After an early recapture, every later uncharged move can be
    answered by the next step of the finite chain.  The two cycles
    3↔4 and 8↔9 support arbitrarily many lower-destination moves. -/
theorem wait_round (g : Position) (r : Step) (m : Move)
    (ht : g.turn = .white) (h : goodBoard g.board (post r))
    (hl : Legal g m) (hd : ¬ upper m.dst) :
    ¬ Checkmate (play g m) ∧
    Legal (play g m) (response (next r)) ∧
    goodBoard (play (play g m) (response (next r))).board (post (next r)) ∧
    (play (play g m) (response (next r))).turn = .white := by
  have ht' : (play g m).turn = .black := by simp [play,ht,Color.other]
  have h' := white_lower_preserves g (post r) m ht h (post_black r) hl.1 hd
  have hm : upperMatches (play g m).board (pre (next r)) := by
    intro s hs
    exact (h'.1 s hs).trans (chain r s)
  obtain ⟨legal,hn,hw⟩ := legal_response (play g m) (next r) ht' hm h'.2
  refine ⟨?_,legal,⟨hn,hw⟩,?_⟩
  · intro hm
    exact hm.2 ⟨response (next r),legal⟩
  · simp [play,ht,Color.other]
#print axioms legal_response
#print axioms chain
#print axioms wait_round
end ChessEarlySeventeen
