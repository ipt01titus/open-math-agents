import B7Retreat

/-!
Exact geometry of the residual direct Rxb8+ branch. In the case
where neither a white queen nor a white bishop occupies a4, the six
formerly open immediate continuations have the following legal
black replies. The recursive continuation certificates are external
and are NOT proved by this file.
-/
namespace ChessB7Sixteen
open ChessB7Rules ChessB7Decisions
open ChessB7Retreat (upper exteriorWhite b7 b8 e8 shell b2 b3 b4 wP)
set_option maxHeartbeats 16000000
set_option maxRecDepth 10000

abbrev a4 : Square := (0,3)
abbrev c6 : Square := (2,5)
abbrev d7 : Square := (3,6)
abbrev d6 : Square := (3,5)
abbrev f6 : Square := (5,5)
abbrev c4 : Square := (2,3)
abbrev e4 : Square := (4,3)
abbrev g4 : Square := (6,3)

def upperMatches (b localBoard : Board) := ∀ s, upper s → b s = localBoard s
def emptyLower (b : Board) := ∀ s, ¬ upper s → b s = none

def capturedRookBoard : Board :=
  boardUpdate (shell 0) b8 (some ⟨.white,.rook⟩)

def recaptureBoard : Board :=
  boardUpdate (boardUpdate (shell 0) c6 none) b8 (some ⟨.black,.knight⟩)

theorem recapture_empty : emptyLower recaptureBoard := by
  unfold emptyLower
  decide

theorem clear_project {b a : Board} (hm : upperMatches b a) (he : emptyLower a)
    {s t : Square} (hc : Clear b s t) : Clear a s t := by
  intro u hu
  by_cases up : upper u
  · rw [← hm u up]; exact hc u hu
  · exact he u up

theorem reaches_project {b a : Board} (hm : upperMatches b a) (he : emptyLower a)
    {s t : Square} {p : Piece} (hr : Reaches b p s t) : Reaches a p s t := by
  cases p with
  | mk col kind =>
    cases kind <;> simp only [Reaches] at hr ⊢
    all_goals first | exact hr | exact ⟨hr.1,clear_project hm he hr.2⟩

theorem local_d7_queen : ∀ s : Square, ¬ upper s →
    Reaches recaptureBoard ⟨.white,.queen⟩ s d7 → s = a4 := by decide
theorem local_d7_bishop : ∀ s : Square, ¬ upper s →
    Reaches recaptureBoard ⟨.white,.bishop⟩ s d7 → s = a4 := by decide
theorem local_b8_queen : ∀ s : Square, ¬ upper s →
    Reaches recaptureBoard ⟨.white,.queen⟩ s b8 → s.1 = (1 : Fin 8) := by decide
theorem local_b8_rook : ∀ s : Square, ¬ upper s →
    Reaches recaptureBoard ⟨.white,.rook⟩ s b8 → s.1 = (1 : Fin 8) := by decide
theorem local_knight_d6 : ∀ s : Square, ¬ upper s →
    KnightJump s d6 → s = c4 ∨ s = e4 := by
  unfold KnightJump
  decide
theorem local_knight_f6 : ∀ s : Square, ¬ upper s →
    KnightJump s f6 → s = e4 ∨ s = g4 := by
  unfold KnightJump
  decide

theorem d7_source {b : Board} {s : Square} {kind : Kind}
    (hm : upperMatches b recaptureBoard) (hl : ¬ upper s)
    (hk : kind = .queen ∨ kind = .bishop)
    (hr : Reaches b ⟨.white,kind⟩ s d7) : s = a4 := by
  have hh := reaches_project hm recapture_empty hr
  rcases hk with rfl | rfl
  · exact local_d7_queen s hl hh
  · exact local_d7_bishop s hl hh

theorem b8_source {b : Board} {s : Square} {kind : Kind}
    (hm : upperMatches b recaptureBoard) (hl : ¬ upper s)
    (hk : kind = .queen ∨ kind = .rook)
    (hr : Reaches b ⟨.white,kind⟩ s b8) : s.1 = (1 : Fin 8) := by
  have hh := reaches_project hm recapture_empty hr
  rcases hk with rfl | rfl
  · exact local_b8_queen s hl hh
  · exact local_b8_rook s hl hh

abbrev Case := Fin 7
def src (r : Case) : Square :=
  match r.val with
  | 0 => c6
  | 1 | 2 | 5 => d7
  | 3 | 4 => (4,5)
  | _ => (4,6)
def dst (r : Case) : Square :=
  match r.val with
  | 0 => b8
  | 1 | 2 => (2,7)
  | 3 | 4 => d7
  | 5 => d6
  | _ => f6
def moving (r : Case) : Piece :=
  ⟨.black, match r.val with
    | 0 => .knight
    | 1 | 2 | 5 => .queen
    | 3 | 4 => .bishop
    | _ => .pawn⟩
def victim (r : Case) : Option Piece :=
  match r.val with
  | 0 => some ⟨.white,.rook⟩
  | 1 | 2 => none
  | 3 => some ⟨.white,.bishop⟩
  | 4 => some ⟨.white,.queen⟩
  | _ => some ⟨.white,.knight⟩

def pre (r : Case) : Board :=
  if r = 0 then capturedRookBoard else
  match r.val with
  | 1 => boardUpdate recaptureBoard b8 (some ⟨.white,.rook⟩)
  | 2 => boardUpdate recaptureBoard b8 (some ⟨.white,.queen⟩)
  | _ => boardUpdate recaptureBoard (dst r) (victim r)

def post (r : Case) : Board :=
  boardUpdate (boardUpdate (pre r) (src r) none) (dst r) (some (moving r))

def response (r : Case) : Move := ⟨src r,dst r,none⟩
def excludedPin (b : Board) : Prop :=
  b a4 ≠ some ⟨.white,.bishop⟩ ∧ b a4 ≠ some ⟨.white,.queen⟩

theorem src_upper : ∀ r : Case, upper (src r) := by decide
theorem dst_upper : ∀ r : Case, upper (dst r) := by decide
theorem pre_src : ∀ r : Case, pre r (src r) = some (moving r) := by decide
theorem pre_dst : ∀ r : Case, pre r (dst r) = victim r := by decide
theorem path_clear : ∀ (r : Case) (s : Square), Between (src r) s (dst r) →
    upper s ∧ pre r s = none := by decide
theorem pre_reaches : ∀ r : Case, Reaches (pre r) (moving r) (src r) (dst r) := by decide
theorem moving_black (r : Case) : (moving r).color = .black := rfl
theorem moving_not_king : ∀ r : Case, (moving r).kind ≠ .king := by decide
theorem pawn_case : ∀ r : Case, (moving r).kind = .pawn → r = 6 := by decide
theorem post_empty (r : Case) : emptyLower (post r) := by
  have hh : ∀ (r : Case) (s : Square), ¬ upper s → post r s = none := by decide
  exact hh r

theorem post_king : ∀ (r : Case) (s : Square), post r s = some ⟨.black,.king⟩ → s = e8 := by decide

theorem invader_never_checks (k : Kind) : ∀ (r : Case) (s : Square),
    upper s → post r s = some ⟨.white,k⟩ → ¬ Reaches (post r) ⟨.white,k⟩ s e8 := by
  cases k <;> decide

theorem outside_attack_only (k : Kind) : ∀ (r : Case) (s : Square),
    ¬ upper s → Reaches (post r) ⟨.white,k⟩ s e8 →
      r ≠ 0 ∧ s = a4 ∧ (k = .bishop ∨ k = .queen) := by
  cases k <;> decide

theorem kingSafe (b : Board) (r : Case) (hm : upperMatches b (post r))
    (hw : exteriorWhite b) (hpin : r = 0 ∨ excludedPin b) : ¬ InCheck b .black := by
  rintro ⟨k,hk,a,pc,ha,hcol,hr⟩
  have ku : upper k := by
    by_cases h : upper k
    · exact h
    · have hbad := hw k ⟨.black,.king⟩ h hk
      contradiction
  have ke : k = e8 := post_king r k ((hm k ku).symm.trans hk)
  subst k
  cases pc with
  | mk col kind =>
    have hc : col = .white := hcol
    subst col
    have hreach := reaches_project hm (post_empty r) hr
    by_cases au : upper a
    · exact invader_never_checks kind r a au ((hm a au).symm.trans ha) hreach
    · obtain ⟨hn,ha4,hk⟩ := outside_attack_only kind r a au hreach
      subst a
      rcases hpin with h | h
      · exact hn h
      · rcases hk with rfl | rfl
        · exact h.1 ha
        · exact h.2 ha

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
    (hm : upperMatches g.board (pre r)) (hw : exteriorWhite g.board)
    (hpin : r = 0 ∨ excludedPin g.board) :
    Legal g (response r) ∧ upperMatches (play g (response r)).board (post r) := by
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
  refine ⟨⟨?_,?_⟩,hnext⟩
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
        -- This is the ordinary e7xf6 capture, not en passant.
        unfold PawnMove
        refine ⟨Or.inr (Or.inr ⟨?_,Or.inl ⟨⟨.white,.knight⟩,hd,?_⟩⟩),?_⟩
        · rw [ht]; unfold PawnDiagonal; decide
        · rw [ht]; rfl
        · rw [ht]; decide
      · exact ⟨rfl,Or.inl reaches⟩
  · rw [ht]
    apply kingSafe _ r hnext
    · intro s pc hu hp
      rw [low hu] at hp
      exact hw s pc hu hp
    · rcases hpin with e | e
      · exact Or.inl e
      · exact Or.inr (by
          unfold excludedPin at *
          rw [low (by decide : ¬ upper a4)]
          exact e)

-- The same b-file restriction still holds after either of the
-- pawn recaptures used when a4 is occupied.
def afterKnightPawn (side : Bool) : Board :=
  if side then boardUpdate (boardUpdate recaptureBoard (6,6) none) f6 (some ⟨.black,.pawn⟩)
  else boardUpdate (boardUpdate recaptureBoard (4,6) none) d6 (some ⟨.black,.pawn⟩)

theorem pawnrecapture_empty (side : Bool) : emptyLower (afterKnightPawn side) := by
  cases side <;> unfold emptyLower <;> decide

theorem pawnrecapture_b8 (kind : Kind) (hk : kind = .queen ∨ kind = .rook) :
    ∀ (side : Bool) (s : Square), ¬ upper s →
      Reaches (afterKnightPawn side) ⟨.white,kind⟩ s b8 → s.1 = (1 : Fin 8) := by
  rcases hk with rfl | rfl <;> intro side <;> cases side <;> decide

theorem pawnrecapture_source {b : Board} {side : Bool} {s : Square} {kind : Kind}
    (hm : upperMatches b (afterKnightPawn side)) (hl : ¬ upper s)
    (hk : kind = .queen ∨ kind = .rook)
    (hr : Reaches b ⟨.white,kind⟩ s b8) : s.1 = (1 : Fin 8) :=
  pawnrecapture_b8 kind hk side s hl (reaches_project hm (pawnrecapture_empty side) hr)

theorem prefix_ray : ∀ (s t : Square), ¬ upper s → s.1 = (1 : Fin 8) →
    Between s t b7 → Between s t b8 := by decide

/-- Works for the OTHER heavy piece, whether rook or queen.
    The previous geometric stacking theorem never used its kind. -/
theorem only_b3 (before later : Board) (p f r : Square)
    (hp : p = b2 ∨ p = b3 ∨ p = b4)
    (fl : ¬ upper f) (rl : ¬ upper r)
    (ff : f.1 = (1 : Fin 8)) (rf : r.1 = (1 : Fin 8))
    (distinct : f ≠ r) (rp : r ≠ p)
    (other : before r ≠ none) (pawn : later p ≠ none)
    (firstClear : Clear before f b7) (otherClear : Clear later r b8) :
    p = b2 ∧ f = b4 ∧ r = b3 := by
  apply ChessB7Retreat.only_stacked_rooks before later p f r hp fl rl ff rf distinct rp other pawn firstClear
  intro t ht
  exact otherClear t (prefix_ray r t rl rf ht)

#print axioms d7_source
#print axioms b8_source
#print axioms legal_response
#print axioms pawnrecapture_source
#print axioms only_b3
end ChessB7Sixteen
