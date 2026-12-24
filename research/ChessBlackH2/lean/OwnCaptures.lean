import Thirty

/-!
Capture stages for a single defending side, counting only captures it makes.
At the last stage no safety hypothesis is needed. A bare opposing king cannot
deliver check to a legally protected king. The stage before it still allows
arbitrarily many opposing moves within the rules, including captures.

The weighted-sum arguments follow the material lemmas in ChessBlockBudget.
-/
namespace OwnCaptures
open OMA.S_wp_first_move_advantage_in_chess FirstCapture ChessBoundedSearch
open BlockCount.ChessKingsPersist

/-- Count men of a single color, including its king. -/
def unit (c : Color) (v : Option Piece) : ℤ :=
  if v.map Piece.color = some c then 1 else 0
def men (c : Color) (b : Board) := ∑ s, unit c (b s)

theorem nonnegative (c : Color) (v : Option Piece) : 0 ≤ unit c v := by
  unfold unit; split <;> decide

open Finset in
theorem change_at (c : Color) (b : Board) (s : Square) (v : Option Piece) :
    men c (Function.update b s v) = men c b + unit c v - unit c (b s) := by
  let f := fun t => unit c (Function.update b s v t)
  let k := fun t => unit c (b t)
  have he : (∑ t ∈ univ.erase s, f t) = ∑ t ∈ univ.erase s, k t := by
    apply sum_congr rfl
    intro t ht
    simp [f,k,Function.update_of_ne (mem_erase.mp ht).1]
  have h₁ := univ.sum_erase_add f (mem_univ s)
  have h₂ := univ.sum_erase_add k (mem_univ s)
  change (∑ t, f t) = (∑ t, k t) + _ - _
  have hf : f s = unit c v := by simp [f]
  have hk : k s = unit c (b s) := rfl
  omega

private theorem rook_shift (c : Color) (b : Board) (a t : Square) (d : Color)
    (h : b a = some ⟨d,.rook⟩) :
    men c (Function.update (Function.update b a none) t (some ⟨d,.rook⟩)) ≤ men c b := by
  rw [change_at, change_at, h, show unit c none = 0 by rfl]
  have := nonnegative c (Function.update b a none t)
  omega

/-- Legal moves cannot create men, including promotions. -/
theorem move_bound (c : Color) {p : Position} {m : Move} (hm : Legal p m) :
    men c (play p m).board ≤ men c p.board - unit c (p.board m.dst) := by
  let moved := (p.board m.src).map (fun pc => match m.promotion with
    | some k => (⟨pc.color,k⟩ : Piece) | none => pc)
  let b₁ : Board := Function.update (Function.update p.board m.src none) m.dst moved
  let b₂ : Board := if p.board m.src = some ⟨p.turn,.pawn⟩ ∧ m.src.1 ≠ m.dst.1 ∧ p.board m.dst = none then
      Function.update b₁ (m.dst.1,m.src.2) none else b₁
  obtain ⟨pc, hs, turn, dst, _⟩ := hm.1
  have sep : m.dst ≠ m.src := fun eq => dst pc (eq.symm ▸ hs) turn
  have base : men c b₁ = men c p.board - unit c (p.board m.dst) := by
    dsimp only [b₁]
    rw [change_at, change_at, Function.update_of_ne sep, hs]
    cases promo : m.promotion <;> simp [moved, hs, promo, unit]
  have ep : men c b₂ ≤ men c b₁ := by
    dsimp only [b₂]
    split
    · rw [change_at, show unit c none = 0 by rfl]
      have := nonnegative c (b₁ (m.dst.1,m.src.2))
      omega
    · rfl
  rw [← base]
  apply le_trans _ ep
  change men c (ite _ (Function.update (Function.update b₂ _ none) _ _) (ite _ (Function.update (Function.update b₂ _ none) _ _) b₂)) ≤ _
  split
  · rename_i h
    obtain ⟨hk, hsrc, hdst⟩ := h
    apply rook_shift
    have old := ChessCaptureHistory.short_rook hm hk hsrc hdst
    have epOff : b₂ = b₁ := by simp [b₂, hk]
    simpa [epOff, b₁, hsrc, hdst, Function.update_apply] using old
  · split
    · rename_i h
      obtain ⟨hk,hsrc,hdst⟩ := h
      apply rook_shift
      have old := ChessCaptureHistory.long_rook hm hk hsrc hdst
      have epOff : b₂ = b₁ := by simp [b₂, hk]
      simpa [epOff, b₁, hsrc, hdst, Function.update_apply] using old
    · rfl

theorem monotone (c : Color) {p : Position} {m : Move} (hm : Legal p m) :
    men c (play p m).board ≤ men c p.board := by
  have := nonnegative c (p.board m.dst)
  have := move_bound c hm
  omega

theorem capture_cost {p : Position} {m : Move} (valid : Valid p)
    (hm : Legal p m) (cap : capture p m) :
    men p.turn.other (play p m).board + 1 ≤ men p.turn.other p.board := by
  by_cases taken : p.board m.dst = none
  · obtain ⟨pawn,file⟩ := cap.resolve_left (not_not.mpr taken)
    obtain ⟨pc, hs, _, _, how⟩ := hm.1
    rw [pawn] at hs
    cases hs
    have move : PawnMove p m := by simpa using how
    have bad : fileOf m.dst ≠ fileOf m.src := by
      intro eq
      apply file
      unfold fileOf at eq
      exact Fin.ext (by exact_mod_cast eq.symm)
    have diag : PawnDiagonal p.turn m.src m.dst ∧ p.enPassant = some m.dst := by
      rcases move.1 with h | h | ⟨a, h | h⟩
      · exact (bad h.1).elim
      · exact (bad h.1).elim
      · obtain ⟨_,h,_⟩ := h
        simp [taken] at h
      · exact ⟨a,h⟩
    have last := valid.ep m.src m.dst diag.2 diag.1
    have ds : (m.dst.1,m.src.2) ≠ m.src := fun eq => file (congrArg Prod.fst eq).symm
    have dd : (m.dst.1,m.src.2) ≠ m.dst := by
      intro eq
      have rank := congrArg (fun x : Square => (x.2.val : ℤ)) eq
      have step := diag.1.2
      cases col : p.turn <;> simp [col,forward,rankOf] at rank step <;> omega
    have dstsrc : m.dst ≠ m.src := fun eq => file (congrArg Prod.fst eq).symm
    let moved : Option Piece := (p.board m.src).map fun pc => match m.promotion with
      | some k => ⟨pc.color,k⟩ | none => pc
    have board : (play p m).board = Function.update
        (Function.update (Function.update p.board m.src none) m.dst moved) (m.dst.1,m.src.2) none := by
      cases h : m.promotion <;> simp [play,pawn,file,taken,moved,h]
    rw [board,change_at,change_at,change_at,
      Function.update_of_ne dd,Function.update_of_ne ds,Function.update_of_ne dstsrc,last,taken,pawn]
    cases promo : m.promotion <;> simp [moved,pawn,promo,unit]
  · have h := move_bound p.turn.other hm
    obtain ⟨pc,_,_,enemy,_⟩ := hm.1
    have victim : unit p.turn.other (p.board m.dst) = 1 := by
      cases t : p.board m.dst with
      | none => contradiction
      | some q => simp [unit,opposite (enemy q t)]
    rw [victim] at h
    omega

theorem bare_at_one {p : Position} (c : Color) (v : Valid p) (few : men c p.board ≤ 1) :
    ChessBareKing.Bare c p.board := by
  obtain ⟨king,hk⟩ := v.kings c
  intro s pc eq side
  by_contra nonking
  have ne : s ≠ king := by intro e; subst s; rw [hk] at eq; cases eq; exact nonking rfl
  have sub : ({s,king} : Finset Square) ⊆ Finset.univ := Finset.subset_univ _
  have bound := Finset.sum_le_sum_of_subset_of_nonneg (f := fun t => unit c (p.board t)) sub
    (by intro t _ _; exact nonnegative _ _)
  change _ ≤ men c p.board at bound
  simp [ne,eq,hk,side,unit] at bound
  omega

theorem sixteen (c : Color) : men c initial.pos.board = 16 := by
  cases c <;> decide +kernel

/-- Stop after a capture *by d*. An opposing capture is played out in full
like any other opposing move, even if it gives check or promotes. -/
inductive Phase (d : Color) (B : Game → Prop) : Game → Prop where
  | ended {g o} : Ended g o → nonloss d o → Phase d B g
  | claim {g} : (∀ o, ¬ Ended g o) → g.pos.turn = d → CanClaimDraw g → Phase d B g
  | move {g} (m : Move) : (∀ o, ¬ Ended g o) → g.pos.turn = d → Legal g.pos m →
      (capture g.pos m → B (g.next m)) →
      (¬ capture g.pos m → Phase d B (g.next m)) → Phase d B g
  | reply {g} : (∀ o, ¬ Ended g o) → g.pos.turn ≠ d →
      (∀ m, Legal g.pos m → Phase d B (g.next m)) → Phase d B g

/-- Zero uses no terminal test. -/
def phases (d : Color) : Nat → Game → Prop
  | 0 => fun _ => True
  | n+1 => Phase d (phases d n)

theorem necessary (d : Color) (n : Nat) (g : Game) (h : Guarantees d (nonloss d) g) :
    phases d n g := by
  induction n generalizing g with
  | zero => trivial
  | succ n ih =>
    rw [phases]
    induction h with
    | ended e f => exact .ended e f
    | claim live turn claim _ => exact .claim live turn claim
    | move m live turn l child rec =>
      exact .move m live turn l (fun _ => ih _ child) (fun _ => rec)
    | reply live turn _ _ rec => exact .reply live turn rec

def bound (d : Color) (n : Nat) (g : Game) : Prop :=
  Valid g.pos ∧ men d.other g.pos.board ≤ (n : ℤ) + 1

theorem keep {d : Color} {n : Nat} {g : Game} {m : Move}
    (i : bound d n g) (l : Legal g.pos m) : bound d n (g.next m) :=
  ⟨next_valid i.1 l, le_trans (monotone _ l) i.2⟩

theorem spend {d : Color} {n : Nat} {g : Game} {m : Move}
    (i : bound d (n+1) g) (turn : g.pos.turn = d)
    (l : Legal g.pos m) (cap : capture g.pos m) : bound d n (g.next m) := by
  subst d
  refine ⟨next_valid i.1 l,?_⟩
  change men _ (play g.pos m).board ≤ _
  have := capture_cost i.1 l cap
  have := i.2
  omega

theorem exact_at (d : Color) (n : Nat) (g : Game) (i : bound d n g) :
    phases d n g ↔ Guarantees d (nonloss d) g := by
  refine ⟨?_, necessary d n g⟩
  induction n generalizing g with
  | zero =>
    intro _
    have few : men d.other g.pos.board ≤ 1 := by simpa using i.2
    exact ChessBareKing.full_nonloss d g (bare_at_one _ i.1 few) i.1.lastSafe
  | succ n ih =>
    rw [phases]
    intro h
    induction h with
    | ended e f => exact .ended e f
    | claim live turn claim => exact .claim live turn claim (draw d)
    | @move g m live turn l done _ rec =>
      apply Guarantees.move m live turn l
      by_cases cap : capture g.pos m
      · exact ih _ (spend i turn l cap) (done cap)
      · exact rec cap (keep i l)
    | reply live turn _ rec =>
      exact .reply live turn (fun _ => draw d) (fun m l => rec m l (keep i l))

theorem fifteen (d : Color) :
    phases d 15 initial ↔ Guarantees d (nonloss d) initial :=
  exact_at _ _ _ ⟨initial_valid,by rw [sixteen]; decide⟩

/-- No legal play from the standard setup can reach checkmate against
the defender after its fifteenth capture. Victories earlier than that are
still possible and must be prevented by actual defensive choices. -/
inductive Route (d : Color) : Nat → Game → Prop where
  | start : Route d 0 initial
  | step {n g} (m : Move) : Route d n g → Legal g.pos m →
    Route d (if g.pos.turn = d ∧ capture g.pos m then n+1 else n) (g.next m)

theorem route_cost {d : Color} {n : Nat} {g : Game} (r : Route d n g) :
    Valid g.pos ∧ men d.other g.pos.board + n ≤ 16 := by
  induction r with
  | start => exact ⟨initial_valid,by rw [sixteen]; decide⟩
  | @step n g m _ l ih =>
    refine ⟨next_valid ih.1 l,?_⟩
    change men d.other (play g.pos m).board + _ ≤ _
    split
    · rename_i h
      have drop := capture_cost ih.1 l h.2
      rw [h.1] at drop
      omega
    · have := monotone d.other l
      omega

theorem no_mate_after_fifteen {d : Color} {n : Nat} {g : Game}
    (r : Route d n g) (mate : Checkmate g.pos) (t : g.pos.turn = d) : n ≤ 14 := by
  subst d
  obtain ⟨v,h⟩ := route_cost r
  by_contra bad
  have few : men g.pos.turn.other g.pos.board ≤ 1 := by omega
  exact v.lastSafe (ChessBareKing.bare_check_is_mutual (bare_at_one _ v few) mate.1)

#print axioms capture_cost
#print axioms exact_at
#print axioms fifteen
#print axioms no_mate_after_fifteen
end OwnCaptures
