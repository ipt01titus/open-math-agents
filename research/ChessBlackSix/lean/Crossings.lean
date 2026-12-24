import BlackH2
import OwnCaptures

/-! Count only fresh arrivals of White in ranks five to eight.
A reserve of possible starting squares pays for consecutive crossings.
The reserve argument works even without a reachable-position hypothesis. -/

namespace BlackCrossings
open OMA.S_wp_first_move_advantage_in_chess OMA.R_wp_first_move_advantage_in_chess_R2
open ChessBoundedSearch BlockCount.ChessKingsPersist

def charge (m : Move) : Nat := if m.src.2.val < 4 ∧ 4 ≤ m.dst.2.val then 1 else 0
def weight (s : Square) (v : Option Piece) : ℤ :=
  if s.2.val < 4 ∧ ∃ q, v = some q ∧ q.color = .white ∧
      (2 ≤ s.2.val ∨ q.kind = .queen ∨ q.kind = .rook ∨ q.kind = .bishop) then 1 else 0

def reserve (b : Board) := ∑ s, weight s (b s)

theorem sizes (s : Square) (v : Option Piece) : 0 ≤ weight s v ∧ weight s v ≤ 1 := by
  unfold weight; split <;> decide

theorem positive (b : Board) : 0 ≤ reserve b :=
  Finset.sum_nonneg fun s _ => (sizes s (b s)).1

theorem five : reserve initial.pos.board = 5 := by decide +kernel

open Finset in
theorem change_at (b : Board) (s : Square) (v : Option Piece) :
    reserve (Function.update b s v) = reserve b + weight s v - weight s (b s) := by
  let f := fun t => weight t (Function.update b s v t)
  let k := fun t => weight t (b t)
  have he : (∑ t ∈ univ.erase s, f t) = ∑ t ∈ univ.erase s, k t := by
    apply sum_congr rfl
    intro t ht
    simp [f,k,Function.update_of_ne (mem_erase.mp ht).1]
  have h₁ := univ.sum_erase_add f (mem_univ s)
  have h₂ := univ.sum_erase_add k (mem_univ s)
  change (∑ t, f t) = (∑ t, k t) + _ - _
  have hf : f s = weight s v := by simp [f]
  have hk : k s = weight s (b s) := rfl
  omega

theorem ready {p : Position} {m : Move} (hm : Legal p m) (t : p.turn = .white)
    (lo : m.src.2.val < 4) (hi : 4 ≤ m.dst.2.val) :
    weight m.src (p.board m.src) = 1 := by
  obtain ⟨⟨c,k⟩,src,col,_,how⟩ := hm.1
  change c = p.turn at col
  unfold weight
  rw [if_pos]
  refine ⟨lo,_,src,col.trans t,?_⟩
  by_cases low : 2 ≤ m.src.2.val
  · exact .inl low
  have far : 2 < rankDist m.src m.dst := by unfold rankDist rankOf; omega
  have noCastle : ¬ (CastleShort p m ∨ CastleLong p m) := by
    rintro (⟨_,dst,_⟩|⟨_,dst,_⟩) <;> simp [dst,t,homeRank] at hi
  cases k <;> simp [Reaches,noCastle] at how ⊢
  · have := how.2.2
    omega
  · rcases how.2 with ⟨_,h⟩|⟨_,h⟩ <;> omega
  · rcases how.1 with h|h|h
    · have := h.2.1
      simp [rankOf,t,forward] at this
      omega
    · have := h.2.2.1
      simp [rankOf,t,forward] at this
      omega
    · have := h.1.2
      simp [rankOf,t,forward] at this
      omega

private theorem rook_shift (b : Board) (a t : Square) (d : Color) (same : a.2 = t.2)
    (h : b a = some ⟨d,.rook⟩) :
    reserve (Function.update (Function.update b a none) t (some ⟨d,.rook⟩)) ≤ reserve b := by
  rw [change_at, change_at, h, show weight a none = 0 by simp [weight]]
  have eq : weight a (some ⟨d,.rook⟩) = weight t (some ⟨d,.rook⟩) := by simp [weight,same]
  have := (sizes t (Function.update b a none t)).1
  omega

set_option maxHeartbeats 600000 in
theorem step_cost {p : Position} {m : Move} (hm : Legal p m) :
    reserve (play p m).board ≤ reserve p.board +
      (if p.turn = .black then (0 : ℤ) else 1 - 2 * (charge m : ℤ)) := by
  let moved := (p.board m.src).map (fun pc => match m.promotion with
    | some k => (⟨pc.color,k⟩ : Piece) | none => pc)
  let b₁ : Board := Function.update (Function.update p.board m.src none) m.dst moved
  let b₂ : Board := if p.board m.src = some ⟨p.turn,.pawn⟩ ∧ m.src.1 ≠ m.dst.1 ∧ p.board m.dst = none then
      Function.update b₁ (m.dst.1,m.src.2) none else b₁
  obtain ⟨pc, hs, turn, dst, _⟩ := hm.1
  have sep : m.dst ≠ m.src := fun eq => dst pc (eq.symm ▸ hs) turn
  have base : reserve b₁ ≤ reserve p.board +
      (if p.turn = .black then (0 : ℤ) else 1 - 2 * (charge m : ℤ)) := by
    dsimp only [b₁]
    rw [change_at, change_at, Function.update_of_ne sep, show weight m.src none = 0 by simp [weight]]
    have := (sizes m.src (p.board m.src)).1
    have := (sizes m.dst (p.board m.dst)).1
    split
    · rename_i h
      have zero : weight m.dst moved = 0 := by
        cases pr : m.promotion <;> simp [weight,moved,hs,pr,turn,h]
      omega
    · rename_i h
      have w : p.turn = .white := FirstCapture.opposite h
      unfold charge
      split
      · rename_i z
        have := ready hm w z.1 z.2
        have zero : weight m.dst moved = 0 := by simp [weight,Nat.not_lt.mpr z.2]
        omega
      · have := (sizes m.dst moved).2
        omega
  have ep : reserve b₂ ≤ reserve b₁ := by
    dsimp only [b₂]
    split
    · rw [change_at, show weight (m.dst.1,m.src.2) none = 0 by simp [weight]]
      have := (sizes (m.dst.1,m.src.2) (b₁ (m.dst.1,m.src.2))).1
      omega
    · rfl
  refine le_trans ?_ (ep.trans base)
  change reserve (ite _ (Function.update (Function.update b₂ _ none) _ _) (ite _ (Function.update (Function.update b₂ _ none) _ _) b₂)) ≤ _
  split
  · rename_i h
    obtain ⟨hk, hsrc, hdst⟩ := h
    apply rook_shift
    · rfl
    have old := ChessCaptureHistory.short_rook hm hk hsrc hdst
    have epOff : b₂ = b₁ := by simp [b₂, hk]
    simpa [epOff, b₁, hsrc, hdst, Function.update_apply] using old
  · split
    · rename_i h
      obtain ⟨hk,hsrc,hdst⟩ := h
      apply rook_shift
      · rfl
      have old := ChessCaptureHistory.long_rook hm hk hsrc hdst
      have epOff : b₂ = b₁ := by simp [b₂, hk]
      simpa [epOff, b₁, hsrc, hdst, Function.update_apply] using old
    · rfl

/-- With after = true White can continue even after using the last
crossing, until just before another one. With after = false the
guarantee need only include the last crossing and Black's reply. -/
def Crossings (r : Nat) (after : Bool) : Prop :=
  ∃ S : Nat → Game → Prop, S r initial ∧
    ∀ n g, S n g →
      (Checkmate g.pos → g.pos.turn ≠ .black) ∧
      ((∀ o, ¬ Ended g o) →
        if g.pos.turn = .black then CanClaimDraw g ∨ ∃ m, Legal g.pos m ∧ S n (g.next m)
        else ∀ m, Legal g.pos m → (0 < n ∨ (after = true ∧ charge m = 0)) →
          S (n - charge m) (g.next m))

theorem necessary_crossings (h : H2) (r : Nat) (after : Bool) : Crossings r after := by
  refine ⟨fun _ => Guarantees .black (nonloss .black),BlackH2.sufficient h,?_⟩
  intro n g win
  have short := necessary _ 1 win
  rw [Held] at short
  refine ⟨short.1,?_⟩
  intro live
  cases win with
  | ended e _ => exact (live _ e).elim
  | claim _ t c _ => rw [if_pos t]; exact .inl c
  | move m _ t l w => rw [if_pos t]; exact .inr ⟨m,l,w⟩
  | reply _ t _ w => rw [if_neg t]; exact fun m l _ => w m l

/-- Two units of reserve per extra available crossing. The official
index decreases by one per ply and does not test mate at index zero. -/
def fits (k n : Nat) (g : Game) (after : Bool) : Prop :=
  (k : ℤ) + 2 * reserve g.pos.board ≤ 4 * (n : ℤ) +
    (if g.pos.turn = .black then 2 else 1) + (if after then 2 else 0)

theorem sufficient_crossings {r : Nat} {after : Bool} (size : fits 11801 r initial after)
    (h : Crossings r after) : H2 := by
  obtain ⟨S,root,step⟩ := h
  refine ⟨fun k g => k = 0 ∨ ∃ n, S n g ∧ fits k n g after,
    .inr ⟨r,root,size⟩,?_⟩
  intro k g mem
  rcases mem with impossible | ⟨n,here,size⟩
  · contradiction
  obtain ⟨safe,next⟩ := step n g here
  refine ⟨safe,?_⟩
  intro live
  specialize next live
  unfold fits at size
  by_cases t : g.pos.turn = .black
  · rw [if_pos t] at size next ⊢
    rcases next with claim|⟨m,l,s⟩
    · exact .inl claim
    have swap : (g.next m).pos.turn = .white := congrArg Color.other t
    refine .inr ⟨m,l,.inr ⟨n,s,?_⟩⟩
    have cost := step_cost l
    rw [if_pos t] at cost
    unfold fits
    rw [swap,if_neg (by decide : Color.white ≠ .black),
      show (g.next m).pos = play g.pos m from rfl]
    omega
  rw [if_neg t] at size next ⊢
  intro m l
  by_cases zero : k = 0
  · exact .inl zero
  have turn : g.pos.turn = .white := FirstCapture.opposite t
  have swap : (g.next m).pos.turn = .black := congrArg Color.other turn
  have cost := step_cost l
  rw [if_neg t] at cost
  have admitMove : 0 < n ∨ (after = true ∧ charge m = 0) := by
    have := positive (play g.pos m).board
    have := positive g.pos.board
    cases after <;> simp at size ⊢ <;> omega
  refine .inr ⟨_,next m l admitMove,?_⟩
  unfold fits
  rw [if_pos swap,show (g.next m).pos = play g.pos m from rfl]
  omega

theorem exact_crossings : H2 ↔ Crossings 2952 true := by
  apply Iff.intro (fun h => necessary_crossings h _ _)
  apply sufficient_crossings
  unfold fits
  rw [five]
  decide

theorem exact_through : H2 ↔ Crossings 2953 false := by
  apply Iff.intro (fun h => necessary_crossings h _ _)
  apply sufficient_crossings
  unfold fits
  rw [five]
  decide

#print axioms step_cost
#print axioms exact_crossings
#print axioms exact_through
end BlackCrossings
