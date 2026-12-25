import History

/-!
A White landing is any White move ending on ranks five through eight.
Log only White promotions, including the square colour for bishops.
The pawn ledger counts *all* previously used pawn landings, including
the ones made by pawns which have since disappeared.
-/

namespace WhiteLedger
open OMA.S_wp_first_move_advantage_in_chess BlackBishop
open BlockCount.ChessCaptureHistory

abbrev Class := Kind × Bool

def tag (s : Square) (k : Kind) : Class :=
  (k, if k = .bishop then decide ((s.1.val + s.2.val) % 2 = 1) else false)

def events (p : Position) (m : Move) : List Class :=
  if p.turn = .white then (m.promotion.map (tag m.dst)).toList else []

def charge (p : Position) (m : Move) : Nat :=
  if p.board m.src = some ⟨.white,.pawn⟩ ∧ 4 ≤ m.dst.2.val then 1 else 0

/-- Only the first r landings are required to be nonpawn. -/
inductive Journey (r : Nat) : Nat → Nat → List Class → Position → Prop
  | start : Journey r 0 0 [] initial.pos
  | next {n k t p} (m : Move) : Journey r n k t p → Legal p m →
      (n < r → charge p m = 0) →
      Journey r (count n p m) (k + charge p m) (events p m ++ t) (play p m)

def sum (w : Square → Option Piece → ℤ) (b : Board) := ∑ s, w s (b s)

open Finset in
private theorem update_sum (w : Square → Option Piece → ℤ) (b : Board)
    (s : Square) (v : Option Piece) :
    sum w (Function.update b s v) = sum w b + w s v - w s (b s) := by
  let f := fun t => w t (Function.update b s v t)
  let k := fun t => w t (b t)
  have he : (∑ t ∈ univ.erase s, f t) = ∑ t ∈ univ.erase s, k t := by
    apply sum_congr rfl
    intro t ht
    simp [f,k,Function.update_of_ne (mem_erase.mp ht).1]
  have h₁ := univ.sum_erase_add f (mem_univ s)
  have h₂ := univ.sum_erase_add k (mem_univ s)
  change (∑ t, f t) = (∑ t, k t) + _ - _
  have hf : f s = w s v := by simp [f]
  have hk : k s = w s (b s) := rfl
  omega

def moved (p : Position) (m : Move) : Option Piece :=
  (p.board m.src).map (fun pc => match m.promotion with
    | some k => (⟨pc.color,k⟩ : Piece) | none => pc)

-- Generalize the board update argument of ChessCaptureHistory.material_move.
private theorem gain {p : Position} {m : Move} (hm : Legal p m)
    (w : Square → Option Piece → ℤ)
    (nn : ∀ a v, 0 ≤ w a v) (zero : ∀ a, w a none = 0)
    (rook : ∀ a b c, w a (some ⟨c,.rook⟩) = w b (some ⟨c,.rook⟩)) :
    sum w (play p m).board ≤ sum w p.board +
      (w m.dst (moved p m) - w m.src (p.board m.src)) - w m.dst (p.board m.dst) := by
  have shift (b : Board) (a t : Square) (c : Color)
      (h : b a = some ⟨c,.rook⟩) :
      sum w (Function.update (Function.update b a none) t (some ⟨c,.rook⟩)) ≤ sum w b := by
    rw [update_sum,update_sum,h,zero,rook a t]
    have := nn t (Function.update b a none t)
    omega
  let b₁ : Board := Function.update (Function.update p.board m.src none) m.dst (moved p m)
  let b₂ : Board := if p.board m.src = some ⟨p.turn,.pawn⟩ ∧ m.src.1 ≠ m.dst.1 ∧ p.board m.dst = none then
      Function.update b₁ (m.dst.1,m.src.2) none else b₁
  obtain ⟨pc, hs, turn, dst, _⟩ := hm.1
  have sep : m.dst ≠ m.src := fun eq => dst pc (eq.symm ▸ hs) turn
  have base : sum w b₁ ≤ sum w p.board +
      (w m.dst (moved p m) - w m.src (p.board m.src)) - w m.dst (p.board m.dst) := by
    dsimp only [b₁]
    rw [update_sum,update_sum,Function.update_of_ne sep,zero]
    omega
  have ep : sum w b₂ ≤ sum w b₁ := by
    dsimp only [b₂]
    split
    · rw [update_sum,zero]
      have := nn (m.dst.1,m.src.2) (b₁ (m.dst.1,m.src.2))
      omega
    · rfl
  refine le_trans ?_ (ep.trans base)
  change sum w (ite _ (Function.update (Function.update b₂ _ none) _ _) (ite _ (Function.update (Function.update b₂ _ none) _ _) b₂)) ≤ _
  split
  · rename_i h
    obtain ⟨hk, hsrc, hdst⟩ := h
    apply shift
    have old := short_rook hm hk hsrc hdst
    have epOff : b₂ = b₁ := by simp [b₂, hk]
    simpa [epOff, b₁, hsrc, hdst, Function.update_apply] using old
  · split
    · rename_i h
      obtain ⟨hk,hsrc,hdst⟩ := h
      apply shift
      have old := long_rook hm hk hsrc hdst
      have epOff : b₂ = b₁ := by simp [b₂, hk]
      simpa [epOff, b₁, hsrc, hdst, Function.update_apply] using old
    · rfl

def excess (a : Square) (v : Option Piece) : ℤ :=
  if v = some ⟨.white,.pawn⟩ then ((a.2.val - 3 : Nat) : ℤ) else 0

private theorem nonneg (a : Square) (v : Option Piece) : 0 ≤ excess a v := by
  unfold excess; split <;> omega


private theorem pawn_step {p : Position} {m : Move} (pm : PawnMove p m)
    (turn : p.turn = .white) (hi : 4 ≤ m.dst.2.val) :
    m.dst.2.val = m.src.2.val + 1 := by
  rcases pm.1 with h|h|h
  · have eq := h.2.1
    simp [rankOf,turn,forward] at eq
    omega
  · have eq := h.2.2.1
    have start := h.2.1
    simp [rankOf,turn,forward,pawnRank] at eq start
    omega
  · have eq := h.1.2
    simp [rankOf,turn,forward] at eq
    omega

private theorem advance {p : Position} {m : Move} (l : Legal p m) :
    excess m.dst (moved p m) + 4 * ((events p m).length : ℤ)
      ≤ excess m.src (p.board m.src) + (charge p m : ℤ) := by
  obtain ⟨⟨c,k⟩,hs,t,_,how⟩ := l.1
  change c = p.turn at t
  subst c
  by_cases turn : p.turn = .white
  · by_cases pawn : k = .pawn
    · subst k
      have pm : PawnMove p m := by simpa using how
      have h := pm.2
      cases pr : m.promotion with
      | none =>
        by_cases hi : 4 ≤ m.dst.2.val
        · have e := pawn_step pm turn hi
          simp [excess,moved,hs,turn,events,pr,charge,hi]
          omega
        · simp [excess,moved,hs,turn,events,pr,charge,hi]
          omega
      | some a =>
        split at h
        · rename_i last
          have high : m.dst.2.val = 7 := by rw [last,turn]; rfl
          have e := pawn_step pm turn (by omega)
          have val : a ≠ .pawn := by
            rcases h with h|h|h|h <;> simp [pr] at h <;> simp [h]
          simp [excess,moved,hs,turn,events,pr,charge,val,high]
          omega
        · simp [pr] at h
    · have h : m.promotion = none := by
        simp [pawn] at how
        exact how.1
      simp [excess,moved,hs,turn,events,h,charge,pawn]
  · cases pr : m.promotion <;> simp [events,turn,excess,hs,moved,pr,charge]

theorem budget {r n k t p} (h : Journey r n k t p) :
    sum excess p.board + 4 * (t.length : ℤ) ≤ k := by
  induction h with
  | start => decide +kernel
  | @next n k t p m _ l _ ih =>
    have inc := gain l excess nonneg (by intro a; simp [excess])
      (by intro a b c; simp [excess])
    have cost := advance l
    have := nonneg m.dst (p.board m.dst)
    rw [List.length_append]
    omega

theorem spent {r n k t p} (h : Journey r n k t p) : k ≤ n-r := by
  induction h with
  | start => simp
  | @next n k t p m _ l quiet ih =>
    by_cases small : n < r
    · rw [quiet small]
      omega
    unfold charge
    split
    · rename_i hit
      obtain ⟨pc, hs, turn, _⟩ := l.1
      rw [hit.1] at hs
      cases hs
      change Color.white = p.turn at turn
      rw [count,if_pos ⟨turn.symm,hit.2⟩]
      omega
    · unfold count; split <;> omega

/-- Each White promotion consumes at least four distinct pawn landings. -/
theorem promotion_cost {r n k t p} (h : Journey r n k t p) :
    4 * t.length ≤ n-r := by
  have b := budget h
  have z : 0 ≤ sum excess p.board := Finset.sum_nonneg fun a _ => nonneg a (p.board a)
  have := spent h
  omega

theorem at_most_one {r n k t p} (h : Journey r n k t p) (few : n ≤ r+7) :
    t.length ≤ 1 := by
  have := promotion_cost h
  omega


/-- In particular, even after a promotion on landing five and arbitrarily
many quiet exterior moves, a second promotion cannot occur by landing eight. -/
theorem first_nonpawn {n k t p} (h : Journey 1 n k t p) (few : n ≤ 8) :
    t.length ≤ 1 := at_most_one h few

def point (x : Class) (s : Square) (v : Option Piece) : ℤ :=
  if v.map Piece.color = some .white ∧
      v.map (fun q => tag s q.kind) = some x then 1 else 0

def stock (x : Class) (b : Board) := sum (point x) b

private theorem point_nn (x : Class) (a : Square) (v : Option Piece) :
    0 ≤ point x a v := by
  unfold point; split <;> decide

private theorem tag_stays {p : Position} {m : Move} {c : Color} {k : Kind}
    (l : Legal p m) (src : p.board m.src = some ⟨c,k⟩) :
    tag m.dst k = tag m.src k := by
  by_cases b : k = .bishop
  · subst k
    obtain ⟨pc, hs, _, _, how⟩ := l.1
    rw [src] at hs
    cases hs
    simp [Reaches] at how
    have d := how.2.1.2
    simp [rankDist,rankOf,fileDist,fileOf] at d
    unfold tag
    have e : (m.dst.1.val + m.dst.2.val) % 2 = (m.src.1.val + m.src.2.val) % 2 := by omega
    rw [e]
  · simp [tag,b]

private theorem piece_gain (x : Class) {p : Position} {m : Move} (l : Legal p m) :
    point x m.dst (moved p m) ≤ point x m.src (p.board m.src) +
      ((events p m).count x : ℤ) := by
  obtain ⟨⟨c,k⟩,hs,t,_⟩ := l.1
  change c = p.turn at t
  subst c
  have eq := tag_stays l hs
  cases pr : m.promotion with
  | none => simp [events,moved,hs,pr,point,eq]
  | some a =>
    by_cases w : p.turn = .white
    · have nn := point_nn x m.src (p.board m.src)
      have good : point x m.dst (moved p m) = ((events p m).count x : ℤ) := by
        by_cases hit : tag m.dst a = x
        · simp [moved,hs,w,pr,point,events,hit]
        · simp [moved,hs,w,pr,point,events,hit]
      omega
    · simp [moved,hs,w,pr,point,events]

/-- Every promoted class has its own credit. In particular a promotion
to a rook can never increase the available queen or light-bishop count. -/
theorem material {r n k t p} (h : Journey r n k t p) (x : Class) :
    stock x p.board ≤ stock x initial.pos.board + (t.count x : ℤ) := by
  induction h with
  | start => simp
  | @next n k t p m _ l _ ih =>
    have inc := gain l (point x) (point_nn x)
      (by intro a; simp [point]) (by intro a b c; simp [point,tag])
    have cost := piece_gain x l
    have := point_nn x m.dst (p.board m.dst)
    rw [List.count_append]
    unfold stock at *
    omega

/-- A common optional extra piece suffices, not one extra per kind. -/
theorem one_credit {n k t p} (h : Journey 1 n k t p) (few : n ≤ 8) :
    ∃ e : Option Class, ∀ x : Class,
      stock x p.board ≤ stock x initial.pos.board + if e = some x then 1 else 0 := by
  have len := first_nonpawn h few
  cases t with
  | nil =>
    refine ⟨none, fun x => ?_⟩
    simpa using material h x
  | cons y ys =>
    have emp : ys = [] := by simpa using len
    subst ys
    refine ⟨some y,fun x => ?_⟩
    by_cases eq : y = x
    · simpa [eq] using material h x
    · simpa [eq,List.count_cons] using material h x


/-- With one White promotion, landing five leaves every other White pawn
on ranks 1–4. Even at landing six they can at most reach rank 5. -/
theorem other_pawns {n k t p} (h : Journey 1 n k t p) (promo : t ≠ [])
    {a : Square} (pawn : p.board a = some ⟨.white,.pawn⟩) :
    a.2.val + 2 ≤ n := by
  have b := budget h
  have small := spent h
  have cost : excess a (p.board a) ≤ sum excess p.board :=
    Finset.single_le_sum (f := fun s => excess s (p.board s))
      (fun s _ => nonneg s (p.board s)) (Finset.mem_univ _)
  have len : 0 < t.length := List.length_pos_iff.mpr promo
  simp [pawn,excess] at cost
  omega

/-- A more detailed trace counts occupied White destination squares.
En passant can only remove an extra pawn, so this is a conservative
debit even in that case. -/
inductive Account (r : Nat) : Nat → Nat → List Class → (Class → ℤ) → Position → Prop
  | start : Account r 0 0 [] (fun _ => 0) initial.pos
  | next {n k t d p} (m : Move) : Account r n k t d p → Legal p m →
      (n < r → charge p m = 0) →
      Account r (count n p m) (k + charge p m) (events p m ++ t)
        (fun x => d x + point x m.dst (p.board m.dst)) (play p m)

theorem Account.journey {r n k t d p} (h : Account r n k t d p) : Journey r n k t p := by
  induction h with
  | start => exact .start
  | next m _ l f ih => exact .next m ih l f

theorem Journey.account {r n k t p} (h : Journey r n k t p) : ∃ d, Account r n k t d p := by
  induction h with
  | start => exact ⟨_,.start⟩
  | next m _ l f ih =>
    obtain ⟨d,a⟩ := ih
    exact ⟨_,.next m a l f⟩

theorem net_stock {r n k t d p} (h : Account r n k t d p) (x : Class) :
    stock x p.board + d x ≤ stock x initial.pos.board + (t.count x : ℤ) := by
  induction h with
  | start => simp
  | @next n k t d p m _ l _ ih =>
    have inc := gain l (point x) (point_nn x)
      (by intro a; simp [point]) (by intro a b c; simp [point,tag])
    have cost := piece_gain x l
    rw [List.count_append]
    unfold stock at *
    dsimp only
    omega

theorem queen_initial : stock (.queen,false) initial.pos.board = 1 := by decide +kernel
theorem light_initial : stock (.bishop,true) initial.pos.board = 1 := by decide +kernel
theorem dark_initial : stock (.bishop,false) initial.pos.board = 1 := by decide +kernel
theorem knights_initial : stock (.knight,false) initial.pos.board = 2 := by decide +kernel
theorem rooks_initial : stock (.rook,false) initial.pos.board = 2 := by decide +kernel

/-- When k ≤ 3 no promotion has yet occurred, even if the total landing
count is much larger. -/
theorem no_promotion {r n k t p} (h : Journey r n k t p) (small : k ≤ 3) : t = [] := by
  have b := budget h
  have z : 0 ≤ sum excess p.board := Finset.sum_nonneg fun a _ => nonneg a (p.board a)
  exact List.length_eq_zero_iff.mp (by omega)

theorem route {r n k t p} (h : Journey r n k t p) (pos : 0 < r) : Route n p := by
  induction h with
  | start => exact .start
  | @next n k t p m _ l no ih =>
    refine .next m ih l ?_
    intro z _ hi pawn
    have := no (by omega)
    simp [charge,pawn,hi] at this


-- The following two update lemmas specialize the same source tracing
-- argument used by History.lean, here to obtain a common class witness.
private theorem update_piece {b : Board} {c : Color} {k : Kind} {t s : Square} {v : Option Piece}
    (hv : v ≠ some ⟨c,k⟩)
    (h : Function.update b s v t = some ⟨c,k⟩) : b t = some ⟨c,k⟩ := by
  by_cases e : t = s <;> simp_all

private theorem play_piece_source {p : Position} {m : Move} {c : Color} {k : Kind} {t : Square}
    (nr : k ≠ .rook) (h : (play p m).board t = some ⟨c,k⟩) :
    (t ≠ m.src ∧ p.board t = some ⟨c,k⟩) ∨
    (t = m.dst ∧ (p.board m.src).map (fun pc => match m.promotion with
      | some k => (⟨pc.color,k⟩ : Piece) | none => pc) = some ⟨c,k⟩) := by
  let moved := (p.board m.src).map (fun pc => match m.promotion with
    | some k => (⟨pc.color,k⟩ : Piece) | none => pc)
  let b₁ : Board := Function.update (Function.update p.board m.src none) m.dst moved
  let b₂ : Board := if p.board m.src = some ⟨p.turn,.pawn⟩ ∧ m.src.1 ≠ m.dst.1 ∧ p.board m.dst = none then
      Function.update b₁ (m.dst.1,m.src.2) none else b₁
  have hb : b₂ t = some ⟨c,k⟩ := by
    change (ite _ (Function.update (Function.update b₂ _ none) _ _) (ite _ (Function.update (Function.update b₂ _ none) _ _) b₂)) t = _ at h
    split at h
    · exact update_piece (by simp) (update_piece (by simp; exact fun _ => Ne.symm nr) h)
    · split at h
      · exact update_piece (by simp) (update_piece (by simp; exact fun _ => Ne.symm nr) h)
      · exact h
  have hb₁ : b₁ t = some ⟨c,k⟩ := by
    dsimp only [b₂] at hb
    split at hb
    · exact update_piece (by simp) hb
    · exact hb
  by_cases ed : t = m.dst
  · exact Or.inr ⟨ed, by change moved = _; simpa only [b₁, ed, Function.update_self] using hb₁⟩
  · have hh : Function.update p.board m.src none t = some ⟨c,k⟩ := by
      simpa only [b₁, Function.update_of_ne ed] using hb₁
    by_cases es : t = m.src
    · simp [es] at hh
    · exact Or.inl ⟨es, by simpa only [Function.update_of_ne es] using hh⟩


private theorem unique_point {x : Class} {b : Board} (few : stock x b ≤ 1) {s t : Square}
    (hs : point x s (b s) = 1) (ht : point x t (b t) = 1) : s = t := by
  by_contra ne
  have sub : ({s,t} : Finset Square) ⊆ Finset.univ := Finset.subset_univ _
  have bound := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun a => point x a (b a)) sub (fun a _ _ => point_nn x a _)
  rw [Finset.sum_insert (by simpa using ne : s ∉ ({t} : Finset Square)),
      Finset.sum_singleton,hs,ht] at bound
  unfold stock sum at few
  omega

/-- An outside queen or bishop after the last move must come from the same
class before that move. Newly promoted pieces cannot appear outside yet. -/
private theorem outside_origin {p : Position} {m : Move} {t : Square} {k : Kind}
    (l : Legal p m) (lo : Low t) (nr : k ≠ .rook)
    (h : (play p m).board t = some ⟨.white,k⟩) :
    ∃ a, point (tag t k) a (p.board a) = 1 ∧
      ((a = t ∧ t ≠ m.src) ∨ (a = m.src ∧ t = m.dst)) := by
  rcases play_piece_source nr h with ⟨ne,old⟩|⟨rfl,mv⟩
  · exact ⟨t,by simp [point,old],.inl ⟨rfl,ne⟩⟩
  obtain ⟨⟨c,j⟩,hs,turn,_,how⟩ := l.1
  cases pr : m.promotion with
  | none =>
    simp [hs,pr] at mv
    obtain ⟨rfl,rfl⟩ := mv
    have eq := tag_stays l hs
    exact ⟨m.src,by simp [point,hs,eq],.inr ⟨rfl,rfl⟩⟩
  | some a =>
    simp [hs,pr] at mv
    have w : p.turn = .white := (show c = p.turn from turn).symm.trans mv.1
    split at how
    · have promotion := how.2
      split at promotion
      · rename_i high
        simp [Low,high,w,lastRank] at lo
      · simp [pr] at promotion
    · have := how.1
      simp [pr] at this

theorem single_exterior {p : Position} {m : Move} (l : Legal p m)
    (few : stock (.bishop,true) p.board ≤ 1) :
    ∀ a c, Low a → Low c → Light a → Light c →
      (play p m).board a = some ⟨.white,.bishop⟩ →
      (play p m).board c = some ⟨.white,.bishop⟩ → a = c := by
  intro a c la lc fa fc ba bc
  obtain ⟨u,hu,ua⟩ := outside_origin l la (by decide : Kind.bishop ≠ .rook) ba
  obtain ⟨v,hv,vc⟩ := outside_origin l lc (by decide : Kind.bishop ≠ .rook) bc
  unfold Light at fa fc
  rw [show tag a .bishop = (.bishop,true) by simp [tag,fa]] at hu
  rw [show tag c .bishop = (.bishop,true) by simp [tag,fc]] at hv
  have same := unique_point few hu hv
  rcases ua with ⟨rfl,na⟩|⟨rfl,sa⟩ <;> rcases vc with ⟨rfl,nc⟩|⟨rfl,sc⟩ <;> grind

theorem absent_exterior {p : Position} {m : Move} (l : Legal p m)
    (few : stock (.queen,false) p.board ≤ 1) (q : QueenAccounted p m) :
    ∀ a, Low a → (play p m).board a ≠ some ⟨.white,.queen⟩ := by
  intro a lo h
  obtain ⟨u,hu,whereFrom⟩ := outside_origin l lo (by decide : Kind.queen ≠ .rook) h
  change point (.queen,false) u (p.board u) = 1 at hu
  rcases q with gone | ⟨x,hx,loc⟩
  · have ne := gone u
    cases pc : p.board u with
    | none => simp [point,pc] at hu
    | some piece =>
      obtain ⟨c,k⟩ := piece
      simp [point,pc,tag] at hu
      simp [pc,hu] at ne
  · have eq := unique_point few hu
      (show point (.queen,false) x (p.board x) = 1 by simp [point,hx,tag])
    rcases whereFrom with ⟨_,_⟩|⟨_,_⟩ <;> rcases loc with ⟨_,_⟩|⟨_,_⟩ <;> grind


/-- The exterior rule only needs two stock bounds in the position
*before* White plays. The move itself can even be a promotion. -/
theorem guarded {r n k t p} {m : Move} {a : Square}
    (j : Journey r n k t p) (pos : 0 < r)
    (l : Legal p m) (ok : FirstOK n p m)
    (turn : p.turn = .white) (q : QueenAccounted p m)
    (src : (play p m).board a = some ⟨.black,.king⟩)
    (d : Candidate (play p m) a 3) (f : Candidate (play p m) a 5)
    (queens : stock (.queen,false) p.board ≤ 1)
    (lights : stock (.bishop,true) p.board ≤ 1) :
    ¬ Checkmate (play p m) := by
  have t' : (play p m).turn = .black := congrArg Color.other turn
  have u := one_king (Route.next m (route j pos) l ok)
  exact no_mate t' src (fun b h => u _ _ trivial trivial h src)
    ⟨absent_exterior l queens q,single_exterior l lights⟩ d f

/-- If the first two landings were by non-pawns, the previous
two-candidate certificate applies up to and including landing six. -/
theorem through_six {n k t p} {m : Move} {a : Square}
    (j : Journey 2 n k t p) (early : n ≤ 5)
    (l : Legal p m) (ok : FirstOK n p m)
    (turn : p.turn = .white) (q : QueenAccounted p m)
    (src : (play p m).board a = some ⟨.black,.king⟩)
    (d : Candidate (play p m) a 3) (f : Candidate (play p m) a 5) :
    ¬ Checkmate (play p m) := by
  have := spent j
  have e := no_promotion j (by omega)
  apply guarded j (by decide) l ok turn q src d f
  · simpa [e,queen_initial] using material j (.queen,false)
  · simpa [e,light_initial] using material j (.bishop,true)

/-- A previous promotion is harmless for this certificate if it was a
rook, knight or dark-square bishop, or if its class was also captured.
No upper bound on the landing count is needed in this form. -/
theorem paid_promotions {n k t losses p} {m : Move} {a : Square}
    (j : Account 1 n k t losses p)
    (paidQ : (t.count (.queen,false) : ℤ) ≤ losses (.queen,false))
    (paidB : (t.count (.bishop,true) : ℤ) ≤ losses (.bishop,true))
    (l : Legal p m) (ok : FirstOK n p m)
    (turn : p.turn = .white) (q : QueenAccounted p m)
    (src : (play p m).board a = some ⟨.black,.king⟩)
    (d : Candidate (play p m) a 3) (f : Candidate (play p m) a 5) :
    ¬ Checkmate (play p m) := by
  apply guarded j.journey (by decide) l ok turn q src d f
  · have h := net_stock j (.queen,false)
    rw [queen_initial] at h
    omega
  · have h := net_stock j (.bishop,true)
    rw [light_initial] at h
    omega


/-- The extra counters can be introduced on any uninstrumented legal
history from History.lean, with no restriction on exterior moves. -/
theorem of_route {n p} (h : Route n p) :
    ∃ k t d, Account 1 n k t d p := by
  induction h with
  | start => exact ⟨_,_,_,.start⟩
  | @next n p m _ l ok ih =>
    obtain ⟨k,t,d,j⟩ := ih
    refine ⟨_,_,_,.next m j l ?_⟩
    intro small
    unfold charge
    split
    · rename_i pawn
      obtain ⟨pc, hs, turn, _⟩ := l.1
      rw [pawn.1] at hs
      cases hs
      change Color.white = p.turn at turn
      exact False.elim (ok (by omega) turn.symm pawn.2 pawn.1)
    · rfl

theorem no_second {n k t p} {m : Move} (j : Journey 1 n k t p)
    (early : n ≤ 7) (prior : t ≠ []) (l : Legal p m) : events p m = [] := by
  have pos : 0 < t.length := List.length_pos_iff.mpr prior
  have cost := promotion_cost j
  have small : count n p m ≤ 8 := by unfold count; split <;> omega
  have h := first_nonpawn (.next m j l (by intro h; omega)) small
  rw [List.length_append] at h
  exact List.length_eq_zero_iff.mp (by omega)

/-- Captured pieces and all living pieces share the same single credit. -/
theorem one_credit_net {n k t d p} (h : Account 1 n k t d p) (few : n ≤ 8) :
    ∃ e : Option Class, ∀ x : Class,
      stock x p.board + d x ≤ stock x initial.pos.board + if e = some x then 1 else 0 := by
  have len := first_nonpawn h.journey few
  cases t with
  | nil =>
    refine ⟨none, fun x => ?_⟩
    simpa using net_stock h x
  | cons y ys =>
    have emp : ys = [] := by simpa using len
    subst ys
    refine ⟨some y,fun x => ?_⟩
    by_cases eq : y = x
    · simpa [eq] using net_stock h x
    · simpa [eq,List.count_cons] using net_stock h x

/-- Count a class on any set of tracked or untracked squares. -/
def within (s : Finset Square) (x : Class) (b : Board) :=
  ∑ a ∈ s, point x a (b a)

/-- The unknown pieces on the complement of any set s of tracked squares.
The same class credit e works for every s and for every piece class x. -/
theorem exterior_budget {n k t d p} (h : Account 1 n k t d p) (few : n ≤ 8) :
    ∃ e : Option Class, ∀ s : Finset Square, ∀ x : Class,
      within sᶜ x p.board ≤ stock x initial.pos.board +
        (if e = some x then 1 else 0) - d x - within s x p.board := by
  obtain ⟨e,good⟩ := one_credit_net h few
  refine ⟨e,fun s x => ?_⟩
  have a := good x
  have split : within s x p.board + within sᶜ x p.board = stock x p.board :=
    Finset.sum_add_sum_compl s (fun a => point x a (p.board a))
  omega


theorem debit_nn {r n k t d p} (h : Account r n k t d p) (x : Class) : 0 ≤ d x := by
  induction h with
  | start => exact le_rfl
  | @next n k t d p m _ _ _ ih => exact add_nonneg ih (point_nn x m.dst (p.board m.dst))

private theorem unspent {t : List Class} {x : Class} {d : ℤ}
    (few : t.length ≤ 1) (nn : 0 ≤ d) (u : ¬ (t.count x : ℤ) ≤ d) :
    t = [x] ∧ d = 0 := by
  cases t with
  | nil => simp at u; omega
  | cons y ys =>
    have emp : ys = [] := by simpa using few
    subst ys
    by_cases eq : y = x
    · simp [eq] at u ⊢
      omega
    · simp [eq] at u
      omega

/-- Sharp necessary conditions if a two-candidate certificate with the
queen accounted for could fail through landing six. There must already
have been exactly five landings, all four after the first by pawns.
The sole promotion must be an uncancelled queen or light-square bishop.
Every surviving White pawn is still on the outside. -/
theorem mate_exception {n k t losses p} {m : Move} {a : Square}
    (j : Account 1 n k t losses p) (early : n ≤ 5)
    (l : Legal p m) (ok : FirstOK n p m)
    (turn : p.turn = .white) (q : QueenAccounted p m)
    (src : (play p m).board a = some ⟨.black,.king⟩)
    (d : Candidate (play p m) a 3) (f : Candidate (play p m) a 5)
    (mate : Checkmate (play p m)) :
    n = 5 ∧ k = 4 ∧
    ((t = [(.queen,false)] ∧ losses (.queen,false) = 0) ∨
     (t = [(.bishop,true)] ∧ losses (.bishop,true) = 0)) ∧
    (∀ s, p.board s = some ⟨.white,.pawn⟩ → Low s) ∧ events p m = [] := by
  have few := first_nonpawn j.journey (by omega)
  have ex : (t = [(.queen,false)] ∧ losses (.queen,false) = 0) ∨
            (t = [(.bishop,true)] ∧ losses (.bishop,true) = 0) := by
    by_cases qa : (t.count (.queen,false) : ℤ) ≤ losses (.queen,false)
    · right
      exact unspent few (debit_nn j _) (fun ba =>
        paid_promotions j qa ba l ok turn q src d f mate)
    · exact .inl (unspent few (debit_nn j _) qa)
  have pos : t ≠ [] := by rcases ex with h|h <;> simp [h.1]
  have need : 4 ≤ k := by
    by_contra! h
    exact pos (no_promotion j.journey (by omega))
  have small := spent j.journey
  refine ⟨by omega,by omega,ex,?_,no_second j.journey (by omega) pos l⟩
  intro s pawn
  have := other_pawns j.journey pos pawn
  unfold Low
  omega


/-- The tracked (Black) half. -/
def high : Finset Square := Finset.univ.filter (fun a : Square => 4 ≤ a.2.val)

private theorem outside_mem {a : Square} (h : Low a) : a ∈ highᶜ := by
  simpa [high,Low] using h

theorem outside_stock {r n k t d p} (h : Account r n k t d p) (x : Class) :
    within highᶜ x p.board + within high x p.board + d x ≤
      stock x initial.pos.board + (t.count x : ℤ) := by
  have split : within high x p.board + within highᶜ x p.board = stock x p.board :=
    Finset.sum_add_sum_compl high (fun a => point x a (p.board a))
  rw [add_comm (within highᶜ _ _),split]
  exact net_stock h x

theorem reserves_of_bounds {b : Board}
    (queens : within highᶜ (.queen,false) b ≤ 0)
    (lights : within highᶜ (.bishop,true) b ≤ 1) : Reserves b := by
  constructor
  · intro a lo q
    have le : point (.queen,false) a (b a) ≤ within highᶜ (.queen,false) b :=
      Finset.single_le_sum (f := fun s => point (.queen,false) s (b s))
        (fun s _ => point_nn _ s _) (outside_mem lo)
    simp [q,point,tag] at le
    omega
  · intro a c la lc fa fc ba bc
    by_contra ne
    have sub : ({a,c} : Finset Square) ⊆ highᶜ := by
      intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl|rfl
      · exact outside_mem la
      · exact outside_mem lc
    have bound := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun s => point (.bishop,true) s (b s)) sub (fun s _ _ => point_nn _ s _)
    rw [Finset.sum_insert (by simpa using ne : a ∉ ({c} : Finset Square)),
        Finset.sum_singleton] at bound
    unfold Light at fa fc
    rw [show point (.bishop,true) a (b a) = 1 by simp [ba,point,tag,fa],
        show point (.bishop,true) c (b c) = 1 by simp [bc,point,tag,fc]] at bound
    unfold within at lights
    omega

/-- A direct post-move certificate using only counts in the tracked half,
the promotion list and debits. It covers even two surviving queens if
both are inside, and a surviving extra light bishop if one is inside.
No landing bound or hypothesis about the location of a particular queen
is required. -/
theorem tracked_certificate {n k t losses p} {a : Square}
    (j : Account 1 n k t losses p)
    (turn : p.turn = .black) (src : p.board a = some ⟨.black,.king⟩)
    (d : Candidate p a 3) (f : Candidate p a 5)
    (queens : 1 + (t.count (.queen,false) : ℤ) ≤
      within high (.queen,false) p.board + losses (.queen,false))
    (lights : (t.count (.bishop,true) : ℤ) ≤
      within high (.bishop,true) p.board + losses (.bishop,true)) :
    ¬ Checkmate p := by
  have u := one_king (route j.journey (by decide))
  refine no_mate turn src (fun b h => u _ _ trivial trivial h src) ?_ d f
  apply reserves_of_bounds
  · have h := outside_stock j (.queen,false)
    rw [queen_initial] at h
    omega
  · have h := outside_stock j (.bishop,true)
    rw [light_initial] at h
    omega


private theorem doubled {n k t losses p} (j : Account 1 n k t losses p) (few : n ≤ 8)
    {x : Class} (base : stock x initial.pos.board = 1) (more : ¬ stock x p.board ≤ 1) :
    t = [x] ∧ losses x = 0 ∧ stock x p.board = 2 := by
  have b := net_stock j x
  rw [base] at b
  obtain ⟨single,zero⟩ := unspent (x := x) (first_nonpawn j.journey few) (debit_nn j x) (by omega)
  rw [single,zero] at b
  simp at b
  exact ⟨single,zero,by omega⟩

/-- In a potential mate, not only must the relevant class have doubled,
but the extra piece must be outside after the move. For a bishop promotion
both light-square bishops must be outside. -/
theorem mate_geometry {n k t losses p} {m : Move} {a : Square}
    (j : Account 1 n k t losses p) (few : n ≤ 8)
    (l : Legal p m) (ok : FirstOK n p m)
    (turn : p.turn = .white) (q : QueenAccounted p m)
    (src : (play p m).board a = some ⟨.black,.king⟩)
    (d : Candidate (play p m) a 3) (f : Candidate (play p m) a 5)
    (mate : Checkmate (play p m)) :
    (t = [(.queen,false)] ∧ losses (.queen,false) = 0 ∧ stock (.queen,false) p.board = 2 ∧
     ∃ s, Low s ∧ (play p m).board s = some ⟨.white,.queen⟩) ∨
    (t = [(.bishop,true)] ∧ losses (.bishop,true) = 0 ∧ stock (.bishop,true) p.board = 2 ∧
     ∃ s b, Low s ∧ Low b ∧ Light s ∧ Light b ∧
       (play p m).board s = some ⟨.white,.bishop⟩ ∧
       (play p m).board b = some ⟨.white,.bishop⟩ ∧ s ≠ b) := by
  have u := one_king (Route.next m (route j.journey (by decide)) l ok)
  have no : ¬ Reserves (play p m).board :=
    fun r => no_mate (congrArg Color.other turn) src (fun b h => u _ _ trivial trivial h src)
      r d f mate
  by_cases outside : ∃ s, Low s ∧ (play p m).board s = some ⟨.white,.queen⟩
  · obtain ⟨s,lo,hq⟩ := outside
    have big : ¬ stock (.queen,false) p.board ≤ 1 := fun bound => absent_exterior l bound q s lo hq
    obtain ⟨one,zero,two⟩ := doubled j few queen_initial big
    exact .inl ⟨one,zero,two,s,lo,hq⟩
  · have empty : ∀ s, Low s → (play p m).board s ≠ some ⟨.white,.queen⟩ :=
      fun s lo hq => outside ⟨s,lo,hq⟩
    have big : ¬ stock (.bishop,true) p.board ≤ 1 := fun bound =>
      no ⟨empty,single_exterior l bound⟩
    obtain ⟨one,zero,two⟩ := doubled j few light_initial big
    refine .inr ⟨one,zero,two,?_⟩
    by_contra absent
    refine no ⟨empty,?_⟩
    intro s b ls lb fs fb bs bb
    by_contra ne
    exact absent ⟨s,b,ls,lb,fs,fb,bs,bb,ne⟩

#print axioms mate_geometry
#print axioms tracked_certificate
#print axioms outside_stock
#print axioms budget
#print axioms net_stock

#print axioms promotion_cost
#print axioms one_credit_net
#print axioms other_pawns
#print axioms no_second
#print axioms of_route
#print axioms exterior_budget
#print axioms through_six
#print axioms paid_promotions
#print axioms mate_exception
end WhiteLedger

