import Bishop
import ChessBlockBudget

/-! Piece counts on legal histories with a non-pawn first landing. -/
namespace BlackBishop
open OMA.S_wp_first_move_advantage_in_chess
open BlockCount.ChessPawnHistory

def count (n : Nat) (p : Position) (m : Move) :=
  if p.turn = .white ∧ 4 ≤ m.dst.2.val then n+1 else n

def FirstOK (n : Nat) (p : Position) (m : Move) : Prop :=
  n = 0 → p.turn = .white → 4 ≤ m.dst.2.val →
    p.board m.src ≠ some ⟨.white,.pawn⟩

inductive Route : Nat → Position → Prop
  | start : Route 0 initial.pos
  | next {n p} (m : Move) : Route n p → Legal p m → FirstOK n p m →
      Route (count n p m) (play p m)

def Ceiling (n : Nat) (p : Position) : Prop :=
  ∀ a, p.board a = some ⟨.white,.pawn⟩ → a.2.val ≤ max 3 (n+2)

private theorem pawn_step {p : Position} {m : Move} (l : Legal p m)
    (pawn : p.board m.src = some ⟨.white,.pawn⟩) (hi : 4 ≤ m.dst.2.val) :
    p.turn = .white ∧ m.dst.2.val = m.src.2.val + 1 := by
  obtain ⟨pc,hs,t,_,how⟩ := l.1
  rw [pawn] at hs
  cases hs
  change Color.white = p.turn at t
  refine ⟨t.symm,?_⟩
  have pm : PawnMove p m := by simpa using how
  rcases pm.1 with h|h|h
  · have eq := h.2.1
    simp [rankOf,t.symm,forward] at eq
    omega
  · have eq := h.2.2.1
    have start := h.2.1
    simp [rankOf,t.symm,forward,pawnRank] at eq start
    omega
  · have eq := h.1.2
    simp [rankOf,t.symm,forward] at eq
    omega

private theorem inc (n : Nat) (p : Position) (m : Move) :
    n ≤ count n p m := by unfold count; split <;> omega

theorem ceiling {n : Nat} {p : Position} (r : Route n p) : Ceiling n p := by
  induction r with
  | start => unfold Ceiling; decide +kernel
  | @next n p m _ l ok ih =>
    intro a h
    rcases pawn_trace l h with ⟨_,old⟩|⟨rfl,pawn,_⟩
    · have := inc n p m
      have := ih a old
      omega
    by_cases hi : 4 ≤ m.dst.2.val
    · obtain ⟨turn,eq⟩ := pawn_step l pawn hi
      have pos : n ≠ 0 := fun e => ok e turn hi pawn
      have := ih _ pawn
      rw [count,if_pos ⟨turn,hi⟩]
      omega
    omega

/-- A White pawn reaching rank eight under these conditions uses at least
five landings including the non-pawn first landing. -/
theorem promotion_cost {n : Nat} {p : Position} {m : Move}
    (r : Route n p) (l : Legal p m) (ok : FirstOK n p m)
    (pawn : p.board m.src = some ⟨.white,.pawn⟩) (top : m.dst.2.val = 7) :
    5 ≤ count n p m := by
  have hi : 4 ≤ m.dst.2.val := by omega
  obtain ⟨turn,eq⟩ := pawn_step l pawn hi
  have pos : n ≠ 0 := fun e => ok e turn hi pawn
  have := ceiling r _ pawn
  rw [count,if_pos ⟨turn,hi⟩]
  omega

-- Generalization of the board update argument in ChessPawnHistory.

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

def Tracks (pc : Piece) (f : Square → Prop) : Prop :=
  ∀ (b : Board) s t, Reaches b pc s t ∨ pc.kind = .king → f t → f s

def Single (b : Board) (pc : Piece) (f : Square → Prop) : Prop :=
  ∀ a c, f a → f c → b a = some pc → b c = some pc → a = c

private theorem trace_piece {p : Position} {m : Move} {t : Square} {pc : Piece}
    {f : Square → Prop} (track : Tracks pc f) (nr : pc.kind ≠ .rook) (np : pc.kind ≠ .pawn)
    (l : Legal p m) (ft : f t) (h : (play p m).board t = some pc)
    (ban : pc.kind ≠ .king → p.board m.src = some ⟨pc.color,.pawn⟩ →
      t.2 = lastRank pc.color → t = m.dst → False) :
    (t ≠ m.src ∧ p.board t = some pc) ∨
    (t = m.dst ∧ p.board m.src = some pc ∧ f m.src) := by
  rcases play_piece_source nr h with old|⟨rfl,moved⟩
  · exact .inl old
  obtain ⟨piece,hs,turn,_,how⟩ := l.1
  cases pr : m.promotion with
  | none =>
    have eq : piece = pc := by simpa [hs,pr] using moved
    subst piece
    right
    refine ⟨rfl,hs,track p.board _ _ ?_ ft⟩
    split at how
    · rename_i pawn
      exact (np pawn).elim
    · exact how.2.imp_right And.left
  | some k =>
    have eq : (⟨piece.color,k⟩ : Piece) = pc := by cases pc; simpa [hs,pr] using moved
    subst pc
    split at how
    · rename_i pawn
      have promo := how.2
      split at promo
      · rename_i top
        apply False.elim
        refine ban ?_ ?_ ?_ rfl
        · change k ≠ .king
          rcases promo with h|h|h|h <;> simp [pr] at h <;> simp [h]
        · rw [hs]; cases piece; simp_all only
        · simpa [turn] using top
      · simp [pr] at promo
    · have := how.1; simp [pr] at this


private theorem single_step {p : Position} {m : Move} {pc : Piece}
    {f region : Square → Prop} (track : Tracks pc f) (nr : pc.kind ≠ .rook)
    (np : pc.kind ≠ .pawn) (l : Legal p m) (single : Single p.board pc f)
    (ban : ∀ t, region t → pc.kind ≠ .king → p.board m.src = some ⟨pc.color,.pawn⟩ →
      t.2 = lastRank pc.color → t = m.dst → False) :
    ∀ a c, region a → region c → f a → f c →
      (play p m).board a = some pc → (play p m).board c = some pc → a = c := by
  intro a c ra rc fa fc ba bc
  rcases trace_piece track nr np l fa ba (ban a ra) with ⟨na,oa⟩|⟨ma,sa,ha⟩ <;>
    rcases trace_piece track nr np l fc bc (ban c rc) with ⟨nc,oc⟩|⟨mc,sc,hc⟩
  · exact single a c fa fc oa oc
  · exact (na (single _ _ fa hc oa sc)).elim
  · exact (nc (single _ _ fc ha oc sa)).elim
  · exact ma.trans mc.symm

def AnySquare (_ : Square) : Prop := True

private theorem unrestricted (pc : Piece) : Tracks pc AnySquare :=
  fun _ _ _ _ _ => trivial

private theorem tracksLight : Tracks ⟨.white,.bishop⟩ Light := by
  intro b s t h ht
  rcases h with reach|king
  · have line : BishopLine s t := reach.1
    have eq := line.2
    simp [fileDist,fileOf,rankDist,rankOf] at eq
    unfold Light at ht ⊢
    omega
  · contradiction

private theorem initial_single (pc : Piece) (f : Square → Prop) (x : Square)
    (h : ∀ a, f a → initialBoard a = some pc → a = x) :
    Single initial.pos.board pc f :=
  fun a c fa fc ha hc => (h a fa ha).trans (h c fc hc).symm

theorem one_king {n : Nat} {p : Position} (r : Route n p) :
    Single p.board ⟨.black,.king⟩ AnySquare := by
  induction r with
  | start =>
    apply initial_single _ _ (4,7)
    unfold AnySquare
    decide +kernel
  | next m r l _ ih =>
    intro a c
    apply single_step (region := AnySquare) (unrestricted _) (by decide) (by decide)
      l ih _ a c trivial trivial
    intro _ _ bad
    exact (bad rfl).elim

private theorem one_before {pc : Piece} {f : Square → Prop} (w : pc.color = .white)
    (nr : pc.kind ≠ .rook) (np : pc.kind ≠ .pawn)
    (track : Tracks pc f) (init : Single initial.pos.board pc f)
    {n : Nat} {p : Position} (r : Route n p) (budget : n ≤ 4) :
    Single p.board pc f := by
  induction r with
  | start => exact init
  | @next n p m r l ok ih =>
    have prev := ih ((inc n p m).trans budget)
    intro a c
    apply single_step (region := AnySquare) track nr np l prev _ a c trivial trivial
    rintro _ _ _ pawn top rfl
    rw [w] at pawn top
    have := promotion_cost r l ok pawn (congrArg Fin.val top)
    omega

theorem one_light {n : Nat} {p : Position} (r : Route n p) (budget : n ≤ 4) :
    Single p.board ⟨.white,.bishop⟩ Light := by
  refine one_before rfl (by decide) (by decide) tracksLight ?_ r budget
  apply initial_single _ _ (5,0)
  unfold Light
  decide +kernel

theorem one_queen {n : Nat} {p : Position} (r : Route n p) (budget : n ≤ 4) :
    Single p.board ⟨.white,.queen⟩ AnySquare := by
  refine one_before rfl (by decide) (by decide) (unrestricted _) ?_ r budget
  apply initial_single _ _ (3,0)
  unfold AnySquare
  decide +kernel

theorem exterior_light {n : Nat} {p : Position} {m : Move}
    (r : Route n p) (budget : n ≤ 4) (l : Legal p m) :
    ∀ a c, Low a → Low c → Light a → Light c →
      (play p m).board a = some ⟨.white,.bishop⟩ →
      (play p m).board c = some ⟨.white,.bishop⟩ → a = c := by
  apply single_step tracksLight (by decide) (by decide) l (one_light r budget)
  intro t lo _ _ top
  change t.2 = 7 at top
  simp [Low,top] at lo


/-- The queen was already gone, remains inside, or has just moved inside.
An additional queen from a last-move promotion is also inside. -/
def QueenAccounted (p : Position) (m : Move) : Prop :=
  (∀ a, p.board a ≠ some ⟨.white,.queen⟩) ∨
    ∃ a, p.board a = some ⟨.white,.queen⟩ ∧
      ((a ≠ m.src ∧ ¬ Low a) ∨ (a = m.src ∧ ¬ Low m.dst))

theorem exterior_queen {n : Nat} {p : Position} {m : Move}
    (r : Route n p) (budget : n ≤ 4) (l : Legal p m) (q : QueenAccounted p m) :
    ∀ a, Low a → (play p m).board a ≠ some ⟨.white,.queen⟩ := by
  intro a lo h
  have ban : (⟨Color.white,Kind.queen⟩ : Piece).kind ≠ .king →
      p.board m.src = some ⟨.white,.pawn⟩ → a.2 = lastRank .white → a = m.dst → False := by
    intro _ _ top
    change a.2 = 7 at top
    simp [Low,top] at lo
  have only := one_queen r budget
  rcases trace_piece (unrestricted _) (by decide) (by decide) l trivial h ban with
    ⟨ne,old⟩|⟨dst,src,_⟩
  · rcases q with gone | ⟨x,hx,loc⟩
    · exact gone a old
    have e := only a x trivial trivial old hx
    subst x
    rcases loc with h|h
    · exact h.2 lo
    · exact ne h.1
  · rcases q with gone | ⟨x,hx,loc⟩
    · exact gone _ src
    have e := only m.src x trivial trivial src hx
    subst x
    rcases loc with h|h
    · exact h.1 rfl
    · exact h.2 (dst ▸ lo)

/-- The last move may itself be a promotion. No uniqueness or exterior
material hypotheses except the whereabouts of the original queen are needed. -/
theorem through_five {n : Nat} {p : Position} {m : Move} {k : Square}
    (r : Route n p) (budget : n ≤ 4) (l : Legal p m) (ok : FirstOK n p m)
    (turn : p.turn = .white) (q : QueenAccounted p m)
    (src : (play p m).board k = some ⟨.black,.king⟩)
    (d : Candidate (play p m) k 3) (f : Candidate (play p m) k 5) :
    ¬ Checkmate (play p m) := by
  have t : (play p m).turn = .black := congrArg Color.other turn
  have u := one_king (Route.next m r l ok)
  exact no_mate t src (fun a h => u _ _ trivial trivial h src)
    ⟨exterior_queen r budget l q,exterior_light r budget l⟩ d f

#print axioms promotion_cost
#print axioms one_king
#print axioms one_queen
#print axioms one_light
#print axioms exterior_light
#print axioms exterior_queen
#print axioms through_five
end BlackBishop
