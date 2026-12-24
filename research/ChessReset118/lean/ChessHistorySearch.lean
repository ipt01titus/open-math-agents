import OMAStatements.S_wp_first_move_advantage_in_chess
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.FinRange

/-!
# Perfect-play chess: exact finite search and opening transpositions

Research contribution for Left to Solve by @ipt01titus. Apache-2.0.

This file imports the merged chess rules and can be checked with Lean 4.33.1
against the project's pinned formal-conjectures checkout. The main entry points
are ChessFiniteHorizon.initial_bound, ChessOpeningTranspositions.collapse
and ChessEndgameSearch.exact_root. At a bare-king cutoff,
ChessBareKing.full_nonloss proves the unbounded guarantee.

For a shallow run, evaluate ChessPrunedSearch.solve with player, fuel and initial.
Fuel 7 inspects positions through six legal plies. ChessSearchControls contains
a forced mate which checks the negative as well as the positive answer.
The principal equivalence is a specification. The
full-depth value of its Boolean expression has not been computed here.
-/

/-! Computable decisions for the official move and mate predicates. -/
namespace ChessMoveDecisions
open OMA.S_wp_first_move_advantage_in_chess

private def strictly (x y z : ℤ) := (x < y ∧ y < z) ∨ (z < y ∧ y < x)

private def middle (a m c : Square) : Prop :=
  (fileOf a = fileOf c ∧ fileOf m = fileOf a ∧ strictly (rankOf a) (rankOf m) (rankOf c)) ∨
  (strictly (fileOf a) (fileOf m) (fileOf c) ∧
    ((rankOf m = rankOf a ∧ rankOf c = rankOf a) ∨
    (rankOf m - rankOf a = fileOf m - fileOf a ∧ rankOf c - rankOf a = fileOf c - fileOf a) ∨
    (rankOf m - rankOf a = fileOf a - fileOf m ∧ rankOf c - rankOf a = fileOf a - fileOf c))) ∨
  (fileOf a = fileOf c ∧ rankOf a = rankOf c ∧ fileOf m = fileOf a ∧ rankOf m = rankOf a)

private theorem middle_iff (a m c : Square) : middle a m c ↔ Between a m c := by
  constructor
  · intro h
    rcases h with ⟨_, _, hi | hi⟩ | ⟨lo | lo, flat | up | down⟩ | same
    · exact ⟨0, 1, rankOf m - rankOf a, rankOf c - rankOf a, by simp_all⟩
    · exact ⟨0, -1, rankOf a - rankOf m, rankOf a - rankOf c, by simp_all⟩
    · exact ⟨1, 0, fileOf m - fileOf a, fileOf c - fileOf a, by simp_all⟩
    · exact ⟨1, 1, fileOf m - fileOf a, fileOf c - fileOf a, by simp_all; omega⟩
    · exact ⟨1, -1, fileOf m - fileOf a, fileOf c - fileOf a, by simp_all; omega⟩
    · exact ⟨-1, 0, fileOf a - fileOf m, fileOf a - fileOf c, by simp_all⟩
    · exact ⟨-1, -1, fileOf a - fileOf m, fileOf a - fileOf c, by simp_all; omega⟩
    · exact ⟨-1, 1, fileOf a - fileOf m, fileOf a - fileOf c, by simp_all; omega⟩
    · exact ⟨0, 0, 1, 2, by simp_all⟩
  · rintro ⟨dx, dy, k, n, hx, hy, hk, hkn, hm, hr, hc, hcr⟩
    have X : dx = -1 ∨ dx = 0 ∨ dx = 1 := by omega
    have Y : dy = -1 ∨ dy = 0 ∨ dy = 1 := by omega
    rcases X with rfl | rfl | rfl <;> rcases Y with rfl | rfl | rfl <;>
      simp only [Int.mul_neg, mul_one, mul_zero, add_zero] at * <;>
      unfold middle strictly <;> omega

instance (a m c : Square) : Decidable (Between a m c) := by
  let : Decidable (middle a m c) := by unfold middle strictly; infer_instance
  exact decidable_of_iff _ (middle_iff a m c)
instance (b : Board) (a c : Square) : Decidable (Clear b a c) := by unfold Clear; infer_instance
instance (b : Board) (pc : Piece) (a c : Square) : Decidable (Reaches b pc a c) := by
  cases pc with
  | mk color kind =>
    cases kind <;> simp only [Reaches, KingStep, RookLine, BishopLine, KnightJump, PawnDiagonal] <;> infer_instance

private def existsPiece (s : Option Piece) (P : Piece → Prop) [DecidablePred P] :
    Decidable (∃ q, s = some q ∧ P q) := by
  cases s with
  | none => exact isFalse (by simp)
  | some q => exact decidable_of_iff (P q) (by simp)
private def allPiece (s : Option Piece) (P : Piece → Prop) [DecidablePred P] :
    Decidable (∀ q, s = some q → P q) := by
  cases s with
  | none => exact isTrue (by simp)
  | some q => exact decidable_of_iff (P q) (by simp)

instance (b : Board) (col : Color) (c : Square) : Decidable (Attacked b col c) := by
  unfold Attacked
  let : DecidablePred (fun a => ∃ pc, b a = some pc ∧ pc.color = col ∧ Reaches b pc a c) :=
    fun a => existsPiece (b a) _
  infer_instance
instance (b : Board) (col : Color) : Decidable (InCheck b col) := by unfold InCheck; infer_instance
instance (p : Position) (m : Move) : Decidable (PawnMove p m) := by
  let : Decidable (∃ q, p.board m.dst = some q ∧ q.color = p.turn.other) :=
    existsPiece (p.board m.dst) _
  unfold PawnMove PawnDiagonal
  infer_instance
instance (p : Position) (m : Move) : Decidable (CastleShort p m) := by unfold CastleShort; infer_instance
instance (p : Position) (m : Move) : Decidable (CastleLong p m) := by unfold CastleLong; infer_instance
instance (p : Position) (m : Move) : Decidable (PseudoLegal p m) := by
  let : Decidable (∀ q, p.board m.dst = some q → q.color ≠ p.turn) := allPiece (p.board m.dst) _
  unfold PseudoLegal
  exact existsPiece (p.board m.src) _
instance (p : Position) (m : Move) : Decidable (Legal p m) := by unfold Legal; infer_instance

end ChessMoveDecisions

/-! Exact transport of strategies between histories, counting only positions
which can still be reached by legal moves from the current position. -/
namespace ChessReachableHistory
open OMA.S_wp_first_move_advantage_in_chess
open scoped Classical
abbrev Reach := Relation.ReflTransGen Next

noncomputable def visits (p : Position) (l : List Position) : ℕ := by
  classical
  exact (l.filter (fun q => decide (Same p q))).length

theorem visits_cons (p q : Position) (l : List Position) :
    visits p (q :: l) = (if Same p q then 1 else 0) + visits p l := by
  classical
  by_cases h : Same p q <;> simp [visits, h, Nat.add_comm]

theorem repeated_count (g : Game) (n : ℕ) :
    Repeated n g ↔ n ≤ visits g.pos (g.pos :: g.earlier) := by
  classical
  let f := fun q => decide (Same g.pos q)
  change _ ↔ n ≤ ((g.pos :: g.earlier).filter f).length
  constructor
  · rintro ⟨l, hs, hl, hall⟩
    have hf : l.filter f = l := List.filter_eq_self.mpr (by simpa [f] using hall)
    have h := (hs.filter f).length_le
    rwa [hf, hl] at h
  · intro hn
    let l := (g.pos :: g.earlier).filter f
    refine ⟨l.take n, (List.take_sublist ..).trans List.filter_sublist, ?_, ?_⟩
    · exact List.length_take_of_le hn
    · intro q hq
      have hmem : q ∈ l := (List.take_sublist ..).subset hq
      exact of_decide_eq_true (List.mem_filter.mp hmem).2

structure Agrees (g h : Game) : Prop where
  pos : g.pos = h.pos
  clock : g.clock = h.clock
  seen : ∀ p, Reach g.pos p → visits p g.earlier = visits p h.earlier

theorem Agrees.symm {g h : Game} (a : Agrees g h) : Agrees h g :=
  ⟨a.pos.symm, a.clock.symm, fun p hp => (a.seen p (a.pos ▸ hp)).symm⟩

theorem Agrees.next {g h : Game} (a : Agrees g h) (m : Move) (hm : Legal g.pos m) :
    Agrees (g.next m) (h.next m) := by
  refine ⟨by simp [Game.next, a.pos], by simp [Game.next, a.pos, a.clock], ?_⟩
  intro p hp
  have hh : Reach g.pos p := hp.head ⟨m, hm, rfl⟩
  simp only [Game.next, visits_cons, a.seen p hh, a.pos]

theorem Agrees.repeated {g h : Game} (a : Agrees g h) (n : ℕ) :
    Repeated n g ↔ Repeated n h := by
  have he := a.seen g.pos .refl
  simp only [repeated_count, visits_cons, ← a.pos, he]

theorem Agrees.ended {g h : Game} (a : Agrees g h) (o : Outcome) :
    Ended g o ↔ Ended h o := by
  simp only [Ended, a.pos, a.clock, a.repeated]

theorem Agrees.claimForward {g h : Game} (a : Agrees g h) :
    CanClaimDraw g → CanClaimDraw h := by
  rintro (hr | hc | ⟨m, hm, hv⟩)
  · exact Or.inl ((a.repeated 3).mp hr)
  · exact Or.inr (Or.inl (a.clock ▸ hc))
  · have b := a.next m hm
    exact Or.inr (Or.inr ⟨m, a.pos ▸ hm, hv.imp (b.repeated 3).mp (fun hc => b.clock ▸ hc)⟩)

theorem transport {c : Color} {P : Outcome → Prop} {g : Game} (hg : Guarantees c P g) :
    ∀ {h}, Agrees g h → Guarantees c P h := by
  induction hg with
  | ended he ho => exact fun a => .ended ((a.ended _).mp he) ho
  | claim live turn claim goal =>
    intro h a
    exact .claim (fun o ho => live o ((a.ended o).mpr ho)) (a.pos ▸ turn) (a.claimForward claim) goal
  | move m live turn legal _ ih =>
    intro h a
    exact .move m (fun o ho => live o ((a.ended o).mpr ho)) (a.pos ▸ turn)
      (a.pos ▸ legal) (ih (a.next m legal))
  | reply live turn draw _ ih =>
    intro h a
    apply Guarantees.reply (fun o ho => live o ((a.ended o).mpr ho)) (a.pos ▸ turn)
      (fun hc => draw (a.symm.claimForward hc))
    intro m hm
    have hl := a.pos.symm ▸ hm
    exact ih m hl (a.next m hl)

theorem Agrees.guarantees {g h : Game} (a : Agrees g h) (c : Color) (P : Outcome → Prop) :
    Guarantees c P g ↔ Guarantees c P h :=
  ⟨fun hg => transport hg a, fun hh => transport hh a.symm⟩

theorem erase_history (g : Game)
    (never : ∀ p, Reach g.pos p → ∀ q ∈ g.earlier, ¬ Same p q) :
    Agrees g {g with earlier := []} := by
  classical
  refine ⟨rfl, rfl, ?_⟩
  intro p hp
  simpa [visits, List.filter_eq_nil_iff] using never p hp

#print axioms Agrees.guarantees
#print axioms erase_history
end ChessReachableHistory

namespace ChessPawnHistory
open OMA.S_wp_first_move_advantage_in_chess ChessReachableHistory

def advance (c : Color) (s : Square) : ℤ :=
  match c with
  | .white => rankOf s
  | .black => 7 - rankOf s

private theorem update_pawn {b : Board} {c : Color} {t s : Square} {v : Option Piece}
    (hv : v ≠ some ⟨c,.pawn⟩)
    (h : Function.update b s v t = some ⟨c,.pawn⟩) : b t = some ⟨c,.pawn⟩ := by
  by_cases e : t = s <;> simp_all

private theorem play_pawn_source {p : Position} {m : Move} {c : Color} {t : Square}
    (h : (play p m).board t = some ⟨c,.pawn⟩) :
    (t ≠ m.src ∧ p.board t = some ⟨c,.pawn⟩) ∨
    (t = m.dst ∧ (p.board m.src).map (fun pc => match m.promotion with
      | some k => (⟨pc.color,k⟩ : Piece) | none => pc) = some ⟨c,.pawn⟩) := by
  let moved := (p.board m.src).map (fun pc => match m.promotion with
    | some k => (⟨pc.color,k⟩ : Piece) | none => pc)
  let b₁ : Board := Function.update (Function.update p.board m.src none) m.dst moved
  let b₂ : Board := if p.board m.src = some ⟨p.turn,.pawn⟩ ∧ m.src.1 ≠ m.dst.1 ∧ p.board m.dst = none then
      Function.update b₁ (m.dst.1,m.src.2) none else b₁
  have hb : b₂ t = some ⟨c,.pawn⟩ := by
    change (ite _ (Function.update (Function.update b₂ _ none) _ _) (ite _ (Function.update (Function.update b₂ _ none) _ _) b₂)) t = _ at h
    split at h
    · exact update_pawn (by simp) (update_pawn (by simp) h)
    · split at h
      · exact update_pawn (by simp) (update_pawn (by simp) h)
      · exact h
  have hb₁ : b₁ t = some ⟨c,.pawn⟩ := by
    dsimp only [b₂] at hb
    split at hb
    · exact update_pawn (by simp) hb
    · exact hb
  by_cases ed : t = m.dst
  · exact Or.inr ⟨ed, by change moved = _; simpa only [b₁, ed, Function.update_self] using hb₁⟩
  · have hh : Function.update p.board m.src none t = some ⟨c,.pawn⟩ := by
      simpa only [b₁, Function.update_of_ne ed] using hb₁
    by_cases es : t = m.src
    · simp [es] at hh
    · exact Or.inl ⟨es, by simpa only [Function.update_of_ne es] using hh⟩

private theorem pawn_advanced {p : Position} {m : Move} (hm : PawnMove p m) :
    advance p.turn m.src < advance p.turn m.dst := by
  rcases hm.1 with a|a|a
  · have h := a.2.1
    cases t : p.turn <;> simp [advance, t, forward] at * <;> omega
  · have h := a.2.2.1
    cases t : p.turn <;> simp [advance, t, forward] at * <;> omega
  · have h := a.1.2
    cases t : p.turn <;> simp [advance, t, forward] at * <;> omega

private theorem no_pawn_promotion {p : Position} {m : Move} (hm : PseudoLegal p m) :
    m.promotion ≠ some .pawn := by
  obtain ⟨pc, _, _, _, how⟩ := hm
  split at how
  · have h := how.2
    split at h <;> simp_all
    rcases h with h | h | h | h <;> simp_all
  · simp [how.1]

/-- Every surviving pawn either already stood here or arrived from a strictly
earlier rank in its own direction. This covers promotion, en passant and castling. -/
theorem pawn_trace {p : Position} {m : Move} {c : Color} {t : Square}
    (hl : Legal p m) (h : (play p m).board t = some ⟨c,.pawn⟩) :
    (t ≠ m.src ∧ p.board t = some ⟨c,.pawn⟩) ∨
      (t = m.dst ∧ p.board m.src = some ⟨c,.pawn⟩ ∧ advance c m.src < advance c t) := by
  rcases play_pawn_source h with ho | ⟨rfl, moved⟩
  · exact Or.inl ho
  have no := no_pawn_promotion hl.1
  obtain ⟨pc, hs, turn, _, how⟩ := hl.1
  cases pr : m.promotion with
  | some k =>
    simp [hs, pr] at moved
    obtain ⟨_, rfl⟩ := moved
    exact (no pr).elim
  | none =>
    have eq : pc = ⟨c,.pawn⟩ := by simpa [hs, pr] using moved
    subst pc
    have mp : PawnMove p m := by simpa using how
    change c = p.turn at turn
    exact Or.inr ⟨rfl, hs, turn.symm ▸ pawn_advanced mp⟩

theorem pawn_origin {p : Position} {m : Move} {c : Color} {t : Square}
    (hl : Legal p m) (h : (play p m).board t = some ⟨c,.pawn⟩) :
    p.board t = some ⟨c,.pawn⟩ ∨
      ∃ s, p.board s = some ⟨c,.pawn⟩ ∧ advance c s < advance c t := by
  rcases pawn_trace hl h with ⟨_, old⟩ | ⟨_, src, adv⟩
  · exact Or.inl old
  · exact Or.inr ⟨_,src,adv⟩

def BackClear (c : Color) (p : Position) : Prop :=
  ∀ s, advance c s = 0 → p.board s ≠ some ⟨c,.pawn⟩

theorem advance_nonnegative (c : Color) (s : Square) : 0 ≤ advance c s := by
  have := s.2.isLt
  cases c <;> dsimp [advance, rankOf] <;> omega

theorem back_preserved {p q : Position} {c : Color} (step : Next p q) (hb : BackClear c p) :
    BackClear c q := by
  obtain ⟨m, hm, rfl⟩ := step
  intro t ht hout
  rcases pawn_origin hm hout with old | ⟨s, _, hlt⟩
  · exact hb _ ht old
  · have := advance_nonnegative c s
    omega

/-- After a pawn has left its starting square, a pawn of that colour can
never occupy that square again in any continuation with no pawns on its back rank. -/
theorem vacancy_persists {p q : Position} {c : Color} {t : Square}
    (start : advance c t = 1) (valid : BackClear c p)
    (empty : p.board t ≠ some ⟨c,.pawn⟩) (path : Reach p q) :
    BackClear c q ∧ q.board t ≠ some ⟨c,.pawn⟩ := by
  induction path with
  | refl => exact ⟨valid, empty⟩
  | tail _ step ih =>
    refine ⟨back_preserved step ih.1, ?_⟩
    obtain ⟨m, hm, rfl⟩ := step
    intro h
    rcases pawn_origin hm h with old | ⟨s,hs,hlt⟩
    · exact ih.2 old
    · have := advance_nonnegative c s
      exact ih.1 s (by omega) hs

#print axioms pawn_origin
#print axioms vacancy_persists
end ChessPawnHistory

namespace ChessIrreversible
open OMA.S_wp_first_move_advantage_in_chess ChessReachableHistory ChessPawnHistory
open Finset

/-- A pawn contributes eight on its back rank, one on the promotion rank, and
zero once captured or promoted. All square weights are positive. -/
def squareWeight (c : Color) (p : Position) (s : Square) : ℤ :=
  if p.board s = some ⟨c,.pawn⟩ then 8 - advance c s else 0
def pawnWeight (c : Color) (p : Position) : ℤ := ∑ s, squareWeight c p s

private theorem positiveWeight (c : Color) (s : Square) : 0 < 8 - advance c s := by
  have := s.2.isLt
  cases c <;> dsimp [advance, rankOf] <;> omega
private theorem nonnegative (c : Color) (p : Position) (s : Square) : 0 ≤ squareWeight c p s := by
  unfold squareWeight
  split <;> first | exact (positiveWeight _ _).le | rfl

private theorem separate {p : Position} {m : Move} (hm : Legal p m) : m.src ≠ m.dst := by
  obtain ⟨pc, hs, turn, dst, _⟩ := hm.1
  intro eq
  exact dst pc (eq ▸ hs) turn

private theorem pairSum (f : Square → ℤ) {s d : Square} (hd : s ≠ d) :
    (∑ x, f x) = (∑ x ∈ (univ.erase s).erase d, f x) + f d + f s := by
  rw [((univ.erase s).sum_erase_add f (mem_erase.mpr ⟨hd.symm, mem_univ _⟩)),
      univ.sum_erase_add f (mem_univ _)]

private theorem outside {p : Position} {m : Move} {c : Color} (hm : Legal p m)
    (s : Square) (sd : s ≠ m.dst) : squareWeight c (play p m) s ≤ squareWeight c p s := by
  by_cases hp : (play p m).board s = some ⟨c,.pawn⟩
  · rcases pawn_trace hm hp with ⟨_, old⟩ | ⟨eq, _⟩
    · simp [squareWeight, hp, old]
    · exact (sd eq).elim
  · simpa [squareWeight, hp] using nonnegative c p s

theorem pawn_weight_strict {p : Position} {m : Move} {c : Color}
    (hm : Legal p m) (src : p.board m.src = some ⟨c,.pawn⟩) :
    pawnWeight c (play p m) < pawnWeight c p := by
  have sep := separate hm
  have srcgone : (play p m).board m.src ≠ some ⟨c,.pawn⟩ := by
    intro hp
    rcases pawn_trace hm hp with ⟨bad,_⟩ | ⟨bad,_⟩
    · exact bad rfl
    · exact sep bad
  have pair : squareWeight c (play p m) m.dst + squareWeight c (play p m) m.src <
      squareWeight c p m.dst + squareWeight c p m.src := by
    have d := nonnegative c p m.dst
    by_cases h : (play p m).board m.dst = some ⟨c,.pawn⟩
    · obtain ⟨pc, hpc, turn, dst, _⟩ := hm.1
      rw [src] at hpc
      cases hpc
      have impossible : p.board m.dst ≠ some ⟨c,.pawn⟩ := fun old => dst _ old turn
      rcases pawn_trace hm h with ⟨_,old⟩ | ⟨_,_,lt⟩
      · exact (impossible old).elim
      · simp only [squareWeight, h, srcgone, impossible, src, if_false, if_true] at *
        omega
    · have hpos := positiveWeight c m.src
      simp only [squareWeight, h, srcgone, src, if_false, if_true] at *
      omega
  have rest : (∑ s ∈ (univ.erase m.src).erase m.dst, squareWeight c (play p m) s) ≤
      ∑ s ∈ (univ.erase m.src).erase m.dst, squareWeight c p s :=
    sum_le_sum (fun s hs => outside hm s (mem_erase.mp hs).1)
  unfold pawnWeight
  rw [pairSum _ sep, pairSum (squareWeight c p) sep]
  omega

theorem pawn_weight_le {p : Position} {m : Move} (hm : Legal p m) (c : Color) :
    pawnWeight c (play p m) ≤ pawnWeight c p := by
  by_cases src : p.board m.src = some ⟨c,.pawn⟩
  · exact (pawn_weight_strict hm src).le
  apply sum_le_sum
  intro s _
  by_cases h : (play p m).board s = some ⟨c,.pawn⟩
  · rcases pawn_trace hm h with ⟨_,old⟩ | ⟨_,bad,_⟩
    · simp [squareWeight, h, old]
    · exact (src bad).elim
  · simpa [squareWeight, h] using nonnegative c p s

theorem along_path {p q : Position} (path : Reach p q) (c : Color) :
    pawnWeight c q ≤ pawnWeight c p := by
  induction path with
  | refl => rfl
  | tail _ step ih =>
    obtain ⟨m, hm, rfl⟩ := step
    exact (pawn_weight_le hm c).trans ih

def Past (g : Game) : Prop := ∀ p ∈ g.earlier, Reach p g.pos
theorem initial_past : Past initial := by simp [Past, initial]
theorem past_next {g : Game} (past : Past g) {m : Move} (hm : Legal g.pos m) : Past (g.next m) := by
  intro p hp
  have step : Next g.pos (g.next m).pos := ⟨_,hm,rfl⟩
  rcases List.mem_cons.mp hp with rfl | old
  · exact .single step
  · exact (past _ old).tail step

/-- After any legal pawn move in a game with genuine history, the complete
earlier history can be discarded for every future strategy question. -/
theorem forget_pawn_move {g : Game} (past : Past g) {m : Move} {c : Color}
    (hm : Legal g.pos m) (src : g.pos.board m.src = some ⟨c,.pawn⟩) :
    Agrees (g.next m) {(g.next m) with earlier := []} := by
  apply erase_history
  intro p path q mem same
  have future := along_path path c
  have strict := pawn_weight_strict hm src
  have old : pawnWeight c g.pos ≤ pawnWeight c q := by
    rcases List.mem_cons.mp mem with rfl | before
    · rfl
    · exact along_path (past _ before) c
  have eq : pawnWeight c p = pawnWeight c q := by
    simp only [pawnWeight, squareWeight, same.1]
  change pawnWeight c p ≤ pawnWeight c (play g.pos m) at future
  omega

#print axioms pawn_weight_strict
#print axioms forget_pawn_move
end ChessIrreversible

namespace ChessCaptureHistory
open OMA.S_wp_first_move_advantage_in_chess ChessReachableHistory ChessIrreversible
open Finset

def occupied : Option Piece → ℤ
  | none => 0
  | some _ => 1
def material (b : Board) : ℤ := ∑ s, occupied (b s)

theorem occ_nonnegative (v : Option Piece) : 0 ≤ occupied v := by cases v <;> simp [occupied]
theorem occ_pos {v : Option Piece} (h : v ≠ none) : occupied v = 1 := by cases v <;> simp_all [occupied]
theorem material_update (b : Board) (s : Square) (v : Option Piece) :
    material (Function.update b s v) = material b + occupied v - occupied (b s) := by
  let f := fun t => occupied (Function.update b s v t)
  let k := fun t => occupied (b t)
  have he : (∑ t ∈ univ.erase s, f t) = ∑ t ∈ univ.erase s, k t := by
    apply sum_congr rfl
    intro t ht
    simp [f,k,Function.update_of_ne (mem_erase.mp ht).1]
  have h₁ := univ.sum_erase_add f (mem_univ s)
  have h₂ := univ.sum_erase_add k (mem_univ s)
  change (∑ t, f t) = (∑ t, k t) + _ - _
  have hf : f s = occupied v := by simp [f]
  have hk : k s = occupied (b s) := rfl
  omega

private theorem rook_shift (b : Board) (a t : Square) (c : Color)
    (h : b a = some ⟨c,.rook⟩) :
    material (Function.update (Function.update b a none) t (some ⟨c,.rook⟩)) ≤ material b := by
  rw [material_update, material_update, h]
  have := occ_nonnegative (Function.update b a none t)
  simp only [occupied] at *
  omega

theorem short_rook {p : Position} {m : Move} (hm : Legal p m)
    (k : p.board m.src = some ⟨p.turn,.king⟩)
    (s : m.src = (4, homeRank p.turn)) (t : m.dst = (6, homeRank p.turn)) :
    p.board (7,homeRank p.turn) = some ⟨p.turn,.rook⟩ := by
  obtain ⟨pc, hs, _, _, how⟩ := hm.1
  rw [k] at hs
  cases hs
  simp only [reduceCtorEq, if_false, Reaches, true_and] at how
  rcases how.2 with step | (castle | castle)
  · have := step.2.1
    norm_num [s,t,fileDist,fileOf] at this
  · exact castle.2.2.2.2.1
  · have := castle.2.1
    simp [t] at this

theorem long_rook {p : Position} {m : Move} (hm : Legal p m)
    (k : p.board m.src = some ⟨p.turn,.king⟩)
    (s : m.src = (4, homeRank p.turn)) (t : m.dst = (2, homeRank p.turn)) :
    p.board (0,homeRank p.turn) = some ⟨p.turn,.rook⟩ := by
  obtain ⟨pc, hs, _, _, how⟩ := hm.1
  rw [k] at hs
  cases hs
  simp only [reduceCtorEq, if_false, Reaches, true_and] at how
  rcases how.2 with step | (castle | castle)
  · have := step.2.1
    norm_num [s,t,fileDist,fileOf] at this
  · have := castle.2.1
    simp [t] at this
  · exact castle.2.2.2.2.1

theorem material_move {p : Position} {m : Move} (hm : Legal p m) :
    material (play p m).board ≤ material p.board - occupied (p.board m.dst) := by
  let moved := (p.board m.src).map (fun pc => match m.promotion with
    | some k => (⟨pc.color,k⟩ : Piece) | none => pc)
  let b₁ : Board := Function.update (Function.update p.board m.src none) m.dst moved
  let b₂ : Board := if p.board m.src = some ⟨p.turn,.pawn⟩ ∧ m.src.1 ≠ m.dst.1 ∧ p.board m.dst = none then
      Function.update b₁ (m.dst.1,m.src.2) none else b₁
  obtain ⟨pc, hs, turn, dst, _⟩ := hm.1
  have sep : m.dst ≠ m.src := fun eq => dst pc (eq.symm ▸ hs) turn
  have base : material b₁ = material p.board - occupied (p.board m.dst) := by
    dsimp only [b₁]
    rw [material_update, material_update, Function.update_of_ne sep, hs]
    simp [moved, hs, occupied]
  have ep : material b₂ ≤ material b₁ := by
    dsimp only [b₂]
    split
    · rw [material_update]
      have := occ_nonnegative (b₁ (m.dst.1,m.src.2))
      simp only [occupied] at *
      omega
    · rfl
  rw [← base]
  apply le_trans _ ep
  change material (ite _ (Function.update (Function.update b₂ _ none) _ _) (ite _ (Function.update (Function.update b₂ _ none) _ _) b₂)) ≤ _
  split
  · rename_i h
    obtain ⟨hk, hsrc, hdst⟩ := h
    apply rook_shift
    have old := short_rook hm hk hsrc hdst
    have epOff : b₂ = b₁ := by simp [b₂, hk]
    simpa [epOff, b₁, hsrc, hdst, Function.update_apply] using old
  · split
    · rename_i h
      obtain ⟨hk,hsrc,hdst⟩ := h
      apply rook_shift
      have old := long_rook hm hk hsrc hdst
      have epOff : b₂ = b₁ := by simp [b₂, hk]
      simpa [epOff, b₁, hsrc, hdst, Function.update_apply] using old
    · rfl

theorem material_path {p q : Position} (path : Reach p q) : material q.board ≤ material p.board := by
  induction path with
  | refl => rfl
  | tail _ step ih =>
    obtain ⟨m, hm, rfl⟩ := step
    have a := material_move hm
    exact (le_trans a (sub_le_self _ (occ_nonnegative _))).trans ih

theorem forget_capture {g : Game} (past : Past g) {m : Move}
    (hm : Legal g.pos m) (capt : g.pos.board m.dst ≠ none) :
    Agrees (g.next m) {(g.next m) with earlier := []} := by
  apply erase_history
  intro p path q mem same
  have future := material_path path
  have drop := material_move hm
  rw [occ_pos capt] at drop
  have old : material g.pos.board ≤ material q.board := by
    rcases List.mem_cons.mp mem with rfl | before
    · rfl
    · exact material_path (past _ before)
  change material p.board ≤ material (play g.pos m).board at future
  rw [same.1] at future
  omega

#print axioms material_move
#print axioms forget_capture
end ChessCaptureHistory

namespace ChessFiniteHorizon
open OMA.S_wp_first_move_advantage_in_chess ChessIrreversible ChessPawnHistory ChessCaptureHistory

/-- Each unit upper-bounds one future pawn move or capture. -/
def budget (p : Position) : ℤ := pawnWeight .white p + pawnWeight .black p + material p.board
def horizon (g : Game) : ℕ := 150 * (budget g.pos).toNat + (150 - g.clock)

private theorem pawn_nonnegative (c : Color) (p : Position) : 0 ≤ pawnWeight c p := by
  apply Finset.sum_nonneg
  intro s _
  have := s.2.isLt
  unfold squareWeight
  split
  · cases c <;> dsimp [advance, rankOf] <;> omega
  · rfl

theorem budget_nonnegative (p : Position) : 0 ≤ budget p := by
  have a := pawn_nonnegative .white p
  have b := pawn_nonnegative .black p
  have d : 0 ≤ material p.board := Finset.sum_nonneg (fun _ _ => occ_nonnegative _)
  unfold budget
  omega

theorem budget_le {p : Position} {m : Move} (hm : Legal p m) : budget (play p m) ≤ budget p := by
  have w := pawn_weight_le hm .white
  have b := pawn_weight_le hm .black
  have d := material_move hm
  have e := occ_nonnegative (p.board m.dst)
  unfold budget
  omega

theorem reset_strict {p : Position} {m : Move} (hm : Legal p m)
    (reset : p.board m.src = some ⟨p.turn,.pawn⟩ ∨ p.board m.dst ≠ none) :
    budget (play p m) < budget p := by
  have w := pawn_weight_le hm .white
  have b := pawn_weight_le hm .black
  have d := material_move hm
  have e := occ_nonnegative (p.board m.dst)
  unfold budget
  rcases reset with pawn | capt
  · have s := pawn_weight_strict hm pawn
    cases t : p.turn <;> rw [t] at s <;> omega
  · rw [occ_pos capt] at d
    omega

theorem budget_initial : budget initial.pos = 144 := by decide
theorem horizon_initial : horizon initial = 21750 := by rw [horizon, budget_initial]; decide

theorem horizon_decreases {g : Game} (live : ∀ o, ¬ Ended g o) {m : Move} (hm : Legal g.pos m) :
    horizon (g.next m) < horizon g := by
  have nmate : ¬ Checkmate g.pos := fun h => live _ (Or.inl ⟨h,rfl⟩)
  have hc : g.clock < 150 := by
    by_contra! h
    exact live .draw (Or.inr ⟨nmate,rfl,Or.inr (Or.inr (Or.inr h))⟩)
  have w := budget_le hm
  have low := budget_nonnegative (play g.pos m)
  simp only [horizon, Game.next]
  split
  · rename_i reset
    have := reset_strict hm reset
    omega
  · omega

/-- A legal history reaches a forced ending in at most this many plies,
even if nobody uses optional draw claims. -/
inductive Prefix : Game → ℕ → Prop where
  | stop (g) : Prefix g 0
  | step {g n} (m : Move) : (∀ o, ¬ Ended g o) → Legal g.pos m → Prefix (g.next m) n → Prefix g (n+1)

theorem bound {g : Game} {n : ℕ} (p : Prefix g n) : n ≤ horizon g := by
  induction p with
  | stop => exact Nat.zero_le _
  | step _ live hm _ ih =>
    have := horizon_decreases live hm
    omega

theorem initial_bound {n : ℕ} (p : Prefix initial n) : n ≤ 21750 := horizon_initial ▸ bound p

#print axioms horizon_decreases
#print axioms initial_bound
end ChessFiniteHorizon

namespace ChessBoundedSearch
open OMA.S_wp_first_move_advantage_in_chess ChessFiniteHorizon

def Active (g : Game) : Prop :=
  ¬ Checkmate g.pos ∧ ¬ Stalemate g.pos ∧ ¬ Repeated 5 g ∧ g.clock < 150

/-- A bounded non-loss test. Horizon zero leaves all outcomes open.
Dead positions need no reachability oracle inside the search. -/
def Held (c : Color) : ℕ → Game → Prop
  | 0, _ => True
  | n+1, g => (Checkmate g.pos → g.pos.turn ≠ c) ∧ (Active g →
      if g.pos.turn = c then CanClaimDraw g ∨ ∃ m, Legal g.pos m ∧ Held c n (g.next m)
      else ∀ m, Legal g.pos m → Held c n (g.next m))

def nonloss (c : Color) (o : Outcome) : Prop := o ≠ winOf c.other

private theorem draw_ok (c : Color) : nonloss c .draw := by cases c <;> simp [nonloss, winOf, Color.other]
private theorem mate_ok {c t : Color} : nonloss c (winOf t.other) ↔ t ≠ c := by
  cases t <;> cases c <;> simp [nonloss, winOf, Color.other]

private theorem dead_no_mate {p : Position} (h : Dead p) : ¬ Checkmate p :=
  fun mate => h ⟨p,.refl,mate⟩
private theorem dead_after {p : Position} {m : Move} (h : Dead p) (hm : Legal p m) :
    Dead (play p m) := by
  rintro ⟨q, path, mate⟩
  exact h ⟨q,path.head ⟨m,hm,rfl⟩,mate⟩

private theorem active_move {g : Game} (ha : Active g) : ∃ m, Legal g.pos m := by
  by_contra absent
  by_cases check : InCheck g.pos.board g.pos.turn
  · exact ha.1 ⟨check,absent⟩
  · exact ha.2.1 ⟨check,absent⟩

theorem dead_held (c : Color) (n : ℕ) {g : Game} (hd : Dead g.pos) : Held c n g := by
  induction n generalizing g with
  | zero => trivial
  | succ n ih =>
    refine ⟨fun hm => (dead_no_mate hd hm).elim, ?_⟩
    intro active
    split
    · obtain ⟨m,hm⟩ := active_move active
      exact Or.inr ⟨m,hm,ih (dead_after hd hm)⟩
    · exact fun _ hm => ih (dead_after hd hm)

theorem ended_held (c : Color) (n : ℕ) {g : Game} {o : Outcome} (he : Ended g o)
    (ok : nonloss c o) : Held c n g := by
  cases n with
  | zero => trivial
  | succ n =>
    rcases he with ⟨hm,rfl⟩ | ⟨nm,rfl,draw⟩
    · exact ⟨fun _ => mate_ok.mp ok, fun a => (a.1 hm).elim⟩
    · rcases draw with st | dead | rep | clock
      · exact ⟨fun h => (nm h).elim, fun a => (a.2.1 st).elim⟩
      · exact dead_held c _ dead
      · exact ⟨fun h => (nm h).elim, fun a => (a.2.2.1 rep).elim⟩
      · exact ⟨fun h => (nm h).elim, fun a => (Nat.not_lt_of_ge clock a.2.2.2).elim⟩

private theorem active_of_live {g : Game} (live : ∀ o, ¬ Ended g o) : Active g := by
  have nm : ¬ Checkmate g.pos := fun h => live _ (Or.inl ⟨h,rfl⟩)
  have noDraw : ¬(Stalemate g.pos ∨ Dead g.pos ∨ Repeated 5 g ∨ 150 ≤ g.clock) :=
    fun h => live .draw (Or.inr ⟨nm,rfl,h⟩)
  exact ⟨nm,fun h => noDraw (.inl h),fun h => noDraw (.inr (.inr (.inl h))),
    Nat.lt_of_not_ge (fun h => noDraw (.inr (.inr (.inr h))))⟩

theorem necessary (c : Color) (n : ℕ) {g : Game} (hg : Guarantees c (nonloss c) g) : Held c n g := by
  induction n generalizing g with
  | zero => trivial
  | succ n ih =>
    cases hg with
    | ended he ok => exact ended_held c _ he ok
    | claim live turn claim _ =>
      exact ⟨fun hm => ((active_of_live live).1 hm).elim, fun _ => if_pos turn ▸ Or.inl claim⟩
    | move m live turn hm child =>
      refine ⟨fun h => ((active_of_live live).1 h).elim, fun _ => ?_⟩
      rw [if_pos turn]
      exact Or.inr ⟨m,hm,ih child⟩
    | reply live turn _ all =>
      refine ⟨fun h => ((active_of_live live).1 h).elim, fun _ => ?_⟩
      rw [if_neg turn]
      exact fun m hm => ih (all m hm)

theorem sufficient (c : Color) (n : ℕ) {g : Game} (enough : horizon g < n) (hold : Held c n g) :
    Guarantees c (nonloss c) g := by
  induction n generalizing g with
  | zero => omega
  | succ n ih =>
    obtain ⟨safe,step⟩ := hold
    by_cases done : ∃ o, Ended g o
    · obtain ⟨o,he⟩ := done
      apply Guarantees.ended he
      rcases he with ⟨hm,rfl⟩ | ⟨_,rfl,_⟩
      · exact mate_ok.mpr (safe hm)
      · exact draw_ok c
    · have live : ∀ o, ¬ Ended g o := fun o ho => done ⟨o,ho⟩
      have act := step (active_of_live live)
      split at act
      · rename_i turn
        rcases act with claim | ⟨m,hm,child⟩
        · exact .claim live turn claim (draw_ok c)
        · exact .move m live turn hm (ih (by have := horizon_decreases live hm; omega) child)
      · rename_i turn
        exact .reply live turn (fun _ => draw_ok c)
          (fun m hm => ih (by have := horizon_decreases live hm; omega) (act m hm))

theorem exact_at (c : Color) (g : Game) :
    Guarantees c (nonloss c) g ↔ Held c (horizon g + 1) g :=
  ⟨necessary c _,sufficient c _ (by omega)⟩

theorem root_iff : (type_of% @OMA.S_wp_first_move_advantage_in_chess.main) ↔
    Held .white 21751 initial ∧ Held .black 21751 initial := by
  change (Guarantees .white (nonloss .white) initial ∧ Guarantees .black (nonloss .black) initial) ↔ _
  rw [exact_at, exact_at, horizon_initial]

#print axioms dead_held
#print axioms root_iff
end ChessBoundedSearch

namespace ChessExecutable
open OMA.S_wp_first_move_advantage_in_chess ChessBoundedSearch ChessReachableHistory ChessMoveDecisions

def squares : List Square := (List.finRange 8).flatMap (fun i => (List.finRange 8).map (fun j => (i,j)))
private theorem sq_mem : ∀ s : Square, s ∈ squares := by decide

private def choices (p : Position) (s t : Square) : List (Option Kind) :=
  if p.board s = some ⟨p.turn,.pawn⟩ ∧ t.2 = lastRank p.turn then
    [some .queen, some .rook, some .bishop, some .knight]
  else [none]

def candidates (p : Position) : List Move := squares.flatMap fun s =>
  if (p.board s).map Piece.color = some p.turn then squares.flatMap fun t =>
    (choices p s t).map fun pr => ⟨s,t,pr⟩
  else []

private theorem choices_complete {p : Position} {m : Move} (hm : Legal p m) :
    m.promotion ∈ choices p m.src m.dst := by
  obtain ⟨pc, hs, turn, _, how⟩ := hm.1
  by_cases pawn : pc.kind = .pawn
  · have eq : pc = ⟨p.turn,.pawn⟩ := by cases pc; simp_all
    rw [if_pos pawn] at how
    have prom := how.2
    rw [eq] at hs
    by_cases last : m.dst.2 = lastRank p.turn
    · rw [if_pos last] at prom
      simpa [choices, hs, last] using prom
    · rw [if_neg last] at prom
      simpa [choices, hs, last] using prom
  · rw [if_neg pawn] at how
    have diff : p.board m.src ≠ some ⟨p.turn,.pawn⟩ := by
      intro hp
      rw [hs] at hp
      cases hp
      exact pawn rfl
    simp [choices, diff, how.1]

theorem covers {p : Position} {m : Move} (hm : Legal p m) : m ∈ candidates p := by
  obtain ⟨pc, hs, turn, _, _⟩ := hm.1
  apply List.mem_flatMap.mpr
  refine ⟨m.src, sq_mem _, ?_⟩
  simp only [hs, Option.map_some, turn, if_true]
  apply List.mem_flatMap.mpr
  exact ⟨m.dst, sq_mem _, List.mem_map.mpr ⟨m.promotion, choices_complete hm, rfl⟩⟩

instance legalExists (p : Position) : Decidable (∃ m, Legal p m) :=
  decidable_of_iff (∃ m ∈ candidates p, Legal p m)
    ⟨fun ⟨m,_,h⟩ => ⟨m,h⟩,fun ⟨m,h⟩ => ⟨m,covers h,h⟩⟩

instance legalSome (p : Position) (P : Move → Prop) [DecidablePred P] :
    Decidable (∃ m, Legal p m ∧ P m) :=
  decidable_of_iff (∃ m ∈ candidates p, Legal p m ∧ P m)
    ⟨fun ⟨m,_,h⟩ => ⟨m,h⟩,fun ⟨m,h⟩ => ⟨m,covers h.1,h⟩⟩

instance legalAll (p : Position) (P : Move → Prop) [DecidablePred P] :
    Decidable (∀ m, Legal p m → P m) :=
  decidable_of_iff (∀ m ∈ candidates p, Legal p m → P m)
    ⟨fun h m hm => h m (covers hm) hm,fun h m _ hm => h m hm⟩

private instance decEp (p : Position) (s : Square) : Decidable (EnPassantPossible p s) := by
  unfold EnPassantPossible
  infer_instance

private def colorEq (f g : Color → Bool) : Decidable (f = g) :=
  decidable_of_iff (f .white = g .white ∧ f .black = g .black)
    ⟨fun h => funext (fun c => by cases c; exact h.1; exact h.2),
      fun h => ⟨congrFun h _, congrFun h _⟩⟩

instance sameDec (p q : Position) : Decidable (Same p q) := by
  let : Decidable (p.board = q.board) := decidable_of_iff (∀ s, p.board s = q.board s)
    ⟨funext,congrFun⟩
  let : Decidable (p.castleShort = q.castleShort) := colorEq _ _
  let : Decidable (p.castleLong = q.castleLong) := colorEq _ _
  unfold Same
  infer_instance

private theorem computed_visits (p : Position) (l : List Position) :
    visits p l = (l.filter (fun q => decide (Same p q))).length := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    by_cases h : Same p q <;> simp [visits_cons, h, ih, Nat.add_comm]

instance repDec (n : ℕ) (g : Game) : Decidable (Repeated n g) := by
  by_cases tooShort : (g.pos :: g.earlier).length < n
  · exact isFalse (fun ⟨l,hs,hl,_⟩ => by have := hs.length_le; omega)
  · exact decidable_of_iff (n ≤ ((g.pos :: g.earlier).filter (fun q => decide (Same g.pos q))).length)
      (by rw [repeated_count, computed_visits])

instance claimDec (g : Game) : Decidable (CanClaimDraw g) := by
  unfold CanClaimDraw
  infer_instance
instance mateDec (p : Position) : Decidable (Checkmate p) := by unfold Checkmate; infer_instance
instance staleDec (p : Position) : Decidable (Stalemate p) := by unfold Stalemate; infer_instance
instance activeDec (g : Game) : Decidable (Active g) := by unfold Active; infer_instance

def heldDecision (c : Color) : (n : ℕ) → (g : Game) → Decidable (Held c n g)
  | 0, _ => isTrue True.intro
  | n+1, g => by
    let inst : DecidablePred (fun m => Held c n (g.next m)) := fun m => heldDecision c n (g.next m)
    unfold Held
    infer_instance

def test (c : Color) (n : ℕ) (g : Game) : Bool := @decide _ (heldDecision c n g)

theorem specification (c : Color) (n : ℕ) (g : Game) : test c n g = true ↔ Held c n g := by
  let := heldDecision c n g
  exact decide_eq_true_iff

theorem exact_root : (type_of% @OMA.S_wp_first_move_advantage_in_chess.main) ↔
    (test .white 21751 initial && test .black 21751 initial) = true := by
  simp only [Bool.and_eq_true, specification]
  exact root_iff

#print axioms covers
#print axioms exact_root
end ChessExecutable

namespace ChessCompactSearch
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessReachableHistory ChessIrreversible
open ChessCaptureHistory ChessBoundedSearch ChessMoveDecisions

theorem agrees_held {g h : Game} (a : Agrees g h) (c : Color) (n : ℕ) :
    Held c n g ↔ Held c n h := by
  induction n generalizing g h with
  | zero => rfl
  | succ n ih =>
    have active : Active g ↔ Active h := by simp only [Active, a.pos, a.repeated, a.clock]
    simp only [Held, a.pos, active]
    by_cases turn : h.pos.turn = c
    · simp only [turn, if_true]
      have he : (∃ m, Legal h.pos m ∧ Held c n (g.next m)) ↔ ∃ m, Legal h.pos m ∧ Held c n (h.next m) := by
        apply exists_congr
        intro m
        exact and_congr_right (fun hm => ih (a.next m (a.pos.symm ▸ hm)))
      rw [he, show CanClaimDraw g ↔ CanClaimDraw h from ⟨a.claimForward,a.symm.claimForward⟩]
    · simp only [turn, if_false]
      have he : (∀ m, Legal h.pos m → Held c n (g.next m)) ↔ ∀ m, Legal h.pos m → Held c n (h.next m) := by
        apply forall_congr'
        intro m
        exact forall_congr' (fun hm => ih (a.next m (a.pos.symm ▸ hm)))
      rw [he]

def next (g : Game) (m : Move) : Game :=
  let v := g.next m
  if v.clock = 0 then {v with earlier := []} else v

theorem next_agrees {g : Game} (hp : Past g) {m : Move} (hm : Legal g.pos m) :
    Agrees (g.next m) (next g m) := by
  by_cases reset : g.pos.board m.src = some ⟨g.pos.turn,.pawn⟩ ∨ g.pos.board m.dst ≠ none
  · have hc : (g.next m).clock = 0 := by simp [Game.next, reset]
    rw [next, if_pos hc]
    exact reset.elim (forget_pawn_move hp hm) (forget_capture hp hm)
  · have hc : (g.next m).clock ≠ 0 := by simp [Game.next, reset]
    simp only [next, hc, if_false]
    exact ⟨rfl,rfl,fun _ _ => rfl⟩

theorem next_past {g : Game} (hp : Past g) {m : Move} (hm : Legal g.pos m) : Past (next g m) := by
  simp only [next]
  split
  · simp [Past]
  · exact past_next hp hm

def moves (p : Position) := (candidates p).filter (fun m => decide (Legal p m))
theorem mem_moves (p : Position) (m : Move) : m ∈ moves p ↔ Legal p m := by
  simp [moves, and_iff_right_of_imp (covers (m := m))]

def announced (g : Game) (m : Move) : Bool :=
  if 100 ≤ (g.next m).clock then true else decide (Repeated 3 (g.next m))
def claim (g : Game) (ms : List Move) : Bool :=
  if 100 ≤ g.clock then true
  else if g.earlier.isEmpty && g.clock < 99 then false
  else if decide (Repeated 3 g) then true
  else ms.any (announced g)

private theorem short_rep {g : Game} (h : g.earlier = []) : ¬ Repeated 3 g := by
  rintro ⟨l,sub,ln,_⟩
  have := sub.length_le
  simp [h,ln] at this
private theorem short_next_rep {g : Game} (h : g.earlier = []) (m : Move) : ¬ Repeated 3 (g.next m) := by
  rintro ⟨l,sub,ln,_⟩
  have := sub.length_le
  simp [Game.next,h,ln] at this

theorem claim_spec (g : Game) : claim g (moves g.pos) = true ↔ CanClaimDraw g := by
  unfold claim CanClaimDraw
  split
  · tauto
  · rename_i under
    split
    · rename_i short
      simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at short
      obtain ⟨empty,hc⟩ := short
      have small (m : Move) : (g.next m).clock < 100 := by dsimp [Game.next]; split <;> omega
      simp [short_rep empty, short_next_rep empty, under, Nat.not_le.mpr (small _)]
    · split
      · rename_i rep
        simp_all
      · rename_i rep
        simp_all [List.any_eq_true, mem_moves, announced]
        simp only [Nat.not_le.mpr under, false_or, or_comm]

/-- Last-ply leaves only need a legal escape when the designated king is in check. -/
def leaf (c : Color) (g : Game) : Bool :=
  if g.pos.turn = c then
    if decide (InCheck g.pos.board c) then (candidates g.pos).any (fun m => decide (Legal g.pos m))
    else true
  else true

private theorem leaf_spec (c : Color) (g : Game) : leaf c g = true ↔ Held c 1 g := by
  have has : ((candidates g.pos).any fun m => decide (Legal g.pos m)) = true ↔ ∃ m, Legal g.pos m := by
    simp [List.any_eq_true, and_iff_right_of_imp (covers (p := g.pos))]
  by_cases t : g.pos.turn = c
  · by_cases check : InCheck g.pos.board c
    · simp only [leaf, t, check, decide_true, if_true, has, Held, and_true]
      constructor
      · rintro ⟨m,hm⟩
        exact ⟨fun h => (h.2 ⟨m,hm⟩).elim, fun _ => .inr ⟨m,hm⟩⟩
      · rintro ⟨safe,_⟩
        by_contra absent
        exact safe ⟨t ▸ check, absent⟩ rfl
    · have nm : ¬ Checkmate g.pos := fun h => check (t ▸ h.1)
      simp [leaf, t, check, Held, nm]
      intro a
      right
      by_contra absent
      exact a.2.1 ⟨fun h => check (t ▸ h),absent⟩
  · simp [leaf, t, Held]

def search (c : Color) : ℕ → Game → Bool
  | 0, _ => true
  | 1, g => leaf c g
  | n+2, g =>
    let ms := moves g.pos
    if ms.isEmpty then !decide (InCheck g.pos.board g.pos.turn) || decide (g.pos.turn ≠ c)
    else if 150 ≤ g.clock then true
    else if decide (Repeated 5 g) then true
    else if g.pos.turn = c then claim g ms || ms.any (fun m => search c (n+1) (next g m))
    else ms.all (fun m => search c (n+1) (next g m))

theorem search_spec (c : Color) (n : ℕ) (g : Game) (past : Past g) :
    search c n g = true ↔ Held c n g := by
  match n with
  | 0 => simp [search, Held]
  | 1 => exact leaf_spec c g
  | n+2 =>
    have classify (m : Move) (hm : Legal g.pos m) :
        search c (n+1) (next g m) = true ↔ Held c (n+1) (g.next m) :=
      (search_spec c (n+1) _ (next_past past hm)).trans (agrees_held (next_agrees past hm) c _).symm
    have none_iff : (moves g.pos).isEmpty = true ↔ ¬ ∃ m, Legal g.pos m := by
      simp [List.isEmpty_iff, List.eq_nil_iff_forall_not_mem, mem_moves]
    by_cases no : ¬ ∃ m, Legal g.pos m
    · have emp := none_iff.mpr no
      by_cases ch : InCheck g.pos.board g.pos.turn
      · have mate : Checkmate g.pos := ⟨ch,no⟩
        simp [search,emp,ch,Held,Active,mate]
      · have stal : Stalemate g.pos := ⟨ch,no⟩
        have nm : ¬ Checkmate g.pos := fun h => ch h.1
        simp [search,emp,ch,Held,Active,stal,nm]
    · have avail := not_not.mp no
      have emp : ¬(moves g.pos).isEmpty = true := fun h => no (none_iff.mp h)
      have nm : ¬ Checkmate g.pos := fun h => h.2 avail
      have ns : ¬ Stalemate g.pos := fun h => h.2 avail
      by_cases endClock : 150 ≤ g.clock
      · simp [search,emp,Held,Active,nm,ns,endClock,Nat.not_lt_of_ge endClock]
      by_cases endRep : Repeated 5 g
      · simp [search,emp,Held,Active,nm,ns,endClock,endRep]
      have act : Active g := ⟨nm,ns,endRep,Nat.lt_of_not_ge endClock⟩
      by_cases t : g.pos.turn = c
      · rw [search, Held]
        simp [emp, endClock, endRep, t, claim_spec, List.any_eq_true, mem_moves, nm, act]
        exact or_congr_right (exists_congr (fun m => and_congr_right (classify m)))
      · rw [search, Held]
        simp [emp, endClock, endRep, t, List.all_eq_true, mem_moves, nm, act]
        exact forall_congr' (fun m => forall_congr' (classify m))

theorem exact_root : (type_of% @OMA.S_wp_first_move_advantage_in_chess.main) ↔
    (search .white 21751 initial && search .black 21751 initial) = true := by
  simp only [Bool.and_eq_true,search_spec _ _ _ initial_past]
  exact root_iff

#print axioms search_spec
#print axioms exact_root
end ChessCompactSearch

namespace ChessOpeningTranspositions
open OMA.S_wp_first_move_advantage_in_chess ChessIrreversible ChessReachableHistory
open ChessMoveDecisions
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

def push (i : Fin 8) : Move := ⟨(i,1),(i,2),none⟩
def reply : Move := ⟨(4,6),(4,4),none⟩
def before (i : Fin 8) : Game := (initial.next (push i)).next reply
def line (i j : Fin 8) : Game := (before i).next (push j)

theorem first_legal : ∀ i, Legal initial.pos (push i) := by decide
theorem reply_legal : ∀ i, Legal (initial.next (push i)).pos reply := by decide
theorem last_legal : ∀ i j, i ≠ j → Legal (before i).pos (push j) := by decide
private theorem last_pawn : ∀ i j, i ≠ j →
    (before i).pos.board (push j).src = some ⟨.white,.pawn⟩ := by decide

private theorem eq_pos {p q : Position}
    (b : ∀ s, p.board s = q.board s) (t : p.turn = q.turn)
    (ks : ∀ c, p.castleShort c = q.castleShort c) (qs : ∀ c, p.castleLong c = q.castleLong c)
    (ep : p.enPassant = q.enPassant) : p = q := by
  have hb := funext b
  have hk := funext ks
  have hq := funext qs
  cases p; cases q
  simp_all

private theorem boards : ∀ i j (s : Square), (line i j).pos.board s = (line j i).pos.board s := by decide
private theorem shorts (c : Color) : ∀ i j, (line i j).pos.castleShort c = (line j i).pos.castleShort c := by
  cases c <;> decide
private theorem longs (c : Color) : ∀ i j, (line i j).pos.castleLong c = (line j i).pos.castleLong c := by
  cases c <;> decide
private theorem eps : ∀ i j, (line i j).pos.enPassant = (line j i).pos.enPassant := by decide
private theorem clocks : ∀ i j, (line i j).clock = (line j i).clock := by decide

theorem same_position (i j : Fin 8) : (line i j).pos = (line j i).pos :=
  eq_pos (boards i j) rfl (fun c => shorts c i j) (fun c => longs c i j) (eps i j)

theorem collapse (i j : Fin 8) (diff : i ≠ j) (c : Color) (goal : Outcome → Prop) :
    Guarantees c goal (line i j) ↔ Guarantees c goal (line j i) := by
  have clear (a b : Fin 8) (h : a ≠ b) : Agrees (line a b) {(line a b) with earlier := []} :=
    forget_pawn_move (past_next (past_next initial_past (first_legal a)) (reply_legal a))
      (last_legal a b h) (last_pawn a b h)
  have link : Agrees {(line i j) with earlier := []} {(line j i) with earlier := []} :=
    ⟨same_position i j, clocks i j, fun _ _ => rfl⟩
  exact ((clear i j diff).guarantees c goal).trans
    ((link.guarantees c goal).trans ((clear j i diff.symm).guarantees c goal).symm)

#print axioms first_legal
#print axioms last_legal
#print axioms collapse
end ChessOpeningTranspositions

namespace ChessHistoryWindow
open OMA.S_wp_first_move_advantage_in_chess ChessIrreversible ChessReachableHistory ChessCompactSearch

/-- Under compression the halfmove clock is exactly the number of earlier
positions retained. This bounds storage independently of the size of the game tree. -/
theorem next_length {g : Game} (eq : g.earlier.length = g.clock) (m : Move) :
    (ChessCompactSearch.next g m).earlier.length = (ChessCompactSearch.next g m).clock := by
  by_cases reset : g.pos.board m.src = some ⟨g.pos.turn,.pawn⟩ ∨ g.pos.board m.dst ≠ none
  · simp [ChessCompactSearch.next, Game.next, reset]
  · simp [ChessCompactSearch.next, Game.next, reset, eq]

theorem live_window {g : Game} (eq : g.earlier.length = g.clock) (live : ∀ o, ¬ Ended g o) :
    g.earlier.length ≤ 149 := by
  rw [eq]
  by_contra! h
  by_cases mate : Checkmate g.pos
  · exact live _ (.inl ⟨mate,rfl⟩)
  · exact live .draw (.inr ⟨mate,rfl,.inr (.inr (.inr (by omega)))⟩)

theorem no_claim_after_reset {g : Game} (past : Past g) {m : Move}
    (hm : Legal g.pos m) (reset : g.pos.board m.src = some ⟨g.pos.turn,.pawn⟩ ∨ g.pos.board m.dst ≠ none) :
    ¬ CanClaimDraw (g.next m) := by
  have hc : (g.next m).clock = 0 := by simp [Game.next,reset]
  have no : claim (ChessCompactSearch.next g m) (moves (ChessCompactSearch.next g m).pos) = false := by
    simp [claim,ChessCompactSearch.next,hc]
  exact fun h => Bool.noConfusion (no.symm.trans ((claim_spec _).mpr ((next_agrees past hm).claimForward h)))

inductive Wing where | short | long

def right (c : Color) (w : Wing) (p : Position) : Bool :=
  match w with | .short => p.castleShort c | .long => p.castleLong c

theorem right_back {p q : Position} (path : Reach p q) (c : Color) (w : Wing) :
    right c w q = true → right c w p = true := by
  induction path with
  | refl => exact id
  | tail _ step ih =>
    obtain ⟨m,_,rfl⟩ := step
    intro h
    apply ih
    cases w <;> exact (Bool.and_eq_true_iff.mp h).1

theorem same_right {p q : Position} (same : Same p q) (c : Color) (w : Wing) :
    right c w p = right c w q := by
  cases w
  · exact congrFun same.2.2.1 c
  · exact congrFun same.2.2.2.1 c

/-- A newly lost castling right also permits complete history erasure.
The halfmove clock is kept, including when that move was a quiet king/rook move. -/
theorem forget_right {g : Game} (past : Past g) (m : Move) (c : Color) (w : Wing)
    (had : right c w g.pos = true) (lost : right c w (g.next m).pos = false) :
    Agrees (g.next m) {(g.next m) with earlier := []} := by
  apply erase_history
  intro p path q mem same
  have old : right c w q = true := by
    rcases List.mem_cons.mp mem with rfl | earlier
    · exact had
    · exact right_back (past _ earlier) c w had
  have restored := right_back path c w ((same_right same c w).trans old)
  simp_all

#print axioms next_length
#print axioms live_window
#print axioms no_claim_after_reset
#print axioms forget_right
end ChessHistoryWindow

namespace ChessPrunedSearch
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessCompactSearch ChessMoveDecisions
open ChessIrreversible ChessBoundedSearch

/-- Cache the 64 square lookups once when a position is evaluated. -/
def snapshot (p : Position) : Position :=
  let table := Vector.ofFn (fun (i : Fin 8) => Vector.ofFn (fun (j : Fin 8) => p.board (i,j)))
  {p with board := fun (i,j) => (table[i])[j]}

theorem snapshot_eq (p : Position) : snapshot p = p := by
  have hb : (snapshot p).board = p.board := by
    funext s
    rcases s with ⟨i,j⟩
    simp [snapshot]
  cases p
  simp_all [snapshot]

def snapNext (g : Game) (m : Move) : Game :=
  let h := ChessCompactSearch.next g m
  {h with pos := snapshot h.pos}
theorem snapNext_eq (g : Game) (m : Move) : snapNext g m = ChessCompactSearch.next g m := by
  simp [snapNext,snapshot_eq]

def someMove (p : Position) (f : Move → Bool) : Bool :=
  (candidates p).any fun m => decide (Legal p m) && f m
def allMoves (p : Position) (f : Move → Bool) : Bool :=
  (candidates p).all fun m => !decide (Legal p m) || f m

theorem some_spec (p : Position) (f : Move → Bool) :
    someMove p f = (moves p).any f := by
  apply Bool.eq_iff_iff.mpr
  simp only [someMove,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,mem_moves]
  exact ⟨fun ⟨m,_,l,r⟩ => ⟨m,l,r⟩,fun ⟨m,l,r⟩ => ⟨m,covers l,l,r⟩⟩
theorem all_spec (p : Position) (f : Move → Bool) :
    allMoves p f = (moves p).all f := by
  apply Bool.eq_iff_iff.mpr
  simp only [allMoves,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,mem_moves]
  constructor
  · intro h m hm
    exact (h m (covers hm)).resolve_left (not_not.mpr hm)
  · intro h m _
    by_cases hm : Legal p m
    · exact .inr (h m hm)
    · exact .inl hm

def fastClaim (g : Game) : Bool :=
  if g.earlier.isEmpty && g.clock < 99 then false else claim g (moves g.pos)

theorem fastClaim_eq (g : Game) : fastClaim g = claim g (moves g.pos) := by
  unfold fastClaim
  split
  · rename_i h
    have hc : g.clock < 99 := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
    simp [claim,h,show ¬100 ≤ g.clock by omega]
  · rfl

/-- Opponent nodes universally quantify only over legal moves. At own nodes
a surviving child is sufficient. Terminal mate retains precedence over a draw. -/
def solve (c : Color) : ℕ → Game → Bool
  | 0, _ => true
  | 1, g => leaf c g
  | n+2, g =>
    if 150 ≤ g.clock then leaf c g
    else if decide (Repeated 5 g) then leaf c g
    else if g.pos.turn = c then
      if fastClaim g then leaf c g
      else if someMove g.pos (fun m => solve c (n+1) (snapNext g m)) then true
      else if someMove g.pos (fun _ => true) then false else leaf c g
    else allMoves g.pos (fun m => solve c (n+1) (snapNext g m))

private theorem leaf_value (c : Color) (g : Game) (t : g.pos.turn = c) :
    leaf c g = (!decide (InCheck g.pos.board g.pos.turn) || !(moves g.pos).isEmpty) := by
  apply Bool.eq_iff_iff.mpr
  have has : ((candidates g.pos).any fun m => decide (Legal g.pos m)) = true ↔ ∃ m, Legal g.pos m := by
    simp [List.any_eq_true, and_iff_right_of_imp (covers (p := g.pos))]
  have e : (moves g.pos).isEmpty = true ↔ ¬ ∃ m, Legal g.pos m := by
    simp [List.isEmpty_iff, List.eq_nil_iff_forall_not_mem, mem_moves]
  by_cases check : InCheck g.pos.board c <;> simp [leaf,t,check,has,← Bool.not_eq_true, e]

theorem solve_eq (c : Color) (n : ℕ) (g : Game) : solve c n g = search c n g := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | n+2 =>
    have childrenEq : (fun m => solve c (n+1) (snapNext g m)) =
        (fun m => search c (n+1) (ChessCompactSearch.next g m)) :=
      funext (fun m => by rw [snapNext_eq,solve_eq])
    rw [solve, search, childrenEq, some_spec, some_spec, all_spec, fastClaim_eq]
    by_cases e : (moves g.pos).isEmpty = true
    · have nil := List.isEmpty_iff.mp e
      by_cases t : g.pos.turn = c
      · simp [t,leaf_value c g t,nil]
      · simp [t,nil,leaf]
    · have e' : (moves g.pos).isEmpty = false := Bool.eq_false_iff.mpr e
      have any : ((moves g.pos).any fun _ => true) = true := by
        cases h : moves g.pos with
        | nil => simp [h] at e
        | cons m l => simp
      by_cases t : g.pos.turn = c
      · by_cases cl : claim g (moves g.pos) = true <;>
          simp [t,leaf_value c g t,e',any,cl]
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
      · simp [t,e',leaf]

theorem exact_root : (type_of% @OMA.S_wp_first_move_advantage_in_chess.main) ↔
    (solve .white 21751 initial && solve .black 21751 initial) = true := by
  simp only [solve_eq]
  exact ChessCompactSearch.exact_root

#print axioms solve_eq
#print axioms exact_root
end ChessPrunedSearch

namespace ChessHorizonParity
open OMA.S_wp_first_move_advantage_in_chess ChessBoundedSearch

def turnAfter : ℕ → Color → Color
  | 0, c => c
  | n+1, c => turnAfter n c.other

/-- Extending a bounded non-loss test by one ply changes nothing when the
new leaf has the opponent to move: the designated player cannot be mated there. -/
theorem skip_last (c : Color) (n : ℕ) (g : Game) (turn : turnAfter n g.pos.turn ≠ c) :
    Held c (n+1) g ↔ Held c n g := by
  induction n generalizing g with
  | zero =>
    change g.pos.turn ≠ c at turn
    simp [Held, turn]
  | succ n ih =>
    have child (m : Move) : Held c (n+1) (g.next m) ↔ Held c n (g.next m) := ih _ turn
    change ((_ → _) ∧ (Active g → if g.pos.turn = c then CanClaimDraw g ∨
      ∃ m, Legal g.pos m ∧ Held c (n+1) (g.next m) else ∀ m, Legal g.pos m → Held c (n+1) (g.next m))) ↔
      ((_ → _) ∧ (Active g → if g.pos.turn = c then CanClaimDraw g ∨
      ∃ m, Legal g.pos m ∧ Held c n (g.next m) else ∀ m, Legal g.pos m → Held c n (g.next m)))
    simp only [child]

#print axioms skip_last
end ChessHorizonParity

namespace ChessBareKing
open OMA.S_wp_first_move_advantage_in_chess ChessCaptureHistory ChessBoundedSearch ChessFiniteHorizon
open ChessReachableHistory

def Allowed (c : Color) (v : Option Piece) : Prop :=
  ∀ pc, v = some pc → pc.color = c → pc.kind = .king
def Bare (c : Color) (b : Board) : Prop := ∀ s, Allowed c (b s)
def LastSafe (p : Position) : Prop := ¬ InCheck p.board p.turn.other

private theorem empty_allowed (c : Color) : Allowed c none := by simp [Allowed]
private theorem update_bare {b : Board} {c : Color} (bare : Bare c b) {v : Option Piece}
    (good : Allowed c v) (s : Square) : Bare c (Function.update b s v) := by
  intro t
  by_cases eq : t = s
  · simpa [eq] using good
  · simpa [Function.update_of_ne eq] using bare t

theorem bare_next {p : Position} {m : Move} {c : Color} (hm : Legal p m) (bare : Bare c p.board) :
    Bare c (play p m).board := by
  let moved := (p.board m.src).map (fun pc => match m.promotion with
    | some k => (⟨pc.color,k⟩ : Piece) | none => pc)
  let b₁ : Board := Function.update (Function.update p.board m.src none) m.dst moved
  let b₂ : Board := if p.board m.src = some ⟨p.turn,.pawn⟩ ∧ m.src.1 ≠ m.dst.1 ∧ p.board m.dst = none then
      Function.update b₁ (m.dst.1,m.src.2) none else b₁
  obtain ⟨pc, hs, turn, _, how⟩ := hm.1
  have good : Allowed c moved := by
    intro q hq cq
    cases pr : m.promotion with
    | none =>
      have eq : pc = q := by simpa [moved, hs, pr] using hq
      subst q
      exact bare _ _ hs cq
    | some k =>
      have eq : (⟨pc.color,k⟩ : Piece) = q := by simpa [moved, hs, pr] using hq
      subst q
      have king := bare _ _ hs cq
      have notPawn : pc.kind ≠ .pawn := by simp [king]
      rw [if_neg notPawn] at how
      simp [how.1] at pr
  have b1good : Bare c b₁ := update_bare (update_bare bare (empty_allowed _) _) good _
  have b2good : Bare c b₂ := by
    dsimp only [b₂]
    split
    · exact update_bare b1good (empty_allowed _) _
    · exact b1good
  change Bare c (ite _ (Function.update (Function.update b₂ _ none) _ _) (ite _ (Function.update (Function.update b₂ _ none) _ _) b₂))
  split
  · rename_i h
    obtain ⟨hk,src,dst⟩ := h
    have rook := short_rook hm hk src dst
    apply update_bare (update_bare b2good (empty_allowed _) _)
    intro q eq col
    cases eq
    exact bare _ _ rook col
  · split
    · rename_i h
      obtain ⟨hk,src,dst⟩ := h
      have rook := long_rook hm hk src dst
      apply update_bare (update_bare b2good (empty_allowed _) _)
      intro q eq col
      cases eq
      exact bare _ _ rook col
    · exact b2good

theorem last_safe_next {p : Position} {m : Move} (hm : Legal p m) : LastSafe (play p m) := by
  have eq : p.turn.other.other = p.turn := by cases p.turn <;> rfl
  change ¬ InCheck (play p m).board p.turn.other.other
  rw [eq]
  exact hm.2

private theorem king_step_symm {s t : Square} (h : KingStep s t) : KingStep t s := by
  have swap (a b : ℤ) : (b-a).natAbs = (a-b).natAbs := by
    rw [show b-a = -(a-b) by omega, Int.natAbs_neg]
  exact ⟨h.1.symm, by simpa only [fileDist, swap (fileOf s) (fileOf t)] using h.2.1,
    by simpa only [rankDist, swap (rankOf s) (rankOf t)] using h.2.2⟩

theorem bare_check_is_mutual {b : Board} {c : Color} (bare : Bare c.other b) (check : InCheck b c) :
    InCheck b c.other := by
  obtain ⟨k, hk, s, pc, hs, col, att⟩ := check
  have kind := bare s pc hs col
  have eq : pc = ⟨c.other,.king⟩ := by cases pc; simp_all
  subst pc
  refine ⟨s,hs,k,⟨c,.king⟩,hk,?_,king_step_symm att⟩
  cases c <;> rfl

theorem bare_held (c : Color) (n : ℕ) {g : Game} (bare : Bare c.other g.pos.board)
    (safe : LastSafe g.pos) : Held c n g := by
  induction n generalizing g with
  | zero => trivial
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · intro mate eq
      subst c
      exact safe (bare_check_is_mutual bare mate.1)
    · intro active
      split
      · have someMove : ∃ m, Legal g.pos m := by
          by_contra absent
          by_cases chk : InCheck g.pos.board g.pos.turn
          · exact active.1 ⟨chk,absent⟩
          · exact active.2.1 ⟨chk,absent⟩
        obtain ⟨m,hm⟩ := someMove
        exact Or.inr ⟨m,hm,ih (bare_next hm bare) (last_safe_next hm)⟩
      · exact fun _ hm => ih (bare_next hm bare) (last_safe_next hm)

/-- Against a bare king the other side can avoid defeat in every legal
continuation, independently of clocks, earlier repetitions and its own material. -/
theorem full_nonloss (c : Color) (g : Game) (bare : Bare c.other g.pos.board) (safe : LastSafe g.pos) :
    Guarantees c (nonloss c) g := (exact_at c g).mpr (bare_held c _ bare safe)

theorem move_to_bare {g : Game} {c : Color} (turn : g.pos.turn = c) (live : ∀ o, ¬ Ended g o)
    {m : Move} (hm : Legal g.pos m) (bare : Bare c.other (play g.pos m).board) :
    Guarantees c (nonloss c) g :=
  .move m live turn hm (full_nonloss c (g.next m) bare (last_safe_next hm))

def bareTest (c : Color) (b : Board) : Bool :=
  ChessExecutable.squares.all fun s => match b s with
    | none => true
    | some pc => decide (pc.color ≠ c ∨ pc.kind = .king)

theorem bareTest_spec (c : Color) (b : Board) : bareTest c b = true ↔ Bare c b := by
  have sq : ∀ s : Square, s ∈ ChessExecutable.squares := by decide
  simp only [bareTest, List.all_eq_true]
  constructor
  · intro test s pc hs col
    have h := test s (sq s)
    simpa [hs,col] using h
  · intro bare s _
    cases hs : b s with
    | none => rfl
    | some pc =>
      by_cases col : pc.color = c
      · simp [bare s pc hs col]
      · simp [col]

/-- In every actual successor position, counting the opponent's non-king
pieces on the 64 squares suffices for this terminal non-loss certificate. -/
theorem checked_successor {g : Game} {m : Move} (hm : Legal g.pos m) (c : Color)
    (cert : bareTest c.other (play g.pos m).board = true) :
    Guarantees c (nonloss c) (g.next m) :=
  full_nonloss c _ ((bareTest_spec _ _).mp cert) (last_safe_next hm)

theorem both_bare_dead {p : Position} (w : Bare .white p.board) (b : Bare .black p.board)
    (safe : LastSafe p) : Dead p := by
  rintro ⟨q,path,mate⟩
  have all : Bare .white q.board ∧ Bare .black q.board ∧ LastSafe q := by
    clear mate
    induction path with
    | refl => exact ⟨w,b,safe⟩
    | tail _ step ih =>
      obtain ⟨m,hm,rfl⟩ := step
      exact ⟨bare_next hm ih.1,bare_next hm ih.2.1,last_safe_next hm⟩
  have bare : Bare q.turn.other q.board := by cases q.turn <;> first | exact all.1 | exact all.2.1
  exact all.2.2 (bare_check_is_mutual bare mate.1)

#print axioms full_nonloss
#print axioms checked_successor
#print axioms move_to_bare
#print axioms both_bare_dead
end ChessBareKing

namespace ChessSearchControls
open OMA.S_wp_first_move_advantage_in_chess ChessBoundedSearch ChessPrunedSearch ChessMoveDecisions
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- White Kf6 Qg6, Black Kh8, White to move. Qg7 delivers mate. -/
def start : Game where
  pos := {
    board := fun s => if s = (5,5) then some ⟨.white,.king⟩
      else if s = (6,5) then some ⟨.white,.queen⟩
      else if s = (7,7) then some ⟨.black,.king⟩ else none
    turn := .white
    castleShort := fun _ => false
    castleLong := fun _ => false
    enPassant := none
  }
  clock := 0
  earlier := []

def matingMove : Move := ⟨(6,5),(6,6),none⟩
theorem legal_mate : Legal start.pos matingMove := by decide
theorem mate : Checkmate (start.next matingMove).pos := by
  let := ChessExecutable.mateDec (start.next matingMove).pos
  decide

private theorem active : Active start := by
  refine ⟨fun h => h.2 ⟨matingMove,legal_mate⟩,fun h => h.2 ⟨matingMove,legal_mate⟩,?_,by decide⟩
  rintro ⟨l,sub,ln,_⟩
  have := sub.length_le
  simp [start,ln] at this

private theorem live : ∀ o, ¬ Ended start o := by
  intro o h
  rcases h with ⟨m,_⟩ | ⟨_,_,st|dead|rep|clock⟩
  · exact active.1 m
  · exact active.2.1 st
  · exact dead ⟨_,.single ⟨_,legal_mate,rfl⟩,mate⟩
  · exact active.2.2.1 rep
  · exact (Nat.not_le.mpr active.2.2.2) clock

theorem white_forces_win : Guarantees .white (fun o => o = .whiteWins) start :=
  .move matingMove live rfl legal_mate (.ended (.inl ⟨mate,rfl⟩) rfl)

/-- A losing control. The verified executable must reject Black already at one ply. -/
theorem rejects_black : solve .black 2 start = false := by
  apply Bool.eq_false_iff.mpr
  intro accepted
  rw [solve_eq, ChessCompactSearch.search_spec _ _ _ (by simp [ChessIrreversible.Past,start])] at accepted
  obtain ⟨_,strategy⟩ := accepted
  have reply := strategy active
  rw [if_neg (show start.pos.turn ≠ .black by decide)] at reply
  exact (reply _ legal_mate).1 mate rfl

/-- A winning control. The White non-loss test accepts at every horizon. -/
theorem accepts_white (n : ℕ) : solve .white n start = true := by
  rw [solve_eq, ChessCompactSearch.search_spec _ _ _ (by simp [ChessIrreversible.Past,start])]
  apply ChessBareKing.bare_held
  · apply (ChessBareKing.bareTest_spec _ _).mp
    decide
  · change ¬ InCheck start.pos.board .black
    decide

#print axioms rejects_black
#print axioms accepts_white
#print axioms white_forces_win
end ChessSearchControls

namespace ChessEndgameSearch
open OMA.S_wp_first_move_advantage_in_chess ChessBoundedSearch ChessPrunedSearch ChessBareKing
open ChessExecutable ChessCompactSearch ChessIrreversible ChessMoveDecisions

def certificate (c : Color) (g : Game) : Bool :=
  bareTest c.other g.pos.board && !decide (InCheck g.pos.board g.pos.turn.other)

theorem certificate_sound {c : Color} {g : Game} (h : certificate c g = true) :
    Guarantees c (nonloss c) g := by
  obtain ⟨hb,hs⟩ := Bool.and_eq_true_iff.mp h
  exact full_nonloss c g ((bareTest_spec _ _).mp hb) (by simpa [LastSafe] using hs)

def evaluate (c : Color) : ℕ → Game → Bool
  | 0, _ => true
  | 1, g => leaf c g
  | n+2, g =>
    if certificate c g then true
    else if 150 ≤ g.clock then leaf c g
    else if decide (Repeated 5 g) then leaf c g
    else if g.pos.turn = c then
      if fastClaim g then leaf c g
      else if someMove g.pos (fun m => evaluate c (n+1) (snapNext g m)) then true
      else if someMove g.pos (fun _ => true) then false else leaf c g
    else allMoves g.pos (fun m => evaluate c (n+1) (snapNext g m))

private theorem some_agree {p : Position} {f k : Move → Bool}
    (eq : ∀ m, Legal p m → f m = k m) : someMove p f = someMove p k := by
  apply Bool.eq_iff_iff.mpr
  simp only [some_spec,List.any_eq_true,mem_moves]
  exact exists_congr (fun m => and_congr_right (fun hm => by rw [eq m hm]))

private theorem all_agree {p : Position} {f k : Move → Bool}
    (eq : ∀ m, Legal p m → f m = k m) : allMoves p f = allMoves p k := by
  apply Bool.eq_iff_iff.mpr
  simp only [all_spec,List.all_eq_true,mem_moves]
  exact forall_congr' (fun m => forall_congr' (fun hm => by rw [eq m hm]))

theorem evaluate_eq (c : Color) (n : ℕ) (g : Game) (hp : Past g) :
    evaluate c n g = solve c n g := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | n+2 =>
    by_cases cert : certificate c g = true
    · have h := necessary c (n+2) (certificate_sound cert)
      rw [evaluate, if_pos cert]
      exact ((solve_eq c (n+2) g).trans ((search_spec _ _ _ hp).mpr h)).symm
    · have children (m : Move) (hm : Legal g.pos m) :
          evaluate c (n+1) (snapNext g m) = solve c (n+1) (snapNext g m) :=
        evaluate_eq c _ _ (by rw [snapNext_eq]; exact next_past hp hm)
      rw [evaluate, if_neg cert, solve, some_agree children, all_agree children]

theorem exact_root : (type_of% @OMA.S_wp_first_move_advantage_in_chess.main) ↔
    (evaluate .white 21751 initial && evaluate .black 21751 initial) = true := by
  rw [evaluate_eq _ _ _ initial_past,evaluate_eq _ _ _ initial_past]
  exact ChessPrunedSearch.exact_root

#print axioms certificate_sound
#print axioms exact_root
end ChessEndgameSearch

namespace ChessOpeningBounds
open OMA.S_wp_first_move_advantage_in_chess ChessBoundedSearch ChessIrreversible

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem white_two : Held .white 3 initial := by
  apply (ChessCompactSearch.search_spec _ _ _ initial_past).mp
  decide

theorem white_three : Held .white 4 initial :=
  (ChessHorizonParity.skip_last .white 3 initial (by decide)).mpr white_two

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem black_one : Held .black 2 initial := by
  apply (ChessCompactSearch.search_spec _ _ _ initial_past).mp
  decide

theorem black_two : Held .black 3 initial :=
  (ChessHorizonParity.skip_last .black 2 initial (by decide)).mpr black_one


#print axioms white_three
#print axioms black_two
end ChessOpeningBounds

