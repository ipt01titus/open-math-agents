import ChessOpeningReturns
import ChessTightRepetition

namespace ChessTightOpeningLoops
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessOpeningReturns
open ChessBlackOpeningPolicy ChessFiniteHorizon
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private theorem quietPair {i j : Fin 20} {c d : Move} (hc : Legal (pair i j) c)
    (hd : Legal (play (pair i j) c) d) (same : (play (play (pair i j) c) d).board = initial.pos.board) :
    16 ≤ i.val ∧ 16 ≤ j.val := by
  obtain ⟨ha,hb⟩ := indexed i j
  have ab := budget_le ha
  have bc := budget_le hb
  have cd := budget_le hc
  have de := budget_le hd
  change budget (first i) ≤ budget initial.pos at ab
  change budget (pair i j) ≤ budget (first i) at bc
  have eq : budget (play (play (pair i j) c) d) = budget initial.pos := by
    unfold budget ChessIrreversible.pawnWeight ChessIrreversible.squareWeight
    rw [same]
  constructor
  · by_contra! h
    have test : ∀ t : Fin 20, t.val < 16 → initial.pos.board (opener t).src = some ⟨.white,.pawn⟩ := by decide
    have lt := reset_strict ha (Or.inl (test i h))
    change budget (first i) < budget initial.pos at lt
    omega
  · by_contra! h
    have test : ∀ u v : Fin 20, v.val < 16 → (first u).board (answer v).src = some ⟨.black,.pawn⟩ := by decide +kernel
    have lt := reset_strict hb (Or.inl (test i j h))
    change budget (pair i j) < budget (first i) at lt
    omega

private theorem update_no {b : Board} {s a : Square} {v : Option Piece} {pc : Piece}
    (old : b s ≠ some pc) (other : v ≠ some pc) : Function.update b a v s ≠ some pc := by
  by_cases eq : s = a
  · simpa only [eq,Function.update_self] using other
  · simpa only [Function.update_of_ne eq] using old

private theorem ifGood {b d : Board} {c : Prop} [Decidable c] {s : Square} {pc : Piece}
    (l : b s ≠ some pc) (r : d s ≠ some pc) : (if c then b else d) s ≠ some pc := by
  split <;> assumption

/-- A legal move cannot restore an opponent's piece to a square where it was absent. -/
theorem opponentPiece {p : Position} {m : Move} (hm : Legal p m) {s pc}
    (enemy : pc.color ≠ p.turn) (old : p.board s ≠ some pc) : (play p m).board s ≠ some pc := by
  obtain ⟨q,src,mover,_⟩ := hm.1
  have rookie : some (⟨p.turn,.rook⟩ : Piece) ≠ some pc := by rintro h; exact enemy ((congrArg Piece.color (Option.some.inj h)).symm)
  have update : (p.board m.src).map (fun v => match m.promotion with
      | some k => ⟨v.color,k⟩ | none => v) ≠ some pc := by
    rw [src,Option.map_some]
    cases m.promotion with
    | none => rintro eq; exact enemy ((congrArg Piece.color (Option.some.inj eq)).symm.trans mover)
    | some k => rintro eq; exact enemy ((congrArg Piece.color (Option.some.inj eq)).symm.trans mover)
  have first := update_no (a := m.dst) (update_no (a := m.src) old (by simp : (none : Option Piece) ≠ some pc)) update
  have empty : (none : Option Piece) ≠ some pc := by simp
  let b1 : Board := Function.update (Function.update p.board m.src none) m.dst ((p.board m.src).map fun v =>
    match m.promotion with | some k => ⟨v.color,k⟩ | none => v)
  let b2 : Board := if p.board m.src = some ⟨p.turn,.pawn⟩ ∧ m.src.1 ≠ m.dst.1 ∧ p.board m.dst = none then
    Function.update b1 (m.dst.1,m.src.2) none else b1
  have b2good : b2 s ≠ some pc := ifGood (update_no first empty) first
  simp only [play]
  apply ifGood
  · exact update_no (update_no b2good empty) rookie
  · apply ifGood
    · exact update_no (update_no b2good empty) rookie
    · exact b2good

private def test (i j : Fin 20) :=
  let p := pair i j
  (ChessSparseCandidates.allLegal p fun c =>
    decide (c = back (opener i)) ||
    decide ((play p c).board (opener i).src ≠ some ⟨.white,.knight⟩)) &&
  (ChessSparseCandidates.allLegal (play p (back (opener i))) fun d =>
    decide (d = back (answer j)) ||
    decide ((play (play p (back (opener i))) d).board (answer j).src ≠ initial.pos.board (answer j).src))

private theorem fromTest {i j : Fin 20} {c d : Move} (ok : test i j = true) (hi : 16 ≤ i.val)
    (hc : Legal (pair i j) c) (hd : Legal (play (pair i j) c) d)
    (same : (play (play (pair i j) c) d).board = initial.pos.board) :
    c = back (opener i) ∧ d = back (answer j) := by
  obtain ⟨white,black⟩ := Bool.and_eq_true_iff.mp ok
  have knight : ∀ t : Fin 20, 16 ≤ t.val → initial.pos.board (opener t).src = some ⟨.white,.knight⟩ := by decide
  have landed : (play (pair i j) c).board (opener i).src = some ⟨.white,.knight⟩ := by
    by_contra missing
    have cannot := opponentPiece hd (s := (opener i).src) (pc := ⟨.white,.knight⟩) (show Color.white ≠ Color.black by decide) missing
    exact cannot (same ▸ knight i hi)
  have f := (ChessSparseCandidates.allLegal_spec ..).mp white c hc
  change (decide (c = back (opener i)) || decide (_ ≠ _)) = true at f
  simp only [landed,ne_self_iff_false,decide_false,Bool.or_false,decide_eq_true_eq] at f
  subst c
  have z := (ChessSparseCandidates.allLegal_spec ..).mp black d hd
  refine ⟨rfl,?_⟩
  simpa [same] using z

private theorem block16_16 : test 16 16 = true := by decide +kernel
private theorem block16_17 : test 16 17 = true := by decide +kernel
private theorem block16_18 : test 16 18 = true := by decide +kernel
private theorem block16_19 : test 16 19 = true := by decide +kernel
private theorem block17_16 : test 17 16 = true := by decide +kernel
private theorem block17_17 : test 17 17 = true := by decide +kernel
private theorem block17_18 : test 17 18 = true := by decide +kernel
private theorem block17_19 : test 17 19 = true := by decide +kernel
private theorem block18_16 : test 18 16 = true := by decide +kernel
private theorem block18_17 : test 18 17 = true := by decide +kernel
private theorem block18_18 : test 18 18 = true := by decide +kernel
private theorem block18_19 : test 18 19 = true := by decide +kernel
private theorem block19_16 : test 19 16 = true := by decide +kernel
private theorem block19_17 : test 19 17 = true := by decide +kernel
private theorem block19_18 : test 19 18 = true := by decide +kernel
private theorem block19_19 : test 19 19 = true := by decide +kernel

private theorem checked (i j : Fin 20) (hi : 16 ≤ i.val) (hj : 16 ≤ j.val) : test i j = true := by
  have split (t : Fin 20) (h : 16 ≤ t.val) : t = 16 ∨ t = 17 ∨ t = 18 ∨ t = 19 := by omega
  rcases split i hi with rfl | rfl | rfl | rfl <;> rcases split j hj with rfl | rfl | rfl | rfl
  · exact block16_16
  · exact block16_17
  · exact block16_18
  · exact block16_19
  · exact block17_16
  · exact block17_17
  · exact block17_18
  · exact block17_19
  · exact block18_16
  · exact block18_17
  · exact block18_18
  · exact block18_19
  · exact block19_16
  · exact block19_17
  · exact block19_18
  · exact block19_19

/-- All four-ply returns, even if equality is tested only on the piece placement. -/
theorem classify {a b c d : Move} (ha : Legal initial.pos a) (hb : Legal (play initial.pos a) b)
    (hc : Legal (play (play initial.pos a) b) c) (hd : Legal (play (play (play initial.pos a) b) c) d)
    (same : (play (play (play (play initial.pos a) b) c) d).board = initial.pos.board) :
    ∃ i j : Fin 20, 16 ≤ i.val ∧ 16 ≤ j.val ∧ a = opener i ∧ b = answer j ∧ c = back a ∧ d = back b := by
  obtain ⟨i,j,rfl,rfl⟩ := every_pair ha hb
  obtain ⟨hi,hj⟩ := quietPair (i := i) (j := j) hc hd same
  obtain ⟨r,s⟩ := fromTest (checked i j hi hj) hi hc hd same
  exact ⟨i,j,hi,hj,rfl,rfl,r,s⟩

#print axioms classify
end ChessTightOpeningLoops
