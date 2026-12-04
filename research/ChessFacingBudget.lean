import ChessFacingFiles
import ChessPawnCaptureCost

/-! A white pawn strictly below a black pawn on the same file cannot pass it by
a straight advance. Deduct one resource for every file with such a pair, and
charge every lost deduction to the diagonal mover or to the captured pawn. -/
namespace ChessFacingBudget
open OMA.S_wp_first_move_advantage_in_chess ChessResourceBudget ChessCaptureHistory
open ChessFacingFiles ChessKingsPersist
open Finset

private def count (P : Fin 8 → Prop) [DecidablePred P] : ℤ :=
  ∑ f, if P f then 1 else 0

/-- A lost file is charged to its mover or its victim, each on one specified file. -/
private theorem count_drop (P Q : Fin 8 → Prop) [DecidablePred P] [DecidablePred Q]
    (s d : Fin 8) (A B : Prop) [Decidable A] [Decidable B]
    (lost : ∀ f, P f → ¬ Q f → (f = s ∧ A) ∨ (f = d ∧ B)) :
    count P ≤ count Q + (if A then 1 else 0) + (if B then 1 else 0) := by
  let charge (f t : Fin 8) (weight : ℤ) := if f = t then weight else 0
  let x : ℤ := if A then 1 else 0
  let y : ℤ := if B then 1 else 0
  have xpos : 0 ≤ x := by dsimp [x]; split <;> decide
  have ypos : 0 ≤ y := by dsimp [y]; split <;> decide
  have step (f : Fin 8) : (if P f then (1:ℤ) else 0) ≤
      (if Q f then 1 else 0) + charge f s x + charge f d y := by
    have l : 0 ≤ charge f s x := by dsimp [charge]; split <;> omega
    have r : 0 ≤ charge f d y := by dsimp [charge]; split <;> omega
    by_cases hp : P f
    · by_cases hq : Q f
      · simp only [hp,hq,if_true]; omega
      · rcases lost f hp hq with ⟨eq,a⟩ | ⟨eq,b⟩
        · have e : charge f s x = 1 := by simp [charge,eq,x,a]
          simp only [hp,hq,if_true,if_false]; omega
        · have e : charge f d y = 1 := by simp [charge,eq,y,b]
          simp only [hp,hq,if_true,if_false]; omega
    · simp only [hp,if_false]
      split <;> omega
  have h := Finset.sum_le_sum (s := Finset.univ) (fun f _ => step f)
  simpa [count,charge,Finset.sum_add_distrib,Finset.sum_ite_eq',x,y] using h

private theorem count_distance (P : Fin 8 → Prop) [DecidablePred P] (p : Position)
    (witness : ∀ f, P f → ∃ w, 0 < distance .white (f,w) ∧ p.board (f,w) = some ⟨.white,.pawn⟩) :
    count P ≤ pawnMoves .white p := by
  unfold count pawnMoves
  rw [Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro f _
  by_cases h : P f
  · obtain ⟨w,dist,pawn⟩ := witness f h
    have pos : 1 ≤ squareDistance .white p (f,w) := by simp [squareDistance,pawn]; omega
    have sub := Finset.single_le_sum (s := Finset.univ)
      (f := fun r => squareDistance .white p (f,r)) (fun r _ => square_nonnegative _ _ _) (Finset.mem_univ w)
    simpa [h] using pos.trans sub
  · simp only [h, if_false]
    exact Finset.sum_nonneg (fun _ _ => square_nonnegative _ _ _)

def facingCount (p : Position) : ℤ := count (Facing p)

def budget (p : Position) : ℤ := ChessResourceBudget.budget p - facingCount p

theorem material_le_budget (p : Position) : material p.board ≤ budget p := by
  have own : facingCount p ≤ pawnMoves .white p := by
    apply count_distance
    intro f h
    obtain ⟨w,b,above,white,_⟩ := h
    refine ⟨w,?_,white⟩
    change 0 < 7 - (w.val : ℤ)
    have less : w.val < b.val := above
    have := b.isLt
    omega
  have opp : 0 ≤ pawnMoves .black p := sum_nonneg (fun _ _ => square_nonnegative _ _ _)
  unfold budget ChessResourceBudget.budget
  omega

private theorem spend {p : Position} {m : Move} (v : Valid p) (hm : Legal p m) :
    budget (play p m) +
      (if p.board m.src = some ⟨p.turn,.pawn⟩ ∨ p.board m.dst ≠ none then 1 else 0) ≤ budget p := by
  let reset : Prop := p.board m.src = some ⟨p.turn,.pawn⟩ ∨ p.board m.dst ≠ none
  let _ : Decidable reset := inferInstanceAs (Decidable (_ ∨ _))
  have loss : facingCount p ≤ facingCount (play p m) +
        (if DiagonalPawn p m then 1 else 0) + (if TakesPawn p m then 1 else 0) :=
    count_drop (Facing p) (Facing (play p m)) m.src.1 m.dst.1 _ _ (fun _ => lost hm v.ep)
  have cost : ChessResourceBudget.budget (play p m) + (if reset then 1 else 0) +
      (if DiagonalPawn p m then 1 else 0) + (if TakesPawn p m then 1 else 0) ≤
      ChessResourceBudget.budget p := by
    by_cases diag : DiagonalPawn p m
    · by_cases victim : TakesPawn p m
      · simp only [diag,victim,if_true]
        obtain ⟨_,_,old,gone,pos⟩ := victim
        have h := ChessPawnCaptureCost.both_cost v hm diag.1 diag.2 old gone pos
        split <;> omega
      · have h := ChessPawnCaptureCost.diagonal_cost v hm diag.1 diag.2
        simp only [diag,victim,if_true,if_false]
        split <;> omega
    · by_cases victim : TakesPawn p m
      · simp only [diag,victim,if_false,if_true]
        obtain ⟨_,loc,old,gone,pos⟩ := victim
        have h := ChessPawnCaptureCost.victim_cost v hm loc old gone pos
        split <;> omega
      · simp only [diag,victim,if_false,add_zero]
        split
        · rename_i h
          have := ChessResourceBudget.reset_strict hm h
          omega
        · simpa using ChessResourceBudget.budget_le hm
  change budget (play p m) + (if reset then 1 else 0) ≤ budget p
  unfold budget
  omega

theorem budget_le {p : Position} {m : Move} (v : Valid p) (hm : Legal p m) :
    budget (play p m) ≤ budget p := by
  have h := spend v hm
  split at h <;> omega

theorem reset_strict {p : Position} {m : Move} (v : Valid p) (hm : Legal p m)
    (reset : p.board m.src = some ⟨p.turn,.pawn⟩ ∨ p.board m.dst ≠ none) :
    budget (play p m) < budget p := by
  have h := spend v hm
  simp only [reset,if_true] at h
  omega

theorem facing_initial : facingCount initial.pos = 8 := by decide
theorem budget_initial : budget initial.pos = 120 := by
  rw [budget, ChessResourceBudget.budget_initial, facing_initial]
  decide

private def e4 : Move := ⟨(4,1),(4,3),none⟩
private def a6 : Move := ⟨(0,6),(0,5),none⟩
private def e5 : Move := ⟨(4,3),(4,4),none⟩
private def d5 : Move := ⟨(3,6),(3,4),none⟩
private def exd6 : Move := ⟨(4,4),(3,5),none⟩
private def afterE4 := play initial.pos e4
private def afterA6 := play afterE4 a6
private def afterE5 := play afterA6 e5
private def beforeEp := play afterE5 d5
private def afterEp := play beforeEp exd6

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- Both distinct file charges can occur on one legal en passant capture. -/
theorem en_passant_two_files :
    Legal initial.pos e4 ∧ Legal afterE4 a6 ∧ Legal afterA6 e5 ∧ Legal afterE5 d5 ∧
    Legal beforeEp exd6 ∧ beforeEp.board exd6.dst = none ∧
    facingCount beforeEp = 8 ∧ facingCount afterEp = 6 ∧
    budget beforeEp = 114 ∧ budget afterEp = 110 := by decide

#print axioms material_le_budget
#print axioms reset_strict
#print axioms en_passant_two_files
end ChessFacingBudget
