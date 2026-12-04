import ChessHistorySearch

/-! A legal pawn can move at most its distance to its promotion rank.
Combining this distance with remaining material bounds future clock resets. -/

namespace ChessResourceBudget
open OMA.S_wp_first_move_advantage_in_chess ChessPawnHistory ChessCaptureHistory
open Finset

def distance (c : Color) (s : Square) : ℤ := 7 - advance c s

private theorem distance_nonnegative (c : Color) (s : Square) : 0 ≤ distance c s := by
  have := s.2.isLt
  cases c <;> dsimp [distance, advance, rankOf] <;> omega

private theorem pawn_advances {p : Position} {m : Move} (hm : PawnMove p m) :
    advance p.turn m.src < advance p.turn m.dst := by
  rcases hm.1 with h | h | h
  · have := h.2.1
    cases t : p.turn <;> simp [advance, t, forward] at * <;> omega
  · have := h.2.2.1
    cases t : p.turn <;> simp [advance, t, forward] at * <;> omega
  · have := h.1.2
    cases t : p.turn <;> simp [advance, t, forward] at * <;> omega

def squareDistance (c : Color) (p : Position) (s : Square) : ℤ :=
  if p.board s = some ⟨c,.pawn⟩ then distance c s else 0

def pawnMoves (c : Color) (p : Position) : ℤ := ∑ s, squareDistance c p s

theorem square_nonnegative (c : Color) (p : Position) (s : Square) : 0 ≤ squareDistance c p s := by
  unfold squareDistance
  split <;> first | exact distance_nonnegative _ _ | rfl

private theorem pairSum (f : Square → ℤ) {s d : Square} (hd : s ≠ d) :
    (∑ x, f x) = (∑ x ∈ (univ.erase s).erase d, f x) + f d + f s := by
  rw [((univ.erase s).sum_erase_add f (mem_erase.mpr ⟨hd.symm, mem_univ _⟩)),
      univ.sum_erase_add f (mem_univ _)]

private theorem outside {p : Position} {m : Move} {c : Color} (hm : Legal p m)
    (s : Square) (sd : s ≠ m.dst) : squareDistance c (play p m) s ≤ squareDistance c p s := by
  by_cases hp : (play p m).board s = some ⟨c,.pawn⟩
  · rcases pawn_trace hm hp with ⟨_, old⟩ | ⟨eq, _⟩
    · simp [squareDistance, hp, old]
    · exact (sd eq).elim
  · simpa [squareDistance, hp] using square_nonnegative c p s

theorem pawn_moves_strict {p : Position} {m : Move} {c : Color}
    (hm : Legal p m) (src : p.board m.src = some ⟨c,.pawn⟩) :
    pawnMoves c (play p m) < pawnMoves c p := by
  obtain ⟨pc, hs, turn, dst, how⟩ := hm.1
  rw [src] at hs
  cases hs
  change c = p.turn at turn
  have pm : PawnMove p m := by simpa using how
  have adv := pawn_advances pm
  rw [← turn] at adv
  have sep : m.src ≠ m.dst := fun e => dst _ (e ▸ src) turn
  have srcgone : (play p m).board m.src ≠ some ⟨c,.pawn⟩ := by
    intro hp
    rcases pawn_trace hm hp with ⟨bad,_⟩ | ⟨bad,_⟩
    · exact bad rfl
    · exact sep bad
  have impossible : p.board m.dst ≠ some ⟨c,.pawn⟩ := fun old => dst _ old turn
  have ss : 0 < distance c m.src := by
    have := distance_nonnegative c m.dst
    unfold distance at *
    omega
  have pair : squareDistance c (play p m) m.dst + squareDistance c (play p m) m.src <
      squareDistance c p m.dst + squareDistance c p m.src := by
    by_cases h : (play p m).board m.dst = some ⟨c,.pawn⟩
    · simp only [squareDistance, h, srcgone, impossible, src, if_false, if_true, distance]
      omega
    · simp only [squareDistance, h, srcgone, impossible, src, if_false, if_true]
      omega
  have rest : (∑ s ∈ (univ.erase m.src).erase m.dst, squareDistance c (play p m) s) ≤
      ∑ s ∈ (univ.erase m.src).erase m.dst, squareDistance c p s :=
    sum_le_sum (fun s hs => outside hm s (mem_erase.mp hs).1)
  unfold pawnMoves
  rw [pairSum _ sep, pairSum (squareDistance c p) sep]
  omega

theorem pawn_moves_le {p : Position} {m : Move} (hm : Legal p m) (c : Color) :
    pawnMoves c (play p m) ≤ pawnMoves c p := by
  by_cases src : p.board m.src = some ⟨c,.pawn⟩
  · exact (pawn_moves_strict hm src).le
  apply sum_le_sum
  intro s _
  by_cases h : (play p m).board s = some ⟨c,.pawn⟩
  · rcases pawn_trace hm h with ⟨_,old⟩ | ⟨_,bad,_⟩
    · simp [squareDistance, h, old]
    · exact (src bad).elim
  · simpa [squareDistance, h] using square_nonnegative c p s

/-- Each pawn move or capture spends at least one unit of this budget. -/
def budget (p : Position) : ℤ := pawnMoves .white p + pawnMoves .black p + material p.board

theorem material_le_budget (p : Position) : material p.board ≤ budget p := by
  have a : 0 ≤ pawnMoves .white p := sum_nonneg (fun s _ => square_nonnegative .white p s)
  have b : 0 ≤ pawnMoves .black p := sum_nonneg (fun s _ => square_nonnegative .black p s)
  unfold budget
  omega

theorem budget_nonnegative (p : Position) : 0 ≤ budget p :=
  le_trans (sum_nonneg (fun s _ => occ_nonnegative (p.board s))) (material_le_budget p)

theorem budget_le {p : Position} {m : Move} (hm : Legal p m) :
    budget (play p m) ≤ budget p := by
  have w := pawn_moves_le hm .white
  have b := pawn_moves_le hm .black
  have d := material_move hm
  have e := occ_nonnegative (p.board m.dst)
  unfold budget
  omega

theorem reset_strict {p : Position} {m : Move} (hm : Legal p m)
    (reset : p.board m.src = some ⟨p.turn,.pawn⟩ ∨ p.board m.dst ≠ none) :
    budget (play p m) < budget p := by
  have w := pawn_moves_le hm .white
  have b := pawn_moves_le hm .black
  have d := material_move hm
  have e := occ_nonnegative (p.board m.dst)
  unfold budget
  rcases reset with pawn | capt
  · have s := pawn_moves_strict hm pawn
    cases t : p.turn <;> rw [t] at s <;> omega
  · rw [occ_pos capt] at d
    omega

theorem opening_resources :
    pawnMoves .white initial.pos = 48 ∧ pawnMoves .black initial.pos = 48 ∧
    material initial.pos.board = 32 := by decide

theorem budget_initial : budget initial.pos = 128 := by decide

#print axioms budget_initial
#print axioms budget_le
#print axioms reset_strict
end ChessResourceBudget
