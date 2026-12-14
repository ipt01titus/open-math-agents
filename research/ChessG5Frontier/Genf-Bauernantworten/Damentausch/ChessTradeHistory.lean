import ChessHistorySignature

/-! The earlier positions need not be identical. A sufficient condition is
that neither game has a duplicate earlier board with the same side to move. -/
namespace ChessTradeHistory
open OMA.S_wp_first_move_advantage_in_chess ChessHistorySignature
open ChessReachableHistory ChessExecutable ChessRestart

def tag (p : Position) := (squares.map p.board,p.turn)
def Simple (g : Game) := (g.earlier.map tag).Nodup

private theorem tag_eq {p q : Position} (h : Same p q) : tag p = tag q := by
  simp [tag,h.1,h.2.1]

private theorem visits_le_one {xs : List Position} (distinct : (xs.map tag).Nodup) (p : Position) :
    visits p xs ≤ 1 := by
  classical
  unfold visits
  let ys := xs.filter (fun q => @decide (Same p q) (Classical.propDecidable _))
  have sub : ys.Sublist xs := List.filter_sublist
  have nodup : (ys.map tag).Nodup := distinct.sublist (sub.map tag)
  have same : ∀ q ∈ ys, tag q = tag p := fun q h => (tag_eq (@of_decide_eq_true (Same p q) (Classical.propDecidable _) (List.mem_filter.mp h).2)).symm
  change ys.length ≤ 1
  cases e : ys with
  | nil => simp
  | cons a t =>
    cases t with
    | nil => simp
    | cons b rest =>
      have ab : tag a = tag b := (same a (by simp [e])).trans (same b (by simp [e])).symm
      rw [e] at nodup
      simp [ab] at nodup

theorem noTwice {g : Game} (s : Simple g) (p : Position) : ¬ twice g p :=
  Nat.not_le_of_gt (Nat.lt_succ_of_le (visits_le_one s p))

theorem noFive {g : Game} (s : Simple g) : ¬ Repeated 5 g := by
  intro h
  have lim := visits_le_one s g.pos
  rw [repeated_count,visits_cons] at h
  split at h <;> omega

theorem common {g h : Game} (gp : PlayedPast g) (hp : PlayedPast h)
    (a : Simple g) (b : Simple h) (board : g.pos = h.pos) (clock : g.clock = h.clock)
    (c : Color) : Safe c g ↔ Safe c h := by
  have same : Same g.pos h.pos := by
    rw [board]
    exact ⟨rfl,rfl,rfl,rfl,fun _ => Iff.rfl⟩
  exact equivalent gp hp same clock (fun p => iff_of_false (noTwice a p) (noTwice b p))
    (iff_of_false (noFive a) (noFive b)) c

#print axioms common
end ChessTradeHistory
