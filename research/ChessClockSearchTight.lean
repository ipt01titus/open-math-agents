import ChessClockSearch
import ChessClockRoot
import ChessFacingRoot

/-! The sharper reset budget applies to the clock-only attack. At a defender
node admitting an attack, the board with empty earlier history cannot claim.
At a continuing child the attack itself rules out dead material. -/
namespace ChessClockSearchTight
open OMA.S_wp_first_move_advantage_in_chess ChessClockAttack ChessClockSearch
open ChessKingsPersist ChessClaimHorizon

private def fresh (p : Position) (k : Nat) : Game := ⟨p,k,[]⟩

private theorem too_short {g : Game} (short : (g.pos :: g.earlier).length < 3) : ¬ Repeated 3 g := by
  rintro ⟨l,sub,len,_⟩
  have bound := sub.length_le
  omega

private theorem no_claim {p : Position} {k} (clock : k < 100)
    (early : ∀ m, Legal p m → nextClock p m k < 100) : ¬ CanClaimDraw (fresh p k) := by
  intro claim
  rcases claim with rep | now | ⟨m,hm,rep | later⟩
  · exact too_short (g := fresh p k) (by simp [fresh]) rep
  · exact (Nat.not_le_of_lt clock) now
  · exact too_short (g := (fresh p k).next m) (by simp [fresh,Game.next]) rep
  · exact (Nat.not_le_of_lt (early m hm)) later

def height (c : Color) (p : Position) (k : Nat) :=
  horizon ChessFacingRoot.resources c (fresh p k)

theorem exact_at (c : Color) (p : Position) (k : Nat) (valid : Valid p) :
    Attack c p k ↔ test c (height c p k + 1) p k = true := by
  refine ⟨fun h => complete_with Valid (height c) ?_ valid (by omega) h,sound⟩
  intro b clock m domain hm _ guard child
  have next := next_valid domain hm
  have uncut : ¬ ChessFacingRoot.resources.cutoff (play b m) :=
    fun few => child.canMate (dead_of_material_le_two next few)
  refine ⟨next,?_⟩
  exact decreases ChessFacingRoot.resources (c := c) (g := fresh b clock) domain hm uncut
    (fun turn => no_claim (guard turn).1 (guard turn).2)

theorem initial_exact (c : Color) : Attack c initial.pos 0 ↔
    test c 11801 initial.pos 0 = true := by
  have bound : height c initial.pos 0 = 11800 := ChessFacingRoot.initial_horizon c
  simpa only [bound] using exact_at c initial.pos 0 initial_valid

private theorem negative (b : Bool) : (¬ b = true) ↔ b = false := by cases b <;> decide

theorem root_iff : (type_of% @OMA.S_wp_first_move_advantage_in_chess.main) ↔
    test .white 11801 initial.pos 0 = false ∧ test .black 11801 initial.pos 0 = false := by
  exact ChessClockRoot.exact_root.trans (and_congr
    ((not_congr (initial_exact .white)).trans (negative _))
    ((not_congr (initial_exact .black)).trans (negative _)))

theorem sufficient_draw
    (white : test .white 11801 initial.pos 0 = false) (black : test .black 11801 initial.pos 0 = false) :
    type_of% @OMA.S_wp_first_move_advantage_in_chess.main := root_iff.mpr ⟨white,black⟩

#print axioms exact_at
#print axioms initial_exact
#print axioms root_iff
end ChessClockSearchTight
