import ChessTradeBridge
import ChessTradeSix0
import ChessTradeSix1
import ChessTradeSix2

namespace ChessTrade
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions ChessSparseCandidates
open ChessRestart ChessCheckingMate ChessFiniteFrontier ChessBoundedSearch ChessGenevaCover
set_option maxHeartbeats 100000000
set_option maxRecDepth 24000
theorem listed : rows.all testRow = true := by
  simp only [rows,List.all_cons,Bool.and_eq_true,List.all_nil,and_true]
  exact ⟨testr0,testr1,testr2,testr3,testr4,testr5,testr6,testr7,testr8,testr9,testr10,testr11,testr12,testr13,testr14,testr15,testr16,testr17,testr18,testr19,testr20,testr21,testr22,testr23,testr24,testr25,testr26⟩
private theorem deadAfter {g : Game} {m : Move} (l : Legal g.pos m) (d : Dead g.pos) :
    Safe .black (g.next m) := by
  have nd : Dead (g.next m).pos := fun c => d (step_mate l rfl c)
  have noMate : ¬ Checkmate (g.next m).pos := fun c => nd ⟨_,.refl,c⟩
  exact .ended (.inr ⟨noMate,rfl,.inr (.inl nd)⟩) (draw_ok .black)

private theorem chooseBlack {g : Game} {z : Move} (t : g.pos.turn = .black)
    (l : Legal g.pos z) (u : unique g) (early : g.clock < 99)
    (h : Safe .black g) : ∃ b, Legal g.pos b ∧ Safe .black (g.next b) := by
  by_cases can : CanMate g.pos
  · have running := ChessCheckingMate.live l can u early
    cases h with
    | ended e _ => exact (running _ e).elim
    | claim _ _ cl _ => exact (no_claim u early cl).elim
    | move m _ _ legal child => exact ⟨m,legal,child⟩
    | reply _ eq _ _ => exact (eq t).elim
  · exact ⟨z,l,deadAfter l can⟩


theorem unrestricted :
    Safe .black trade ↔ ∃ b ∈ captures, Safe .black (trade.next b) := by
  constructor
  · intro h
    have l : Legal trade.pos ⟨(6,7),(4,6),none⟩ := (recaptures _).mpr (by decide +kernel)
    obtain ⟨b,lb,s⟩ := chooseBlack rfl l (by decide +kernel) (by decide +kernel) h
    exact ⟨b,(recaptures _).mp lb,s⟩
  · rintro ⟨b,hb,s⟩
    exact ChessPawnRepairs.pick rfl ((recaptures _).mpr hb) s

/-- A single full-game table would give Black all three choices. -/
theorem full (h : ∀ r ∈ rows, Need Fresh r) (b : Move) (l : Legal trade.pos b) :
    Safe .black (trade.next b) :=
  allThree fullStep fullLift listed start h b l

theorem throughTwelve (h : ∀ r ∈ rows, Need Exclusion r) (b : Move) (l : Legal trade.pos b) :
    Held .black 16 (trade.next b) :=
  allThree shortStep shortLift listed start h b l

theorem whiteWinRequiresFailure (h : Wins trade) :
    ∃ r ∈ rows, ¬ Need Fresh r := by
  by_contra! all
  have l : Legal trade.pos ⟨(6,7),(4,6),none⟩ := (recaptures _).mpr (by decide +kernel)
  exact (ChessOutcomeDuality.win_iff (c := .black)).mp h
    (ChessPawnRepairs.pick rfl l (full all _ l))

theorem twoExceptions (r : Row) (hr : r ∈ rows) (x : Move) (lx : Legal r.aux x) :
    special r.white x = true ↔ ¬ ∃ m, Legal (play r.aux x) m ∧ m.src = (4,7) := by
  have ok := List.all_eq_true.mp listed _ hr
  have f := (allLegal_spec ..).mp (Bool.and_eq_true_iff.mp ok).2 _ lx
  unfold six at f
  by_cases h : special r.white x = true
  · rw [if_pos h] at f
    have notKing := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp f).1).2
    refine ⟨fun _ => ?_,fun _ => h⟩
    rintro ⟨m,l,e⟩
    exact (of_decide_eq_true ((allLegal_spec ..).mp notKing m l)) e
  · rw [if_neg h] at f
    exact ⟨fun e => (h e).elim,fun no => (no ⟨kd,of_decide_eq_true f,rfl⟩).elim⟩

#print axioms listed
#print axioms unrestricted
#print axioms full
#print axioms throughTwelve
#print axioms whiteWinRequiresFailure
#print axioms twoExceptions
end ChessTrade
