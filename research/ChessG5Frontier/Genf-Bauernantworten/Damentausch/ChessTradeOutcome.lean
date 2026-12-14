import ChessTradeBoth

namespace ChessTrade
open OMA.S_wp_first_move_advantage_in_chess ChessRestart ChessGenevaCover
open ChessFiniteFrontier ChessBoundedSearch ChessCheckingMate ChessMoveDecisions
set_option maxHeartbeats 40000000
set_option maxRecDepth 20000

private theorem sample : Legal trade.pos ⟨(6,7),(4,6),none⟩ := (recaptures _).mpr (by decide +kernel)

theorem white_iff : Safe .white trade ↔ ∀ b ∈ captures, Safe .white (trade.next b) := by
  constructor
  · intro h b hb
    have lb := (recaptures b).mpr hb
    by_cases can : CanMate trade.pos
    · have running := ChessCheckingMate.live lb can (by decide +kernel) (by decide +kernel)
      cases h with
      | ended e _ => exact (running _ e).elim
      | move _ _ t _ _ => cases t
      | claim _ t _ _ => cases t
      | reply _ _ _ all => exact all b lb
    · have nd : Dead (trade.next b).pos := fun c => can (step_mate lb rfl c)
      have noMate : ¬ Checkmate (trade.next b).pos := fun c => nd ⟨_,.refl,c⟩
      exact .ended (.inr ⟨noMate,rfl,.inr (.inl nd)⟩) (draw_ok .white)
  · exact fun h => ChessPawnRepairs.face (by intro e; cases e) sample
      (fun b l => h _ ((recaptures b).mp l))

theorem draw_iff :
    (Safe .white trade ∧ Safe .black trade) ↔
    ((∀ b ∈ captures, Safe .white (trade.next b)) ∧
      ∃ b ∈ captures, Safe .black (trade.next b)) :=
  and_congr white_iff unrestricted

theorem white_win_iff : Wins trade ↔ ∀ b ∈ captures, Wins (trade.next b) := by
  have eq (g : Game) : Wins g ↔ ¬ Safe .black g := ChessOutcomeDuality.win_iff (c := .black)
  simp only [eq,unrestricted,not_exists,not_and]

def BlackWins (g : Game) := Guarantees .black (fun o => o = .blackWins) g

theorem black_win_iff : BlackWins trade ↔ ∃ b ∈ captures, BlackWins (trade.next b) := by
  have eq (g : Game) : BlackWins g ↔ ¬ Safe .white g := ChessOutcomeDuality.win_iff (c := .white)
  rw [eq, white_iff]
  constructor
  · intro h
    by_contra hn
    apply h
    intro b hb
    by_contra hu
    exact hn ⟨b,hb,(eq _).mpr hu⟩
  · rintro ⟨b,hb,hw⟩ h
    exact (eq _).mp hw (h b hb)

private theorem holdMove {g : Game} {c : Color} {n : Nat} {m : Move}
    (t : g.pos.turn = c) (leg : Legal g.pos m) (h : Held c n (g.next m)) : Held c (n+1) g := by
  refine ⟨fun mat => (mat.2 ⟨m,leg⟩).elim,fun _ => ?_⟩
  rw [if_pos t]; exact .inr ⟨m,leg,h⟩
private theorem holdAll {g : Game} {c : Color} {n : Nat} (t : g.pos.turn ≠ c)
    (h : ∀ m, Legal g.pos m → Held c n (g.next m)) : Held c (n+1) g := by
  refine ⟨fun _ => t,fun _ => ?_⟩
  rw [if_neg t]; exact h

theorem twelveAfterTrade (defence : ∀ r ∈ rows, Need Exclusion r)
    (development : ∀ b, Legal trade.pos b →
      KnightNeed (trade.next b).pos (fun p => ¬ BoardMate .white 14 p)) :
    Held .white 18 trade ∧ Held .black 17 trade :=
  ⟨holdAll (by intro h; cases h) (fun b lb => (bothTwelve defence development b lb).1),
    holdMove rfl sample (bothTwelve defence development _ sample).2⟩

#print axioms draw_iff
#print axioms white_win_iff
#print axioms black_win_iff
#print axioms twelveAfterTrade
end ChessTrade
