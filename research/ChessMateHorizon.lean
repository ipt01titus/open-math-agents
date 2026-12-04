import ChessCheckingMate

/-! A White win by checkmate with an explicit worst-case number of plies.
Premature forced draws and Black's optional draw claims are excluded along
the entire strategy, including claims announced with an intended move. -/
namespace ChessMateHorizon
open OMA.S_wp_first_move_advantage_in_chess ChessCheckingMate

inductive Within : Nat → Game → Prop where
  | mate {g n} : g.pos.turn = .black → Checkmate g.pos → Within n g
  | own {g n} (m : Move) : (∀ o, ¬ Ended g o) → g.pos.turn = .white → Legal g.pos m →
      Within n (g.next m) → Within (n+1) g
  | reply {g n} : (∀ o, ¬ Ended g o) → g.pos.turn = .black → ¬ CanClaimDraw g →
      (∀ m, Legal g.pos m → Within n (g.next m)) → Within (n+1) g

theorem Within.wins {g n} (h : Within n g) : Wins g := by
  induction h with
  | mate turn endMate => exact mate_end turn endMate
  | own m live turn legal _ ih => exact .move m live turn legal ih
  | reply live turn nc _ ih => exact .reply live (by simp [turn]) (fun c => (nc c).elim) ih

/-- A forced White checkmate excludes every Black strategy that promises to avoid loss. -/
theorem Within.excludes_black {g n} (h : Within n g) :
    ¬ Guarantees .black (fun o => o ≠ .whiteWins) g := by
  induction h with
  | @mate g n turn mate =>
    have ended : Ended g .whiteWins := .inl ⟨mate,by simp [turn,Color.other,winOf]⟩
    intro b
    cases b with
    | ended he good =>
      rcases he with ⟨_,rfl⟩ | ⟨nm,_⟩
      · exact good (by simp [turn,Color.other,winOf])
      · exact nm mate
    | claim live _ _ _ => exact live _ ended
    | move _ live _ _ _ => exact live _ ended
    | reply live _ _ _ => exact live _ ended
  | own m live turn legal _ ih =>
    intro b
    cases b with
    | ended he _ => exact live _ he
    | claim _ bt _ _ => simp [turn] at bt
    | move _ _ bt _ _ => simp [turn] at bt
    | reply _ _ _ all => exact ih (all m legal)
  | reply live turn nc _ ih =>
    intro b
    cases b with
    | ended he _ => exact live _ he
    | claim _ _ claim _ => exact nc claim
    | move m _ _ legal child => exact ih m legal child
    | reply _ bt _ _ => exact bt turn

theorem own {g : Game} {n} {m : Move} (turn : g.pos.turn = .white) (hm : Legal g.pos m)
    (can : CanMate g.pos) (u : unique g) (e : g.clock < 99) (next : Within n (g.next m)) :
    Within (n+1) g := .own m (live hm can u e) turn hm next

theorem reply {g : Game} {n} {m : Move} (turn : g.pos.turn = .black) (hm : Legal g.pos m)
    (can : CanMate g.pos) (u : unique g) (e : g.clock < 99)
    (next : ∀ a, Legal g.pos a → Within n (g.next a)) : Within (n+1) g :=
  .reply (live hm can u e) turn (no_claim u e) next

#print axioms Within.wins
#print axioms Within.excludes_black
end ChessMateHorizon
