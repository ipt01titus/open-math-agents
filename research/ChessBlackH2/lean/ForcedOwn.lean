import OwnCaptures

/-!
The last three plies of ForcedRecapture.pgn. Local result for any live
history at the indicated check with no available claim and no automatic
termination on recapture. The PGN prefixes were tested separately in
python-chess. Their reachability is not used as a Lean hypothesis.
-/
namespace OwnCaptures.Forced
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions ChessExecutable
open FirstCapture ChessBoundedSearch

def coordinate (d : Color) (s : Square) : Square :=
  (s.1, if d = .black then s.2 else 7-s.2)

/-- After Qg8+ or, with the colours exchanged, ...Q g1+. -/
def position (d : Color) : Position where
  turn := d
  castleShort := fun _ => false
  castleLong := fun _ => false
  enPassant := none
  board := fun sq =>
    let s := coordinate d sq
    if s = (7,7) then some ⟨d,.king⟩
    else if s = (0,7) ∨ s = (5,7) then some ⟨d,.rook⟩
    else if s = (1,7) then some ⟨d,.knight⟩
    else if s = (2,7) ∨ s = (4,6) then some ⟨d,.bishop⟩
    else if s = (1,6) ∨ s = (6,6) ∨ s = (7,6) ∨ s = (0,5) ∨ s = (3,5) ∨
        s = (5,4) ∨ s = (2,2) then some ⟨d,.pawn⟩
    else if s = (3,2) then some ⟨d.other,.king⟩
    else if s = (6,7) then some ⟨d.other,.queen⟩
    else if s = (7,5) then some ⟨d.other,.knight⟩
    else none

def takeQueen (d : Color) : Move := ⟨coordinate d (5,7),coordinate d (6,7),none⟩
def knightMate (d : Color) : Move := ⟨coordinate d (7,5),coordinate d (5,6),none⟩

def Test (d : Color) (p : Position) : Prop :=
  p.turn = d ∧ InCheck p.board d ∧ Legal p (takeQueen d) ∧ capture p (takeQueen d) ∧
  (∀ m, Legal p m → m.src = (takeQueen d).src ∧ m.dst = (takeQueen d).dst ∧
    m.promotion = (takeQueen d).promotion) ∧
  Legal (play p (takeQueen d)) (knightMate d) ∧
  Checkmate (play (play p (takeQueen d)) (knightMate d))

instance (d : Color) (p : Position) : Decidable (Test d p) := by
  unfold Test
  infer_instance

set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

theorem checked (d : Color) : Test d (position d) := by
  cases d <;> decide +kernel

theorem forced (d : Color) (g : Game) (p : g.pos = position d)
    (live : ∀ o, ¬ Ended g o) (noClaim : ¬ CanClaimDraw g)
    (after : ∀ o, ¬ Ended (g.next (takeQueen d)) o) :
    phases d 1 g ∧ ¬ phases d 2 g ∧
    Guarantees d.other (fun o => o = winOf d.other) g ∧ ¬ Guarantees d (nonloss d) g := by
  have t : Test d g.pos := p.symm ▸ checked d
  obtain ⟨turn,_,l,cap,only,r,mate⟩ := t
  have unique (m : Move) (lm : Legal g.pos m) : m = takeQueen d := by
    obtain ⟨a,b,c⟩ := only m lm
    cases m
    simp only at a b c
    rw [a,b,c]
  let g' := g.next (takeQueen d)
  let g'' := g'.next (knightMate d)
  have nextTurn : g'.pos.turn = d.other := congrArg Color.other turn
  have last : g''.pos.turn = d := (congrArg Color.other nextTurn).trans (opp2 d)
  have bad : ¬ phases d 1 g'' := by
    rw [phases]
    intro h
    have e : Ended g'' (winOf g''.pos.turn.other) := .inl ⟨mate,rfl⟩
    cases h with
    | ended ended safe =>
      rcases ended with ⟨_,rfl⟩|⟨nm,_⟩
      · exact safe (by rw [last])
      · exact nm mate
    | claim a _ _ => exact a _ e
    | move _ a _ _ _ _ => exact a _ e
    | reply a _ _ => exact a _ e
  have bad' : ¬ phases d 1 g' := by
    rw [phases]
    intro h
    cases h with
    | ended ended _ => exact after _ ended
    | claim _ w _ => exact opp d (nextTurn.symm.trans w)
    | move _ _ w _ _ _ => exact opp d (nextTurn.symm.trans w)
    | reply _ _ all => exact bad (all _ r)
  have fails : ¬ phases d 2 g := by
    rw [phases]
    intro h
    cases h with
    | ended e _ => exact live _ e
    | claim _ _ how => exact noClaim how
    | move m _ _ lm onCap _ =>
      rw [unique _ lm] at onCap
      exact bad' (onCap cap)
    | reply _ w _ => exact w turn
  refine ⟨?_,fails,?_,fun h => fails (OwnCaptures.necessary d 2 g h)⟩
  · rw [phases]
    exact .move _ live turn l (fun _ => trivial) (fun nc => (nc cap).elim)
  · apply Guarantees.reply live (fun t => opp d (t.symm.trans turn)) (fun h => (noClaim h).elim)
    intro m lm
    rw [unique m lm]
    apply Guarantees.move (knightMate d) after nextTurn r
    exact .ended (.inl ⟨mate,rfl⟩) (by change winOf g''.pos.turn.other = _; rw [last])

#print axioms forced
end OwnCaptures.Forced
