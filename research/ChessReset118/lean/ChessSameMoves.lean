import ChessHistorySearch

/-! The position equivalence used for repetition has identical legal moves.
Ineffective en-passant metadata is erased after the next move in either state. -/
namespace ChessSameMoves
open OMA.S_wp_first_move_advantage_in_chess

private theorem replace_eq {p q : Position} (h : Same p q) :
    {p with enPassant := q.enPassant} = q := by
  obtain ⟨board,turn,short,long,_⟩ := h
  cases p; cases q; congr

private theorem symmetric {p q : Position} (h : Same p q) : Same q p :=
  ⟨h.1.symm,h.2.1.symm,h.2.2.1.symm,h.2.2.2.1.symm,fun s => (h.2.2.2.2 s).symm⟩

/-- The rules compute the successor from the board, mover and castling rights.
The old en-passant field affects legality but never the computed successor. -/
theorem play_eq {p q : Position} (h : Same p q) (m : Move) : play p m = play q m := by
  calc play p m = play {p with enPassant := q.enPassant} m := rfl
       _ = play q m := congrArg (fun r => play r m) (replace_eq h)

private theorem legal_forward {p q : Position} (h : Same p q) {m : Move} (hm : Legal p m) :
    Legal q m := by
  have transfer (marker : p.enPassant = some m.dst)
      (pawn : p.board m.src = some ⟨p.turn,.pawn⟩) : q.enPassant = some m.dst :=
    ((h.2.2.2.2 m.dst).mp ⟨marker,m,hm,rfl,pawn⟩).1
  rw [← replace_eq h]
  refine ⟨?_,hm.2⟩
  obtain ⟨pc,src,col,dst,how⟩ := hm.1
  refine ⟨pc,src,col,dst,?_⟩
  by_cases k : pc.kind = .pawn
  · rw [if_pos k] at how ⊢
    obtain ⟨step,promotion⟩ := how
    refine ⟨?_,promotion⟩
    rcases step with straight | double | ⟨diagonal,capture | marker⟩
    · exact .inl straight
    · exact .inr (.inl double)
    · exact .inr (.inr ⟨diagonal,.inl capture⟩)
    · have piece : pc = ⟨p.turn,.pawn⟩ := by cases pc; congr
      exact .inr (.inr ⟨diagonal,.inr (transfer marker (piece ▸ src))⟩)
  · rw [if_neg k] at how ⊢
    exact how

/-- Repetition-equivalent boards have indistinguishable future moves, including
en-passant captures that would expose the mover's king. -/
theorem moves {p q : Position} (h : Same p q) (m : Move) :
    (Legal p m ↔ Legal q m) ∧ play p m = play q m :=
  ⟨⟨legal_forward h,legal_forward (symmetric h)⟩,play_eq h m⟩

#print axioms play_eq
#print axioms moves
end ChessSameMoves

