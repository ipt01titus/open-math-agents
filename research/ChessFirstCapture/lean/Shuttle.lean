import Model

/-! Legal return moves for the defending knight. Credit: @ipt01titus. -/
namespace FirstCapture
open OMA.S_wp_first_move_advantage_in_chess

private theorem spotDistinct (d : Color) (i : Bool) : spot d i ≠ spot d (!i) := by
  cases d <;> cases i <;> decide

private theorem offPost {d : Color} {s : Square} {k : Kind} (h : post d s k)
    (i : Bool) : s ≠ spot d i := by
  intro e
  subst s
  cases d <;> cases i <;> simp [post,spot,homeRank,passedRank,pawnRank] at h

theorem shuttle {d : Color} {p : Position} {i : Bool} (t : p.turn = d)
    (r : Rest d i p.board) :
    Legal p ⟨spot d i,spot d (!i),none⟩ ∧ Wall d (!i) (play p ⟨spot d i,spot d (!i),none⟩) := by
  let m : Move := ⟨spot d i,spot d (!i),none⟩
  let q := play p m
  have board : q.board =
      Function.update (Function.update p.board (spot d i) none) (spot d (!i))
        (some ⟨d,.knight⟩) := by
    simp [q,m,play,r.knight]
  have arrived : q.board (spot d (!i)) = some ⟨d,.knight⟩ := by
    rw [board,Function.update_self]
  have left : q.board (spot d i) = none := by
    rw [board,Function.update_of_ne (spotDistinct d i),Function.update_self]
  have old (s : Square) (pc : Piece) (eq : q.board s = some pc)
      (ne : pc ≠ ⟨d,.knight⟩) : p.board s = some pc := by
    have ns : s ≠ spot d i := by intro e; rw [e,left] at eq; contradiction
    have nt : s ≠ spot d (!i) := by
      intro e
      rw [e,arrived] at eq
      exact ne (Option.some.inj eq.symm)
    rwa [board,Function.update_of_ne nt,Function.update_of_ne ns] at eq
  have foe (s : Square) (pc : Piece) (eq : q.board s = some pc)
      (hc : pc.color = d.other) : p.board s = some pc := by
    apply old _ _ eq
    intro e
    rw [e] at hc
    exact opp d hc.symm
  have keep : Rest d (!i) q.board := by
    refine ⟨?_,?_,?_,?_,arrived,?_⟩
    · exact fun s eq => r.king s (old _ _ eq (by simp))
    · exact fun s pc eq hc => r.back s pc (foe s pc eq hc) hc
    · intro s k h
      rw [board,Function.update_of_ne (offPost h (!i)),Function.update_of_ne (offPost h i)]
      exact r.guards _ _ h
    · exact fun s pc eq hc => r.zone s pc (foe s pc eq hc) hc
    · rw [Bool.not_not,left]
      intro pc eq
      contradiction
  have jump : KnightJump (spot d i) (spot d (!i)) := by
    unfold KnightJump
    cases d <;> cases i <;> decide
  change Legal p m ∧ Wall d (!i) q
  refine ⟨⟨?_,?_⟩,⟨?_,?_,keep⟩⟩
  · refine ⟨⟨d,.knight⟩,r.knight,t.symm,?_,?_⟩
    · rw [t]
      exact r.vacant
    · exact ⟨rfl,.inl jump⟩
  · change ¬ InCheck q.board p.turn
    rw [t]
    apply protectedKing d q.board keep.king keep.back _ keep.zone
    intro f _ _
    rw [keep.guards _ .pawn (.inl ⟨rfl,rfl⟩)]
    simp
  · exact congrArg Color.other t
  · simp [q,m,play,r.knight]

#print axioms shuttle
end FirstCapture
