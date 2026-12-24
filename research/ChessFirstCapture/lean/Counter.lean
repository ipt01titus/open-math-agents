import Model

/-! Local replies to an adversary on one of seven critical squares.
The replies work even when the arrival did not give check. Credit: @ipt01titus. -/
namespace FirstCapture
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions

private def rescuer (d : Color) (s : Square) : Square × Kind :=
  if s.2 = passedRank d then
    ((if s.1 = 3 then 2 else 6, pawnRank d), .pawn)
  else if s.1 = 5 then ((7, passedRank d), .knight)
  else if s.1 = 6 then ((5, homeRank d), .bishop)
  else ((3, homeRank d), .queen)

private def suitable (d : Color) (s a : Square) (k : Kind) :=
  post d a k ∧ a ≠ s ∧ k ≠ .king ∧
  (∀ f : Fin 8, 3 ≤ f.val → f.val ≤ 5 → (f,pawnRank d) ≠ a) ∧
  Reaches (fun _ => some ⟨d,.king⟩) ⟨d,k⟩ a s ∧ s.2 ≠ lastRank d

private instance decSuitable (d : Color) (s a : Square) (k : Kind) :
    Decidable (suitable d s a k) := by
  unfold suitable post
  infer_instance

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8192 in
private theorem table (d : Color) : ∀ s, critical d s →
    suitable d s (rescuer d s).1 (rescuer d s).2 := by
  cases d <;> decide +kernel

-- Empty interstices cannot be needed if the move works even on a full board.
private theorem reachesAny {d : Color} {k : Kind} {a s : Square}
    (h : Reaches (fun _ => some ⟨d,.king⟩) ⟨d,k⟩ a s) (b : Board) :
    Reaches b ⟨d,k⟩ a s := by
  have clear (e : Clear (fun _ => some ⟨d,.king⟩) a s) : Clear b a s := by
    intro x hx
    cases e x hx
  cases k
  · exact h
  · exact ⟨h.1,clear h.2⟩
  · exact ⟨h.1,clear h.2⟩
  · exact ⟨h.1,clear h.2⟩
  · exact h
  · exact h

theorem counter {d : Color} {p : Position} {s : Square} (t : p.turn = d)
    (king : lone d p.board) (back : knightOnly d p.board)
    (guards : ∀ a k, post d a k → a ≠ s → p.board a = some ⟨d,k⟩)
    (zone : ∀ a pc, p.board a = some pc → pc.color = d.other → critical d a → a = s)
    (crit : critical d s) (enemy : ∃ pc, p.board s = some pc ∧ pc.color = d.other) :
    ∃ m, Legal p m ∧ capture p m := by
  have good := table d s crit
  generalize (rescuer d s).1 = a at good
  generalize (rescuer d s).2 = k at good
  obtain ⟨guarded,dist,nk,away,reach,last⟩ := good
  obtain ⟨v,dest,col⟩ := enemy
  have src := guards _ _ guarded dist
  refine ⟨⟨a,s,none⟩,⟨?_,?_⟩,Or.inl ?_⟩
  · refine ⟨⟨d,k⟩,src,t.symm,?_,?_⟩
    · intro q e
      have eq := Option.some.inj (dest.symm.trans e)
      rw [← eq,t,col]
      exact opp d
    · change if k = .pawn then PawnMove p ⟨a,s,none⟩ else _
      split
      · next h =>
        subst k
        refine ⟨Or.inr (Or.inr ⟨?_,Or.inl ⟨v,dest,?_⟩⟩),?_⟩
        · rw [t]; exact reach
        · rw [t]; exact col
        · simp [t,last]
      · exact ⟨rfl,Or.inl (reachesAny reach _)⟩
  · have eq : (play p ⟨a,s,none⟩).board =
        Function.update (Function.update p.board a none) s (some ⟨d,k⟩) := by
      simp [play,src,dest,t,nk]
    rw [eq,t]
    let b := Function.update (Function.update p.board a none) s (some ⟨d,k⟩)
    have old {x : Square} {pc : Piece} (e : b x = some pc) (ne : x ≠ s) :
        p.board x = some pc := by
      unfold b at e
      rw [Function.update_of_ne ne] at e
      by_cases ds : x = a
      · rw [ds,Function.update_self] at e; cases e
      · rwa [Function.update_of_ne ds] at e
    have other {x : Square} {pc : Piece} (e : b x = some pc) (c : pc.color = d.other) :
        x ≠ s := by
      rintro rfl
      have eqp : (⟨d,k⟩ : Piece) = pc := Option.some.inj (by simpa [b] using e)
      rw [← eqp] at c
      exact opp d c.symm
    apply protectedKing d b
    · intro x e
      by_cases xs : x = s
      · simp [b,xs,nk] at e
      exact king x (old e xs)
    · intro x pc e c
      exact back x pc (old e (other e c)) c
    · intro f lo hi
      by_cases xs : (f,pawnRank d) = s
      · simp [b,xs]
      · have pawn := guards (f,pawnRank d) .pawn (Or.inl ⟨rfl,rfl⟩) xs
        simp [b,xs,away f lo hi,pawn]
    · intro x pc e c cr
      have ne := other e c
      exact ne (zone x pc (old e ne) c cr)
  · change p.board s ≠ none
    rw [dest]
    simp

#print axioms counter
end FirstCapture
