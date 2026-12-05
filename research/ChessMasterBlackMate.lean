import ChessBoundedMateDual

namespace ChessMasterBlackMate
open OMA.S_wp_first_move_advantage_in_chess ChessBoundedSearch
inductive BlackWithin : Nat → Game → Prop where
  | mate {g n} : g.pos.turn = .white → Checkmate g.pos → BlackWithin n g
  | own {g n} (m : Move) : (∀ o, ¬ Ended g o) → g.pos.turn = .black → Legal g.pos m →
      BlackWithin n (g.next m) → BlackWithin (n+1) g
  | reply {g n} : (∀ o, ¬ Ended g o) → g.pos.turn = .white → ¬ CanClaimDraw g →
      (∀ m, Legal g.pos m → BlackWithin n (g.next m)) → BlackWithin (n+1) g

theorem BlackWithin.wins {g n} (h : BlackWithin n g) : Guarantees .black (fun o => o = .blackWins) g := by
  induction h with
  | mate turn endMate => exact .ended (.inl ⟨endMate,by simp [turn,Color.other,winOf]⟩) rfl
  | own m live turn legal _ ih => exact .move m live turn legal ih
  | reply live turn nc _ ih => exact .reply live (by simp [turn]) (fun c => (nc c).elim) ih

theorem within {g : Game} (n : Nat) (no : ¬ Held .white (n+1) g) : BlackWithin n g := by
  induction n generalizing g with
  | zero =>
    by_cases mat : Checkmate g.pos
    · by_cases turn : g.pos.turn = .white
      · exact .mate turn mat
      · exact (no (necessary _ _ (.ended (.inl ⟨mat,rfl⟩) (by cases h : g.pos.turn <;> simp_all [nonloss,Color.other,winOf])))).elim
    · exfalso
      apply no
      refine ⟨fun m => (mat m).elim,fun active => ?_⟩
      split
      · have someMove : ∃ m, Legal g.pos m := by
          by_contra none
          by_cases checked : InCheck g.pos.board g.pos.turn
          · exact mat ⟨checked,none⟩
          · exact active.2.1 ⟨checked,none⟩
        obtain ⟨m,hm⟩ := someMove
        exact .inr ⟨m,hm,True.intro⟩
      · exact fun _ _ => True.intro
  | succ n ih =>
    by_cases mat : Checkmate g.pos
    · by_cases turn : g.pos.turn = .white
      · exact .mate turn mat
      · exact (no (necessary _ _ (.ended (.inl ⟨mat,rfl⟩) (by cases h : g.pos.turn <;> simp_all [nonloss,Color.other,winOf])))).elim
    have live : ∀ o, ¬ Ended g o := by
      rintro o (⟨m,_⟩ | ⟨nm,rfl,draw⟩)
      · exact mat m
      · exact no (necessary _ _ (.ended (.inr ⟨nm,rfl,draw⟩) (by simp [nonloss,winOf,Color.other])))
    by_cases t : g.pos.turn = .white
    · apply BlackWithin.reply live t
      · intro claim
        exact no (necessary _ _ (.claim live t claim (by simp [nonloss,winOf,Color.other])))
      · intro m hm
        apply ih
        intro tail
        exact no ⟨fun m => (mat m).elim,fun _ => if_pos t ▸ Or.inr ⟨m,hm,tail⟩⟩
    · have breaks : ∃ m, Legal g.pos m ∧ ¬ Held .white (n+1) (g.next m) := by
        by_contra! all
        exact no ⟨fun m => (mat m).elim,fun _ => if_neg t ▸ all⟩
      obtain ⟨m,hm,loses⟩ := breaks
      exact .own m live (by cases h : g.pos.turn <;> simp_all) hm (ih loses)

#print axioms within
end ChessMasterBlackMate
