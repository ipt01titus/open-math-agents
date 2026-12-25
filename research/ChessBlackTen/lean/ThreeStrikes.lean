import TwoStrikes

/-! Separate the first landing, then add a single capture at the exact
boundary of a policy. Black may choose a table after observing the move. -/
namespace ThreeStrikes
open OMA.S_wp_first_move_advantage_in_chess BlackFour BlackSixth TwoStrikes

theorem maximal : Rule hit Holds := by
  rintro r c g ⟨V,x,step⟩
  obtain ⟨safe,w⟩ := step r c g x
  refine ⟨safe,fun live => ?_⟩
  specialize w live
  by_cases t : g.pos.turn = .black
  · rw [if_pos t] at w ⊢
    rcases w with claim|⟨m,l,y⟩
    · exact .inl claim
    exact .inr ⟨m,l,V,y,step⟩
  rw [if_neg t] at w ⊢
  exact fun pos m l paid => ⟨V,w pos m l paid,step⟩

theorem hits_above {p m} (h : hit p m = 1) : 4 ≤ m.dst.2.val := by
  unfold hit at h
  split at h <;> simp_all

theorem spend_bound (r : Nat) (p : Position) (m : Move) :
    spend r m + hit p m ≤ r ∨ r = 0 := by
  have sm := (charges p m).1
  unfold spend
  split
  · omega
  · rename_i low
    simp [hit,low]

/-- Every legal extra capture must itself be safe. Subsequent
landings may not capture. The bound includes the case r=1. -/
def Exits (V : Table) (k : Nat) :=
  ∀ r g m, V r 0 g → 1 ≤ r → r ≤ k → (∀ o, ¬ Ended g o) →
    g.pos.turn ≠ .black → Legal g.pos m → hit g.pos m = 1 →
    Holds (r-1) 0 (g.next m)

/-- Add one permitted capture for arbitrary remaining landing and capture
budgets. The suffix after that capture has at most R-C-1 landings. -/
theorem one_more (g₀ : Game) (R C : Nat) :
    Holds R (C+1) g₀ ↔ ∃ V, V R C g₀ ∧ Rule hit V ∧ Exits V (R-C) := by
  constructor
  · intro h
    refine ⟨fun r a g => Holds r (a+1) g, h, ?_, ?_⟩
    · intro r a g x
      obtain ⟨safe,w⟩ := maximal _ _ _ x
      refine ⟨safe,fun live => ?_⟩
      specialize w live
      by_cases t : g.pos.turn = .black
      · rw [if_pos t] at w ⊢
        exact w
      rw [if_neg t] at w ⊢
      intro pos m l paid
      rw [show a-hit g.pos m+1 = a+1-hit g.pos m by omega]
      exact w pos m l (by omega)
    · intro r g m x pos _ live t l one
      have w := (maximal _ _ _ x).2 live
      rw [if_neg t] at w
      have y := w pos m l (by omega)
      rw [spend,if_pos (hits_above one),one] at y
      exact y
  rintro ⟨V,root,step,more⟩
  let I : Table := fun r c g => Holds r c g ∨
    ∃ a, c = a+1 ∧ r+C ≤ R+a ∧ V r a g
  refine ⟨I,Or.inr ⟨C,rfl,le_rfl,root⟩,?_⟩
  rintro r c g (x|⟨a,rfl,le,x⟩)
  · obtain ⟨safe,w⟩ := maximal _ _ _ x
    refine ⟨safe,fun live => ?_⟩
    specialize w live
    by_cases t : g.pos.turn = .black
    · rw [if_pos t] at w ⊢
      rcases w with claim|⟨m,l,y⟩
      · exact .inl claim
      exact .inr ⟨m,l,.inl y⟩
    rw [if_neg t] at w ⊢
    exact fun pos m l paid => .inl (w pos m l paid)
  obtain ⟨safe,w⟩ := step r a g x
  refine ⟨safe,fun live => ?_⟩
  specialize w live
  by_cases t : g.pos.turn = .black
  · rw [if_pos t] at w ⊢
    rcases w with claim|⟨m,l,y⟩
    · exact .inl claim
    exact .inr ⟨m,l,.inr ⟨a,rfl,le,y⟩⟩
  rw [if_neg t] at w ⊢
  intro pos m l paid
  by_cases ordinary : hit g.pos m ≤ a
  · have b := spend_bound r g.pos m
    exact .inr ⟨a-hit g.pos m, by omega, by omega, w pos m l ordinary⟩
  have small := (charges g.pos m).1
  have zero : a = 0 := by omega
  subst a
  have one : hit g.pos m = 1 := by omega
  rw [spend,if_pos (hits_above one),one]
  exact .inl (more _ _ _ x pos (by omega) live t l one)

/-- Until White first lands, handle every move below rank 5 in
the same policy. Then the observed game selects a continuation. -/
def Before (Q : Game → Move → Prop) :=
  ∃ S : Game → Prop, S initial ∧ ∀ g, S g →
    (Checkmate g.pos → g.pos.turn ≠ .black) ∧
    ((∀ o, ¬ Ended g o) →
      if g.pos.turn = .black then CanClaimDraw g ∨ ∃ m, Legal g.pos m ∧ S (g.next m)
      else ∀ m, Legal g.pos m →
        if 4 ≤ m.dst.2.val then Q g m else S (g.next m))

def Three := Holds 6 3 initial
def FirstFree := Before (fun g m => Holds 5 2 (g.next m))

theorem entrance :
    Three ↔ Before (fun g m => Holds 5 (3-hit g.pos m) (g.next m)) := by
  constructor
  · intro h
    refine ⟨Holds 6 3,h,?_⟩
    intro g x
    obtain ⟨safe,w⟩ := maximal _ _ _ x
    refine ⟨safe,fun live => ?_⟩
    specialize w live
    by_cases t : g.pos.turn = .black
    · rw [if_pos t] at w ⊢
      exact w
    rw [if_neg t] at w ⊢
    intro m l
    have sm := (charges g.pos m).1
    have y := w (by decide) m l (by omega)
    by_cases high : 4 ≤ m.dst.2.val
    · rw [if_pos high]
      rw [spend,if_pos high] at y
      exact y
    · rw [if_neg high]
      simpa [spend,hit,high] using y
  rintro ⟨S,root,step⟩
  let I : Table := fun r c g => Holds r c g ∨ r = 6 ∧ c = 3 ∧ S g
  refine ⟨I,.inr ⟨rfl,rfl,root⟩,?_⟩
  rintro r c g (x|⟨rfl,rfl,x⟩)
  · obtain ⟨safe,w⟩ := maximal _ _ _ x
    refine ⟨safe,fun live => ?_⟩
    specialize w live
    by_cases t : g.pos.turn = .black
    · rw [if_pos t] at w ⊢
      rcases w with claim|⟨m,l,y⟩
      · exact .inl claim
      exact .inr ⟨m,l,.inl y⟩
    rw [if_neg t] at w ⊢
    exact fun pos m l paid => .inl (w pos m l paid)
  obtain ⟨safe,w⟩ := step g x
  refine ⟨safe,fun live => ?_⟩
  specialize w live
  by_cases t : g.pos.turn = .black
  · rw [if_pos t] at w ⊢
    rcases w with claim|⟨m,l,y⟩
    · exact .inl claim
    exact .inr ⟨m,l,.inr ⟨rfl,rfl,y⟩⟩
  rw [if_neg t] at w ⊢
  intro _ m l _
  specialize w m l
  by_cases high : 4 ≤ m.dst.2.val
  · rw [if_pos high] at w
    rw [spend,if_pos high]
    exact .inl w
  rw [if_neg high] at w
  exact .inr ⟨by simp [spend,high],by simp [hit,high],w⟩

theorem exact_three :
    Three ↔ Before (fun g m => if hit g.pos m = 1 then Holds 5 2 (g.next m)
      else ∃ V, V 5 2 (g.next m) ∧ Rule hit V ∧ Exits V 3) := by
  rw [entrance]
  apply iff_of_eq
  congr 1
  funext g m
  have sm := (charges g.pos m).1
  by_cases h : hit g.pos m = 1
  · simp [h]
  · have z : hit g.pos m = 0 := by omega
    simp only [z, Nat.reduceEqDiff, if_false, Nat.sub_zero]
    exact propext (one_more (g.next m) 5 2)

theorem downward {r c k : Nat} {g₀ : Game} (le : k ≤ c) (x : Holds r c g₀) :
    Holds r k g₀ := by
  let I : Table := fun n a g => ∃ b, a ≤ b ∧ Holds n b g
  refine ⟨I, ⟨c,le,x⟩, ?_⟩
  rintro n a g ⟨b,h,y⟩
  obtain ⟨safe,w⟩ := maximal _ _ _ y
  refine ⟨safe,fun live => ?_⟩
  specialize w live
  by_cases t : g.pos.turn = .black
  · rw [if_pos t] at w ⊢
    rcases w with claim|⟨m,l,z⟩
    · exact .inl claim
    exact .inr ⟨m,l,b,h,z⟩
  rw [if_neg t] at w ⊢
  intro pos m l paid
  exact ⟨_,Nat.sub_le_sub_right h _,w pos m l (paid.trans h)⟩

theorem before_mono {A B : Game → Move → Prop}
    (f : ∀ g m, A g m → B g m) (a : Before A) : Before B := by
  obtain ⟨S,root,step⟩ := a
  refine ⟨S,root,?_⟩
  intro g x
  obtain ⟨safe,w⟩ := step g x
  refine ⟨safe,fun live => ?_⟩
  specialize w live
  by_cases t : g.pos.turn = .black
  · rw [if_pos t] at w ⊢
    exact w
  rw [if_neg t] at w ⊢
  intro m l
  specialize w m l
  by_cases high : 4 ≤ m.dst.2.val
  · rw [if_pos high] at w ⊢
    exact f g m w
  rw [if_neg high] at w ⊢
  exact w

theorem first_free_of_three (h : Three) : FirstFree := by
  apply before_mono _ (entrance.mp h)
  intro g m q
  have sm := (charges g.pos m).1
  exact downward (by omega) q

/-- An eligible first landing gets two more hits whether or not
it captured. For the other first moves charge any first capture. -/
def Selected (eligible : Game → Move → Prop) [∀ g m, Decidable (eligible g m)] :=
  Before (fun g m => Holds 5 (if eligible g m then 2 else 2-hit g.pos m) (g.next m))

theorem selected_of_free {eligible : Game → Move → Prop}
    [∀ g m, Decidable (eligible g m)] (h : FirstFree) : Selected eligible := by
  apply before_mono _ h
  intro g m q
  apply downward _ q
  split <;> omega

/-- Forgetting the exemption gives the ordinary two-capture rule. -/
theorem first_free_two (h : FirstFree) : Two := by
  obtain ⟨S,root,step⟩ := h
  let I : Table := fun r c g => Holds r c g ∨ r = 6 ∧ c = 2 ∧ S g
  refine ⟨I,.inr ⟨rfl,rfl,root⟩,?_⟩
  rintro r c g (x|⟨rfl,rfl,x⟩)
  · obtain ⟨safe,w⟩ := maximal _ _ _ x
    refine ⟨safe,fun live => ?_⟩
    specialize w live
    by_cases t : g.pos.turn = .black
    · rw [if_pos t] at w ⊢
      rcases w with claim|⟨m,l,y⟩
      · exact .inl claim
      exact .inr ⟨m,l,.inl y⟩
    rw [if_neg t] at w ⊢
    exact fun pos m l paid => .inl (w pos m l paid)
  obtain ⟨safe,w⟩ := step g x
  refine ⟨safe,fun live => ?_⟩
  specialize w live
  by_cases t : g.pos.turn = .black
  · rw [if_pos t] at w ⊢
    rcases w with claim|⟨m,l,y⟩
    · exact .inl claim
    exact .inr ⟨m,l,.inr ⟨rfl,rfl,y⟩⟩
  rw [if_neg t] at w ⊢
  intro _ m l _
  specialize w m l
  by_cases high : 4 ≤ m.dst.2.val
  · rw [if_pos high] at w
    rw [spend,if_pos high]
    exact .inl (downward (Nat.sub_le _ _) w)
  rw [if_neg high] at w
  exact .inr ⟨by simp [spend,high],by simp [hit,high],w⟩

#print axioms first_free_of_three
#print axioms first_free_two
#print axioms selected_of_free
#print axioms maximal
#print axioms spend_bound
#print axioms one_more
#print axioms entrance
#print axioms exact_three
end ThreeStrikes
