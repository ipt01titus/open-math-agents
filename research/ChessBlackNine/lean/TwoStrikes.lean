import Cut

/-! Exact cuts for White landings in ranks 5 to 8. Counters do not
tick on Black's moves. All assertions use the original game history. -/
namespace TwoStrikes
open OMA.S_wp_first_move_advantage_in_chess BlackFour BlackFive BlackSixth

def Rule (cost : Position → Move → Nat) (V : Table) :=
  ∀ r c g, V r c g →
  (Checkmate g.pos → g.pos.turn ≠ .black) ∧
  ((∀ o, ¬ Ended g o) →
    if g.pos.turn = .black then CanClaimDraw g ∨ ∃ m, Legal g.pos m ∧ V r c (g.next m)
    else 0 < r → ∀ m, Legal g.pos m → cost g.pos m ≤ c →
      V (spend r m) (c - cost g.pos m) (g.next m))

def Holds (r c : Nat) (g : Game) := ∃ V, V r c g ∧ Rule hit V
def Two := Holds 6 2 initial

def weight (p : Position) (m : Move) : Nat :=
  if 6 ≤ m.dst.2.val then 2 * hit p m else hit p m

theorem charges (p : Position) (m : Move) :
    hit p m ≤ 1 ∧ hit p m ≤ weight p m ∧ weight p m ≤ 2 * hit p m := by
  have a := (basic 6 p m).2
  unfold weight
  split <;> omega

/-- The chess search charges nothing for a landing capture on file a.
    Dropping this exemption preserves a valid defense. -/
def fileWeight (p : Position) (m : Move) : Nat :=
  if m.dst.1.val = 0 then 0 else weight p m

theorem restrict_weight {V} (v : V 6 2 initial) (p : Rule fileWeight V) :
    ∃ W, W 6 2 initial ∧ Rule weight W := by
  refine ⟨fun r c g => ∃ a, c ≤ a ∧ V r a g,⟨2,le_rfl,v⟩,?_⟩
  rintro r c g ⟨a,le,x⟩
  obtain ⟨safe,w⟩ := p _ _ _ x
  refine ⟨safe,fun live => ?_⟩
  specialize w live
  by_cases t : g.pos.turn = .black
  · rw [if_pos t] at w ⊢
    rcases w with claim|⟨m,l,y⟩
    · exact .inl claim
    exact .inr ⟨m,l,a,le,y⟩
  rw [if_neg t] at w ⊢
  intro pos m l paid
  have cmp : fileWeight g.pos m ≤ weight g.pos m := by
    unfold fileWeight
    split <;> omega
  exact ⟨_,by omega,w pos m l (by omega)⟩

-- Strengthen the weight table by disallowing unreachable budgets.
-- At budget zero one expensive strike or two cheap strikes have
-- occurred. Distinguishing those cases is essential.
inductive Stage where
  | fresh
  | once (high : Bool)
  | twice
deriving DecidableEq

def left : Stage → Nat
 | .fresh => 2
 | .once _ => 1
 | .twice => 0
def coins : Stage → Nat
 | .fresh => 2
 | .once true => 0
 | .once false => 1
 | .twice => 0

def advance (s : Stage) (p : Position) (m : Move) : Stage :=
  if hit p m = 0 then s else
  match s with
    | .fresh => .once (decide (6 ≤ m.dst.2.val))
    | _ => .twice

abbrev Phases := Nat → Stage → Game → Prop
def Prefix (S : Phases) :=
  S 6 .fresh initial ∧
  ∀ r s g, S r s g →
  (Checkmate g.pos → g.pos.turn ≠ .black) ∧
  ((∀ o, ¬ Ended g o) →
    if g.pos.turn = .black then CanClaimDraw g ∨ ∃ m, Legal g.pos m ∧ S r s (g.next m)
    else 0 < r → ∀ m, Legal g.pos m → weight g.pos m ≤ coins s →
      S (spend r m) (advance s g.pos m) (g.next m))

def QuietExits (S : Phases) :=
  ∀ r h g m, S r (.once h) g → 1 ≤ r → r ≤ 5 →
    (∀ o, ¬ Ended g o) → g.pos.turn ≠ .black → Legal g.pos m →
    hit g.pos m = 1 → (h = true ∨ 6 ≤ m.dst.2.val) →
    Holds (r-1) 0 (g.next m)

theorem bookkeeping {s p m} (paid : weight p m ≤ coins s) :
    left (advance s p m) = left s - hit p m ∧
    coins (advance s p m) = coins s - weight p m ∧ hit p m ≤ left s := by
  obtain ⟨a,b,c⟩ := charges p m
  unfold advance
  by_cases z : hit p m = 0
  · rw [if_pos z]
    have w : weight p m = 0 := by omega
    simp [z,w]
  rw [if_neg z]
  have u : hit p m = 1 := by omega
  by_cases t : 6 ≤ m.dst.2.val
  · cases s with
    | once h => cases h <;> simp [coins,weight,u,t] at paid
    | _ => simp [coins,left,weight,u,t] at paid ⊢
  · cases s with
    | once h => cases h <;> simp [coins,left,weight,u,t] at paid ⊢
    | _ => simp [coins,left,weight,u,t] at paid ⊢

theorem lift_weight {V} (v : V 6 2 initial) (p : Rule weight V) :
    ∃ S, Prefix S := by
  refine ⟨fun r s g => V r (coins s) g, v, ?_⟩
  intro r s g x
  obtain ⟨safe,w⟩ := p _ _ _ x
  refine ⟨safe,fun live => ?_⟩
  specialize w live
  by_cases t : g.pos.turn = .black
  · rw [if_pos t] at w ⊢
    exact w
  rw [if_neg t] at w ⊢
  intro pos m l paid
  rw [(bookkeeping paid).2.1]
  exact w pos m l paid

theorem combines {S} (p : Prefix S) (extra : QuietExits S) : Two := by
  let I : Table := fun r c g => Holds r c g ∨
    ∃ s, c = left s ∧ r ≤ 4+c ∧ S r s g
  refine ⟨I,Or.inr ⟨.fresh,rfl,by decide,p.1⟩,?_⟩
  rintro r c g (⟨V,x,closed⟩|⟨s,rfl,le,x⟩)
  · obtain ⟨safe,w⟩ := closed _ _ _ x
    refine ⟨safe,fun live => ?_⟩
    specialize w live
    by_cases t : g.pos.turn = .black
    · rw [if_pos t] at w ⊢
      rcases w with claim|⟨m,l,y⟩
      · exact .inl claim
      exact .inr ⟨m,l,.inl ⟨V,y,closed⟩⟩
    rw [if_neg t] at w ⊢
    exact fun pos m l h => .inl ⟨V,w pos m l h,closed⟩
  obtain ⟨safe,w⟩ := p.2 _ _ _ x
  refine ⟨safe,fun live => ?_⟩
  specialize w live
  by_cases t : g.pos.turn = .black
  · rw [if_pos t] at w ⊢
    rcases w with claim|⟨m,l,y⟩
    · exact .inl claim
    exact .inr ⟨m,l,.inr ⟨s,rfl,le,y⟩⟩
  rw [if_neg t] at w ⊢
  intro pos m l a
  obtain ⟨small,lo,hi⟩ := charges g.pos m
  by_cases good : weight g.pos m ≤ coins s
  · refine .inr ⟨_,(bookkeeping good).1.symm,?_,w pos m l good⟩
    unfold spend
    split
    · omega
    · rename_i low
      simp only [hit,low,false_and,if_false]
      omega
  have one : hit g.pos m = 1 := by omega
  have high : 4 ≤ m.dst.2.val := by
    unfold hit at one
    split at one <;> simp_all
  rw [spend,if_pos high,one]
  cases s with
  | fresh => simp [coins] at good; omega
  | twice => simp [left] at a; omega
  | once h =>
    simp only [left] at le ⊢
    refine .inl (extra r h g m x pos le live t l one ?_)
    cases h
    · right
      by_contra neg
      simp [weight,coins,neg,one] at good
    · exact Or.inl rfl

theorem exact_two : Two ↔ ∃ S, Prefix S ∧ QuietExits S := by
  constructor
  · rintro ⟨V,start,step⟩
    refine ⟨fun r s g => V r (left s) g, ⟨start,?_⟩,?_⟩
    · intro r s g x
      obtain ⟨safe,w⟩ := step _ _ _ x
      refine ⟨safe,fun live => ?_⟩
      specialize w live
      by_cases t : g.pos.turn = .black
      · rw [if_pos t] at w ⊢
        exact w
      rw [if_neg t] at w ⊢
      intro pos m l paid
      rw [(bookkeeping paid).1]
      exact w pos m l (bookkeeping paid).2.2
    · intro r h g m x pos _ live t l one _
      have w := (step _ _ _ x).2 live
      rw [if_neg t] at w
      have high : 4 ≤ m.dst.2.val := by
        unfold hit at one
        split at one <;> simp_all
      have y := w pos m l (by simp [one,left])
      rw [spend,if_pos high,one] at y
      exact ⟨V,y,step⟩
  · rintro ⟨S,p,x⟩
    exact combines p x

/-- Once two captures have been allowed, a third leaves at most three
    more landings. Tail zero still tests for mate. -/
def Third (V : Table) :=
  ∀ r g m, V r 0 g → 1 ≤ r → r ≤ 4 → (∀ o, ¬ Ended g o) →
    g.pos.turn ≠ .black → Legal g.pos m → hit g.pos m = 1 →
    Tail (r-1) (g.next m)

theorem exact_six : Landings 6 ↔ ∃ V, V 6 2 initial ∧ Rule hit V ∧ Third V := by
  constructor
  · rintro ⟨V,start,step⟩
    refine ⟨fun r _ g => V r g, start, ?_, ?_⟩
    · intro r c g x
      obtain ⟨safe,w⟩ := step _ _ x
      refine ⟨safe,fun live => ?_⟩
      specialize w live
      by_cases t : g.pos.turn = .black
      · rw [if_pos t] at w ⊢
        exact w
      rw [if_neg t] at w ⊢
      exact fun pos m l _ => w pos m l
    · intro r g m x pos _ live t l one
      have w := (step _ _ x).2 live
      rw [if_neg t] at w
      have high : 4 ≤ m.dst.2.val := by
        unfold hit at one
        split at one <;> simp_all
      have y := w pos m l
      rw [spend,if_pos high] at y
      exact ⟨V,y,step⟩
  rintro ⟨V,start,step,third⟩
  let I (r : Nat) (g : Game) := Tail r g ∨ ∃ c, r ≤ 4+c ∧ V r c g
  refine ⟨I,Or.inr ⟨2,by decide,start⟩,?_⟩
  rintro r g (⟨W,x,closed⟩|⟨c,le,x⟩)
  · obtain ⟨safe,w⟩ := closed _ _ x
    refine ⟨safe,fun live => ?_⟩
    specialize w live
    by_cases t : g.pos.turn = .black
    · rw [if_pos t] at w ⊢
      rcases w with claim|⟨m,l,y⟩
      · exact .inl claim
      exact .inr ⟨m,l,.inl ⟨W,y,closed⟩⟩
    rw [if_neg t] at w ⊢
    exact fun pos m l => .inl ⟨W,w pos m l,closed⟩
  obtain ⟨safe,w⟩ := step _ _ _ x
  refine ⟨safe,fun live => ?_⟩
  specialize w live
  by_cases t : g.pos.turn = .black
  · rw [if_pos t] at w ⊢
    rcases w with claim|⟨m,l,y⟩
    · exact .inl claim
    exact .inr ⟨m,l,.inr ⟨c,le,y⟩⟩
  rw [if_neg t] at w ⊢
  intro pos m l
  have small := (charges g.pos m).1
  by_cases paid : hit g.pos m ≤ c
  · refine .inr ⟨_,?_,w pos m l paid⟩
    unfold spend
    split
    · omega
    · rename_i low
      simp only [hit,low,false_and,if_false]
      omega
  have zero : c = 0 := by omega
  subst c
  have one : hit g.pos m = 1 := by omega
  have high : 4 ≤ m.dst.2.val := by
    unfold hit at one
    split at one <;> simp_all
  rw [spend,if_pos high]
  exact .inl (third r g m x pos le live t l one)

#print axioms exact_six
#print axioms restrict_weight
#print axioms bookkeeping
#print axioms lift_weight
#print axioms combines
#print axioms exact_two
end TwoStrikes
