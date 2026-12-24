import Landings
namespace BlackFive
open OMA.S_wp_first_move_advantage_in_chess BlackFour FirstCapture
open ChessBoundedSearch ChessExecutable ChessMoveDecisions

def Tail (n : Nat) (g : Game) := ∃ S : Nat → Game → Prop, S n g ∧
  ∀ k q, S k q →
    (Checkmate q.pos → q.pos.turn ≠ .black) ∧
    ((∀ o, ¬ Ended q o) →
      if q.pos.turn = .black then CanClaimDraw q ∨ ∃ m, Legal q.pos m ∧ S k (q.next m)
      else 0 < k → ∀ m, Legal q.pos m → S (spend k m) (q.next m))

def addHit (c : Nat) (p : Position) (m : Move) :=
  if 4 ≤ m.dst.2.val ∧ capture p m then c + 1 else c

def extra (quota c : Nat) := if c ≤ quota then 1 else 0

def Prefix (S : Nat → Nat → Game → Prop) :=
  S 4 0 initial ∧
    ∀ n c g, S n c g → 0 < n →
      (Checkmate g.pos → g.pos.turn ≠ .black) ∧
      ((∀ o, ¬ Ended g o) →
        if g.pos.turn = .black then CanClaimDraw g ∨ ∃ m, Legal g.pos m ∧ S n c (g.next m)
        else ∀ m, Legal g.pos m → S (spend n m) (addHit c g.pos m) (g.next m))

def Split (quota : Nat) : Prop :=
  ∃ S, Prefix S ∧ ∀ c g, S 0 c g → Tail (extra quota c) g

theorem shorter {a b : Nat} {g : Game} (le : a ≤ b) (t : Tail b g) : Tail a g := by
  obtain ⟨S,root,h⟩ := t
  refine ⟨fun n q => ∃ k, n ≤ k ∧ S k q,⟨b,le,root⟩,?_⟩
  rintro n q ⟨k,small,here⟩
  obtain ⟨s,w⟩ := h _ _ here
  refine ⟨s,fun live => ?_⟩
  specialize w live
  by_cases turn : q.pos.turn = .black
  · rw [if_pos turn] at w ⊢
    rcases w with c|⟨m,l,r⟩
    · exact .inl c
    · exact .inr ⟨m,l,k,small,r⟩
  rw [if_neg turn] at w ⊢
  intro pos m l
  exact ⟨spend k m,by unfold spend; split <;> omega,w (by omega) m l⟩

theorem lower_quota {a b} (le : a ≤ b) (t : Split b) : Split a := by
  obtain ⟨S,h,w⟩ := t
  refine ⟨S,h,fun c g r => shorter ?_ (w _ _ r)⟩
  unfold extra
  split <;> split <;> omega

theorem cut (q : Nat) (h : Landings 5) : Split q := by
  obtain ⟨S,root,step⟩ := h
  refine ⟨fun n _ g => S (n+1) g,⟨root,?_⟩,?_⟩
  · intro n c g here pos
    obtain ⟨a,w⟩ := step _ _ here
    refine ⟨a,fun live => ?_⟩
    specialize w live
    by_cases turn : g.pos.turn = .black
    · rw [if_pos turn] at w ⊢
      exact w
    rw [if_neg turn] at w ⊢
    intro m l
    have e : spend n m + 1 = spend (n+1) m := by unfold spend; split <;> omega
    rw [e]
    exact w (by omega) _ l
  · intro c g here
    exact shorter (b:=1) (by unfold extra; split <;> decide) ⟨S,here,step⟩

theorem glue {S} (head : Prefix S) {b : Nat}
    (tail : ∀ c g, c ≤ 4 → S 0 c g → Tail b g) : Landings (4+b) := by
  obtain ⟨root,step⟩ := head
  let I (r : Nat) (g : Game) :=
    Tail r g ∨ ∃ n c, r = n+b ∧ c+n ≤ 4 ∧ S n c g
  refine ⟨I,Or.inr ⟨4,0,rfl,by decide,root⟩,?_⟩
  have liftTail : ∀ r g, Tail r g →
      (Checkmate g.pos → g.pos.turn ≠ .black) ∧
      ((∀ o, ¬ Ended g o) →
        if g.pos.turn = .black then CanClaimDraw g ∨ ∃ m, Legal g.pos m ∧ I r (g.next m)
        else 0 < r → ∀ m, Legal g.pos m → I (spend r m) (g.next m)) := by
    rintro r g ⟨V,x,h⟩
    obtain ⟨a,w⟩ := h _ _ x
    refine ⟨a,fun live => ?_⟩
    specialize w live
    by_cases turn : g.pos.turn = .black
    · rw [if_pos turn] at w ⊢
      rcases w with c|⟨m,l,s⟩
      · exact .inl c
      · exact .inr ⟨m,l,.inl ⟨V,s,h⟩⟩
    rw [if_neg turn] at w ⊢
    exact fun p m l => .inl ⟨V,w p m l,h⟩
  rintro r g (t|⟨n,c,rfl,small,x⟩)
  · exact liftTail _ _ t
  by_cases pos : 0 < n
  · obtain ⟨a,w⟩ := step n c g x pos
    refine ⟨a,fun live => ?_⟩
    specialize w live
    by_cases turn : g.pos.turn = .black
    · rw [if_pos turn] at w ⊢
      rcases w with claim|⟨m,l,s⟩
      · exact .inl claim
      · exact .inr ⟨m,l,.inr ⟨n,c,rfl,small,s⟩⟩
    rw [if_neg turn] at w ⊢
    intro _ m l
    refine .inr ⟨_,_,?_,?_,w m l⟩
    · unfold spend
      split <;> omega
    · unfold addHit spend
      split
      · rename_i h
        rw [if_pos h.1]
        omega
      · split <;> omega
  · have z : n = 0 := by omega
    subst n
    rw [Nat.zero_add]
    exact liftTail _ _ (tail c g (by omega) x)

theorem base {q} (h : Split q) : Landings 4 := by
  obtain ⟨S,x,w⟩ := h
  exact glue (b:=0) x (fun c g _ s => shorter (Nat.zero_le _) (w _ _ s))

theorem fifth_iff : Landings 5 ↔ Split 4 := by
  refine ⟨cut 4,?_⟩
  rintro ⟨S,h,t⟩
  apply glue (b:=1) h
  intro c g bound here
  simpa only [extra,if_pos bound] using t _ _ here

theorem missing_cases : Landings 5 ↔
    ∃ S, Prefix S ∧ (∀ c g, S 0 c g → Tail (extra 2 c) g) ∧
      (∀ c g, (c = 3 ∨ c = 4) → S 0 c g → Tail 1 g) := by
  constructor
  · intro h
    obtain ⟨S,t,u⟩ := cut 4 h
    refine ⟨S,t,?_,?_⟩
    · intro c g s
      exact shorter (by unfold extra; split <;> split <;> omega) (u _ _ s)
    · intro c g e s
      simpa only [extra,if_pos (show c ≤ 4 by omega)] using u _ _ s
  · rintro ⟨S,t,u,v⟩
    apply glue (b:=1) t
    intro c g le s
    by_cases e : c ≤ 2
    · simpa only [extra,if_pos e] using u _ _ s
    exact v _ _ (by omega) s

theorem region13 (h : Split 4) : Region 13 := to_region (r:=5) (by decide) (fifth_iff.mpr h)

#print axioms shorter
#print axioms lower_quota
#print axioms base
#print axioms fifth_iff
#print axioms missing_cases
#print axioms region13
end BlackFive
