import ChessHistoryDominance

/-! A finite strategy tree may return to a named game with a richer draw history.
Every return consumes a move. Bounded safety induction makes the rule sound. -/
namespace ChessRestart
open OMA.S_wp_first_move_advantage_in_chess ChessBoundedSearch ChessHistoryDominance
abbrev Safe (c : Color) (g : Game) := Guarantees c (nonloss c) g

inductive Step (c : Color) (P : Game → Prop) : Game → Prop where
  | ended {g o} : Ended g o → nonloss c o → Step c P g
  | claim {g} : (∀ o, ¬ Ended g o) → g.pos.turn = c → CanClaimDraw g → Step c P g
  | move {g} (m : Move) : (∀ o, ¬ Ended g o) → g.pos.turn = c → Legal g.pos m →
      P (g.next m) → Step c P g
  | reply {g} : (∀ o, ¬ Ended g o) → g.pos.turn ≠ c →
      (∀ m, Legal g.pos m → P (g.next m)) → Step c P g

theorem draw_ok (c : Color) : nonloss c .draw := by cases c <;> simp [nonloss,winOf,Color.other]

theorem Step.map {c g P Q} (h : Step c P g) (f : ∀ h, P h → Q h) : Step c Q g := by
  cases h with
  | ended e ok => exact .ended e ok
  | claim l t a => exact .claim l t a
  | move m l t hm p => exact .move m l t hm (f _ p)
  | reply l t all => exact .reply l t (fun m hm => f _ (all m hm))

theorem unfold_safe {c g} (h : Safe c g) : Step c (Safe c) g := by
  cases h with
  | ended e ok => exact .ended e ok
  | claim l t a _ => exact .claim l t a
  | move m l t hm p => exact .move m l t hm p
  | reply l t _ all => exact .reply l t all

theorem Step.bound {c g n} (h : Step c (Held c n) g) : Held c (n+1) g := by
  cases h with
  | ended e ok => exact necessary c _ (.ended e ok)
  | claim l t a => exact necessary c _ (.claim l t a (draw_ok c))
  | move m l t hm child =>
    exact ⟨fun mat => (mat.2 ⟨m,hm⟩).elim,fun _ => if_pos t ▸ Or.inr ⟨m,hm,child⟩⟩
  | reply l t all => exact ⟨fun _ => t,fun _ => if_neg t ▸ all⟩

private theorem already {c : Color} {g : Game} {P : Game → Prop} {m : Move}
    (hm : Legal g.pos m) (e : ∃ o, Ended g o) : Step c P g := by
  obtain ⟨o,he⟩ := e
  apply Step.ended he
  rcases he with ⟨mat,_⟩ | ⟨_,rfl,_⟩
  · exact (mat.2 ⟨m,hm⟩).elim
  · exact draw_ok c

theorem Step.pick {c g P m} (t : g.pos.turn = c) (hm : Legal g.pos m)
    (p : P (g.next m)) : Step c P g := by
  by_cases e : ∃ o, Ended g o
  · exact already hm e
  · exact .move m (fun o ho => e ⟨o,ho⟩) t hm p

theorem Step.cover {c g P m} (t : g.pos.turn ≠ c) (hm : Legal g.pos m)
    (all : ∀ a, Legal g.pos a → P (g.next a)) : Step c P g := by
  by_cases e : ∃ o, Ended g o
  · exact already hm e
  · exact .reply (fun o ho => e ⟨o,ho⟩) t all

def To (c : Color) (P : Game → Prop) : Nat → Game → Prop
  | 0,g => P g
  | n+1,g => P g ∨ Step c (To c P n) g

theorem now {c g P} (n : Nat) (p : P g) : To c P n g := by
  cases n with
  | zero => exact p
  | succ => exact .inl p

theorem To.bound {c P depth fuel g} (h : To c P depth g)
    (leaf : ∀ k ≤ fuel, ∀ z, P z → Held c k z) : Held c fuel g := by
  induction depth generalizing fuel g with
  | zero => exact leaf _ (by omega) _ h
  | succ n ih =>
    rcases h with p | step
    · exact leaf _ (by omega) _ p
    · cases fuel with
      | zero => trivial
      | succ k =>
        apply Step.bound
        exact step.map (fun _ z => ih z (fun j hj => leaf j (by omega)))

def Stop (c : Color) (S : Game → Prop) (g : Game) :=
  Safe c g ∨ ∃ b, S b ∧ Dominates g b

theorem close {c : Color} {S : Game → Prop}
    (policy : ∀ b, S b → ∃ n, Step c (To c (Stop c S) n) b) {g : Game} (mem : S g) :
    Safe c g := by
  have all (k : Nat) : ∀ b, S b → Held c k b := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro b sb
      cases k with
      | zero => trivial
      | succ n =>
        obtain ⟨_,step⟩ := policy b sb
        apply Step.bound
        apply step.map
        intro z tree
        apply tree.bound
        intro j hj a accept
        rcases accept with done | ⟨anchor,inside,dom⟩
        · exact necessary c _ done
        · exact dom.held c j (ih j (by omega) anchor inside)
  exact (exact_at c g).mpr (all _ g mem)

theorem richer {h g : Game} (pos : g.pos = h.pos) (clock : g.clock ≤ h.clock)
    (past : g.earlier.Sublist h.earlier) : Dominates h g := by
  refine ⟨pos,(min_le_right ..).trans clock,fun p _ => ?_⟩
  apply (min_le_right ..).trans
  unfold ChessReachableHistory.visits
  exact (past.filter _).length_le

#print axioms close
#print axioms richer
end ChessRestart
