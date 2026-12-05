import ChessSixPlySignature

namespace ChessRepetitionSpacing
open OMA.S_wp_first_move_advantage_in_chess ChessReachableHistory

/-- Most recent first. Each neighbouring pair is joined by a legal chess move. -/
def Linked : List Position → Prop
  | a :: b :: xs => Next b a ∧ Linked (b :: xs)
  | _ => True

private theorem turns {a b : Position} (step : Next a b) : b.turn = a.turn.other := by
  obtain ⟨_,_,rfl⟩ := step
  rfl

private theorem two {a b d : Position} (s : Next a b) (t : Next b d) : a.board ≠ d.board := by
  obtain ⟨m,hm,rfl⟩ := s
  obtain ⟨n,hn,rfl⟩ := t
  exact ChessFourPlyMemory.two_ply_changes_board hm hn

private theorem separate₁ {q a b : Position} (s : Next a b) : ¬ (Same q a ∧ Same q b) := by
  rintro ⟨h,j⟩
  have eq := h.2.1.symm.trans j.2.1
  rw [turns s] at eq
  cases ht : a.turn <;> simp [ht,Color.other] at eq

private theorem separate₂ {q a b c : Position} (s : Next a b) (t : Next b c) :
    ¬ (Same q a ∧ Same q c) := fun h => two s t (h.1.1.symm.trans h.2.1)

private theorem separate₃ {q a b c d : Position} (s : Next a b) (t : Next b c) (u : Next c d) :
    ¬ (Same q a ∧ Same q d) := by
  rintro ⟨h,j⟩
  have eq := h.2.1.symm.trans j.2.1
  rw [turns u,turns t,turns s] at eq
  cases ht : a.turn <;> simp [ht,Color.other] at eq


private theorem atMostOne (q : Position) {xs : List Position}
    (h : xs.Pairwise (fun a b => ¬ (Same q b ∧ Same q a))) : visits q xs ≤ 1 := by
  classical
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp h
    rw [visits_cons]
    split
    · rename_i yes
      have empty : visits q xs = 0 := by
        unfold visits
        apply List.length_eq_zero_iff.mpr
        apply List.filter_eq_nil_iff.mpr
        intro p hp
        exact fun eq => head p hp ⟨@of_decide_eq_true _ (Classical.propDecidable _) eq,yes⟩
      omega
    · have := ih tail
      omega

private theorem window (q : Position) {a b c d : Position} (ab : Next b a) (bc : Next c b)
    (cd : Next d c) : visits q [a,b,c,d] ≤ 1 := by
  apply atMostOne
  simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,
    forall_eq_or_imp,forall_eq, List.Pairwise.nil, forall_false, implies_true, and_true]
  exact ⟨⟨separate₁ ab,separate₂ bc ab,separate₃ cd bc ab⟩,⟨separate₁ bc,separate₂ cd bc⟩,separate₁ cd⟩

theorem bound (q : Position) : ∀ xs : List Position, Linked xs → 4 * visits q xs ≤ xs.length + 3
  | [],_ => by change 4 * 0 ≤ 0 + 3; decide
  | [a],_ => by
    have := atMostOne q (xs := [a]) (by simp)
    simp only [List.length_cons,List.length_nil]; omega
  | [a,b],h => by
    have one := atMostOne q (xs := [a,b]) (by simpa using separate₁ (q := q) h.1)
    simp only [List.length_cons,List.length_nil]; omega
  | [a,b,c],h => by
    have pair : [a,b,c].Pairwise (fun x y => ¬ (Same q y ∧ Same q x)) := by
      simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,
        forall_eq_or_imp,forall_eq, List.Pairwise.nil, forall_false, implies_true, and_true]
      exact ⟨⟨separate₁ h.1,separate₂ h.2.1 h.1⟩,separate₁ h.2.1⟩
    have := atMostOne q pair
    simp only [List.length_cons,List.length_nil]; omega
  | a::b::c::d::xs,h => by
    have short := window q h.1 h.2.1 h.2.2.1
    have rest : Linked xs := by
      cases xs with
      | nil => trivial
      | cons e es => exact h.2.2.2.2
    have tail := bound q xs rest
    have splitCount : visits q (a::b::c::d::xs) = visits q [a,b,c,d] + visits q xs := by
      classical
      change visits q ([a,b,c,d] ++ xs) = _
      unfold visits
      rw [List.filter_append,List.length_append]
    simp only [List.length_cons]
    omega

structure Trace (n : Nat) (g : Game) : Prop where
  linked : Linked (g.pos :: g.earlier)
  count : g.earlier.length = n
  clock : g.clock ≤ n

theorem Trace.next {n g m} (t : Trace n g) (legal : Legal g.pos m) : Trace (n+1) (g.next m) := by
  refine ⟨⟨⟨m,legal,rfl⟩,t.linked⟩,by simp [Game.next,t.count],?_⟩
  have := t.clock
  simp only [Game.next]; split <;> omega

theorem fromPlay {a b n k} (path : ChessPawnRoomLine.Played a k b) (base : Trace n a) : Trace (n+k) b := by
  induction path generalizing n with
  | stop => simpa using base
  | move m _ legal _ ih => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (base.next legal)

theorem initialTrace {g n} (path : ChessPawnRoomLine.Played initial n g) : Trace n g :=
  Nat.zero_add n ▸ fromPlay path (show Trace 0 initial from ⟨True.intro,rfl,Nat.zero_le _⟩)

theorem repetition {g n k} (t : Trace n g) (hit : Repeated k g) : 4 * k ≤ n + 4 := by
  rw [repeated_count] at hit
  have cap := bound g.pos _ t.linked
  simp only [List.length_cons,t.count] at cap
  omega

theorem claim {g n} (t : Trace n g) (hit : CanClaimDraw g) : 7 ≤ n := by
  rcases hit with now | clock | ⟨m,leg,later|clock⟩
  · have := repetition t now; omega
  · have := t.clock; omega
  · have := repetition (t.next leg) later; omega
  · have := (t.next leg).clock; omega

#print axioms bound
#print axioms initialTrace
#print axioms repetition
#print axioms claim
end ChessRepetitionSpacing
