import ChessHistorySignature

namespace ChessHistoryTrim
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessReachableHistory ChessHistorySignature

def count (p : Position) (xs : List Position) := (xs.filter fun q => decide (Same p q)).length

theorem count_eq (p : Position) (xs : List Position) : count p xs = visits p xs := by
  induction xs with
  | nil => rfl
  | cons q qs ih =>
    by_cases h : Same p q <;> simp [count] at ih ⊢ <;> simp [visits_cons,h,ih,Nat.add_comm]

instance (g : Game) (p : Position) : Decidable (twice g p) :=
  decidable_of_iff (2 ≤ count p g.earlier) (by unfold twice; rw [count_eq])

private theorem reflexive (p : Position) : Same p p := ⟨rfl,rfl,rfl,rfl,fun _ => Iff.rfl⟩
private theorem flip {p q : Position} (h : Same p q) : Same q p :=
  ⟨h.1.symm,h.2.1.symm,h.2.2.1.symm,h.2.2.2.1.symm,fun s => (h.2.2.2.2 s).symm⟩
private theorem on_right {p q : Position} (eq : Same p q) (r : Position) : Same r p ↔ Same r q :=
  ⟨fun h => flip ((same_left eq r).mp (flip h)),fun h => flip ((same_left eq r).mpr (flip h))⟩

def cap (g : Game) (p : Position) := if Same g.pos p ∧ Repeated 5 g then 4 else 2

def trim (g : Game) : List Position → List Position
  | [] => []
  | q :: qs =>
    if twice g q ∧ count q qs < cap g q then q :: trim g qs else trim g qs

def compact (g : Game) : Game := ⟨g.pos,g.clock,trim g g.earlier⟩

theorem formula (p : Position) (g : Game) (xs : List Position) :
    visits p (trim g xs) = if twice g p then min (visits p xs) (cap g p) else 0 := by
  induction xs with
  | nil => simp [trim,visits]
  | cons q qs ih =>
    by_cases eq : Same p q
    · have hcount := visits_same eq qs
      have twice_eq : twice g p = twice g q := by unfold twice; rw [visits_same eq]
      have hcap : cap g p = cap g q := by simp only [cap,on_right eq g.pos]
      simp only [trim,visits_cons,if_pos eq,count_eq]
      by_cases keep : twice g q ∧ visits q qs < cap g q
      · simp only [if_pos keep,visits_cons,if_pos eq,ih,twice_eq,if_pos keep.1,hcount,hcap]
        omega
      · rw [if_neg keep,ih]
        by_cases t : twice g p
        · have u : twice g q := twice_eq ▸ t
          have lower : cap g q ≤ visits q qs := Nat.le_of_not_gt (fun less => keep ⟨u,less⟩)
          simp only [if_pos t,hcount,hcap]
          omega
        · simp only [if_neg t]
    · simp only [trim,visits_cons,if_neg eq,zero_add]
      split
      · rw [visits_cons,if_neg eq,zero_add,ih]
      · exact ih

theorem subset (g : Game) {p : Position} {xs : List Position} (h : p ∈ trim g xs) : p ∈ xs := by
  induction xs with
  | nil => exact h
  | cons q qs ih =>
    simp only [trim] at h
    split at h
    · rcases List.mem_cons.mp h with eq | mem
      · exact List.mem_cons.mpr (.inl eq)
      · exact List.mem_cons_of_mem q (ih mem)
    · exact List.mem_cons_of_mem q (ih h)

theorem preserves (g : Game) (old : PlayedPast g) (c : Color) :
    ChessRestart.Safe c g ↔ ChessRestart.Safe c (compact g) := by
  refine equivalent (h := compact g) old (fun p h => old p (subset g h)) (reflexive _) rfl ?_ ?_ c
  · intro p
    change twice g p ↔ 2 ≤ visits p (trim g g.earlier)
    rw [formula]
    by_cases t : twice g p
    · rw [if_pos t]
      have val : 2 ≤ visits p g.earlier := t
      have cap2 : 2 ≤ cap g p := by unfold cap; split <;> decide
      exact ⟨fun _ => le_min val cap2,fun _ => t⟩
    · simp [t]
  · have eq := reflexive g.pos
    have counted : Repeated 5 g ↔ 4 ≤ visits g.pos g.earlier := by
      rw [repeated_count,visits_cons,if_pos eq]; omega
    change Repeated 5 g ↔ Repeated 5 (Game.mk g.pos g.clock (trim g g.earlier))
    conv_rhs => rw [repeated_count,visits_cons,if_pos (reflexive _)]
    change Repeated 5 g ↔ 5 ≤ 1 + visits g.pos (trim g g.earlier)
    rw [formula]
    unfold cap
    by_cases endNow : Repeated 5 g
    · have enough := counted.mp endNow
      have two : twice g g.pos := by unfold twice; omega
      simp only [two,eq,endNow,and_self,if_true,true_iff]; omega
    · simp [endNow,eq]
      split <;> omega

#print axioms formula
#print axioms preserves
end ChessHistoryTrim
