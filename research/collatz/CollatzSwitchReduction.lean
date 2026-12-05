import CollatzTwoOddSwitch
namespace CollatzGuardedSwitch

private def reachesOne (x : Int) : Prop := ∃ t, F t x=1

private theorem after_one (t : Nat) : F t 1=1 ∨ F t 1=2 ∨ F t 1=4 := by
  induction t with
  | zero => left; rfl
  | succ t ih =>
    rw [time_add t 1]
    rcases ih with h|h|h <;> rw [h] <;> decide

private theorem future_converges {x : Int} (good : reachesOne x) (t : Nat) :
    reachesOne (F t x) := by
  obtain ⟨s,hs⟩ := good
  by_cases h : t≤s
  · exact ⟨s-t,by rw [←time_add,show t+(s-t)=s by omega,hs]⟩
  · have eq : F t x=F (t-s) 1 := by
      conv => lhs; rw [show t=s+(t-s) by omega,time_add,hs]
    rcases after_one (t-s) with u|u|u
    · exact ⟨0,by rw [eq,u]; rfl⟩
    · exact ⟨1,by rw [eq,u]; decide⟩
    · exact ⟨2,by rw [eq,u]; decide⟩

private theorem merge_converges (n x : Int) (i t : Nat) (hit : F i n=F t x)
    (good : reachesOne x) : reachesOne n := by
  obtain ⟨j,h⟩ := future_converges good t
  exact ⟨i+j,by rw [time_add,hit,h]⟩

/-- A direct drop and a cheaper even ancestor form an exact alternative proof target. -/
theorem descent_or_two_odd_iff :
    (∀ n : Nat, 0<n → ∃ t, F t (n:Int)=1) ↔
    (∀ n : Nat, 1<n → (∃ i, F i (n:Int)<n) ∨
      ∃ i d, 0<d ∧ F i (n:Int)=2*d ∧ minTwo d<n) := by
  constructor
  · intro all n hn
    obtain ⟨t,h⟩ := all n (by omega)
    exact Or.inl ⟨t,by omega⟩
  · intro test n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases small : n≤1
      · exact ⟨0,by change (n:Int)=1; omega⟩
      have lower (x : Int) (pos : 0<x) (lt : x<n) : reachesOne x := by
        have h := ih x.toNat (by omega) (by omega)
        have eq : (x.toNat:Int)=x := by omega
        rwa [eq] at h
      rcases test n (by omega) with ⟨i,drop⟩|⟨i,d,hd,hit,cost⟩
      · have positive (j : Nat) (z : Int) (p : 0<z) : 0<F j z := by
          induction j generalizing z with
          | zero => exact p
          | succ j ih => exact ih _ (pos_step z p)
        obtain ⟨j,h⟩ := lower _ (positive i n (by omega)) drop
        exact ⟨i+j,by rw [time_add,h]⟩
      · obtain ⟨j,h,_⟩ := minTwo_attains d hd
        exact merge_converges n (minTwo d) i j (hit.trans h.symm)
          (lower _ (minTwo_self d hd).1 cost)

/-- At the final pre-descent state 2d, these four residues always give a smaller source. -/
theorem last_step_switch (n d : Int) (hd : 0<d) (drop : d<n)
    (r : d%9=2 ∨ d%9=4 ∨ d%9=5 ∨ d%9=8) :
    ∃ x, 0<x ∧ x<n ∧ ∃ t, F t x=2*d ∧ P t x≤2 := by
  have pos := (minTwo_self d hd).1
  refine ⟨minTwo d,pos,?_,minTwo_attains d hd⟩
  unfold minTwo
  split <;> (try split) <;> (try split) <;> (try split) <;> omega

#print axioms descent_or_two_odd_iff
#print axioms last_step_switch
end CollatzGuardedSwitch
