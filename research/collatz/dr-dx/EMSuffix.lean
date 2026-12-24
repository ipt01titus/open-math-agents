import EMTable
namespace EM
open Leaf ED EC EK EL

theorem unitGo (i m : Nat) (u : m%3≠0) : go i m%3≠0 := by
  induction i generalizing m with
  | zero => exact u
  | succ i ih =>
    rw [go]
    apply ih
    unfold T
    split <;> omega

theorem suffix (k m S : Nat) (pos : 0<S) (unit : m%3≠0)
    (low : 17*k+S≤27*count k m) :
    ∃ r, r<k ∧ live (k-r) (go r m) 0=1 ∧ go r m%3≠0 ∧
      go (k-r) (go r m)=go k m ∧
      k-r-count (k-r) (go r m)≤k-count k m ∧
      17*(k-r)+S≤27*count (k-r) (go r m) ∧
      27*count (k-r) (go r m)<17*(k-r)+S+10 := by
  have nonzero : 0<k := by
    by_cases h : k=0
    · rw [h,count] at low;omega
    · omega
  have aux (N : Nat) (e : ∃ d, d≤N ∧ 17*(k-d)+S≤27*count (k-d) (go d m)) :
      ∃ r, r≤N ∧ 17*(k-r)+S≤27*count (k-r) (go r m) ∧
        ∀ d, r<d → d≤N → 27*count (k-d) (go d m)<17*(k-d)+S := by
    induction N with
    | zero =>
      obtain ⟨d,h,q⟩ := e
      exact ⟨d,h,q,by intros;omega⟩
    | succ N ih =>
      by_cases top : 17*(k-(N+1))+S≤27*count (k-(N+1)) (go (N+1) m)
      · exact ⟨_,Nat.le_refl _,top,by intros;omega⟩
      obtain ⟨d,h,q⟩ := e
      have ne : d≠N+1 := by intro z;subst d;contradiction
      obtain ⟨r,l,v,w⟩ := ih ⟨d,by omega,q⟩
      refine ⟨r,by omega,v,?_⟩
      intro a b c
      by_cases eq : a=N+1
      · subst a;omega
      · exact w a b (by omega)
  obtain ⟨r,h,score,last⟩ := aux k ⟨0,by omega,by simpa [go] using low⟩
  have short : r<k := by
    by_cases eq : r=k
    · rw [eq,Nat.sub_self,count] at score;omega
    · omega
  have bound (j : Nat) (p : 1≤j) (q : j≤k-r) :
      27*count (k-r) (go r m)+17*j < 17*(k-r)+S+27*count j (go r m) := by
    have d := last (r+j) (by omega) (by omega)
    rw [(EE.add r j m).1] at d
    have e := (EE.add j (k-(r+j)) (go r m)).2
    rw [show j+(k-(r+j))=k-r by omega] at e
    omega
  have eq := EE.add r (k-r) m
  rw [show r+(k-r)=k by omega] at eq
  have le := (EE.bounds r m).2.2.1
  refine ⟨r,short,?_,unitGo _ _ unit,eq.1.symm,by omega,score,?_⟩
  · apply (meaning _ _ _).2
    intro j p q
    have := bound j p q
    omega
  · have := bound 1 (by omega) (by omega)
    have cap := (EE.bounds 1 (go r m)).2.2.1
    omega
end EM
#print axioms EM.suffix
