import ParityDeadline

namespace PointwiseReturn
open NinthStep UniversalMeeting IndexWords ParityDeadline

private theorem bounded16 (n m : Nat) (h : F m n=1) :
    n=1 ∨ n=2 ∨ n=4 ∨ n=8 ∨ ∃ t, t≤m ∧ F t n=16 := by
  induction m generalizing n with
  | zero => exact Or.inl h
  | succ m ih =>
    rw [show m+1=1+m by omega,compose] at h
    rcases ih (T n) h with e|e|e|e|⟨t,tm,hit⟩
    all_goals try
      unfold T at e
      by_cases p : n%2=0
      · rw [if_pos p] at e
        by_cases s : n=16
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨0,by omega,s⟩)))
        · omega
      · rw [if_neg p] at e; omega
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨1+t,by omega,by rw [compose]; exact hit⟩)))

/-- A finite pointwise test simultaneously gives a smaller witness and
deadlines on both ordinary orbits. No a priori bound on m is assumed. -/
theorem certified (k m : Nat) (kp : 0<k)
    (signal : 100*odds m (anchor k)+63*((anchor k).log2+1)≤63*m) :
    ∃ l t, l<k ∧ t≤138+m+odds m (anchor k)+127 ∧ F t (family k)=F 273 (family l) := by
  obtain ⟨s,cap,one⟩ := finish_by m (anchor k) _ (by unfold anchor; omega) Nat.lt_log2_self signal
  have u : ∃ i, i≤s ∧ F i (anchor k)=16 := by
    rcases bounded16 _ _ one with a|a|a|a|yes
    all_goals first | exact yes | unfold anchor at a; omega
  obtain ⟨i,lo,eq⟩ := u
  exact ⟨0,138+i,kp,by omega,by rw [compose,affine,eq,SharpSource.seed.1]⟩

#print axioms certified
end PointwiseReturn
