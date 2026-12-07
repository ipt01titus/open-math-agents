import SharpSource

namespace ParityDeadline
open NinthStep IndexWords UniversalMeeting SharpSource

theorem positive (m x : Nat) (pos : 0<x) : 0<walk m x := by
  induction m generalizing x with
  | zero => exact pos
  | succ m ih => apply ih; unfold S; split <;> omega

private theorem energy_one (x : Nat) (large : 256≤x) :
    2^63*(S x)^63 ≤ 2^(100*(x%2))*x^63 := by
  have twice' := twice x
  rw [←Nat.mul_pow]
  by_cases p : x%2=0
  · rw [if_pos p] at twice'; simp [p,twice']
  · have po : x%2=1 := by omega
    rw [if_neg p] at twice'; rw [po,twice',Nat.mul_one]
    have h := Nat.pow_le_pow_left (show 256*(3*x+1)≤769*x by omega) 63
    rw [Nat.mul_pow,Nat.mul_pow] at h
    have c := Nat.mul_le_mul_right (x^63) (by decide +kernel : 769^63≤256^63*2^100)
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans h (by simpa only [Nat.mul_assoc] using c))
      (Nat.pow_pos (by decide))

private theorem energy (m x : Nat) (high : ∀ i, i<m → 256≤walk i x) :
    2^(63*m)*(walk m x)^63 ≤ 2^(100*odds m x)*x^63 := by
  induction m generalizing x with
  | zero => simp [walk,odds]
  | succ m ih =>
    have tail := ih (S x) (fun i h=>high (i+1) (by omega))
    have first := energy_one x (high 0 (by omega))
    have d := Nat.mul_le_mul_left (2^63) tail
    have f := Nat.mul_le_mul_left (2^(100*odds m (S x))) first
    calc
      _ = 2^63*(2^(63*m)*(walk m (S x))^63) := by rw [Nat.mul_succ,Nat.pow_add,walk]; ac_rfl
      _ ≤ _ := d
      _ = 2^(100*odds m (S x))*(2^63*(S x)^63) := by ac_rfl
      _ ≤ _ := f
      _ = _ := by rw [odds,Nat.mul_add,Nat.pow_add]; ac_rfl

/-- A verified finite certificate if the measured parity deficit is large.
b can be taken to be the binary length of the prescribed start. -/
theorem small_by (m x b : Nat) (pos : 0<x) (bits : x<2^b)
    (test : 100*odds m x+63*b≤63*m) : ∃ i, i<m ∧ walk i x<256 := by
  by_cases yes : ∃ i, i<m ∧ walk i x<256
  · exact yes
  have high (i : Nat) (hi : i<m) : 256≤walk i x := by
    by_cases good : 256≤walk i x
    · exact good
    exact False.elim (yes ⟨i,hi,by omega⟩)
  have h := energy m x high
  have low := Nat.le_mul_of_pos_right (2^(63*m))
    (Nat.pow_pos (positive m x pos) : 0<(walk m x)^63)
  have xx := Nat.pow_lt_pow_left bits (by decide : 63≠0)
  have upper := Nat.mul_lt_mul_of_pos_left xx
    (Nat.pow_pos (by decide : 0<2) : 0<2^(100*odds m x))
  rw [←Nat.pow_mul,←Nat.pow_add,Nat.mul_comm b 63] at upper
  have last := Nat.pow_le_pow_right (by decide : 0<2) test
  omega

def hitOne : Nat → Nat → Bool
  | 0,x => decide (x=1)
  | b+1,x => decide (x=1) || hitOne b (T x)

private theorem hitOne_sound {b x : Nat} (h : hitOne b x=true) : ∃ t, t≤b ∧ F t x=1 := by
  induction b generalizing x with
  | zero => exact ⟨0,Nat.le_refl _,of_decide_eq_true h⟩
  | succ b ih =>
    by_cases one : x=1
    · exact ⟨0,by omega,one⟩
    have hh : hitOne b (T x)=true := by simpa [hitOne,one] using h
    obtain ⟨t,ht,yes⟩ := ih hh
    exact ⟨1+t,by omega,by rw [compose]; exact yes⟩

private theorem small_table : ∀ i : Fin 255, hitOne 127 (i.val+1)=true := by decide +kernel

theorem odds_add (a b x : Nat) : odds (a+b) x=odds a x+odds b (walk a x) := by
  induction a generalizing x with
  | zero => simp [odds,walk]
  | succ a ih => rw [Nat.succ_add,odds,walk,odds,ih]; omega

theorem walk_add (a b x : Nat) : walk (a+b) x=walk b (walk a x) := by
  induction a generalizing x with
  | zero => simp [walk]
  | succ a ih => rw [Nat.succ_add,walk,walk,ih]

theorem finish_by (m x b : Nat) (pos : 0<x) (bits : x<2^b)
    (test : 100*odds m x+63*b≤63*m) : ∃ t, t≤m+odds m x+127 ∧ F t x=1 := by
  obtain ⟨i,im,small⟩ := small_by m x b pos bits test
  have y := positive i x pos
  have h := small_table ⟨walk i x-1,by omega⟩
  rw [show walk i x-1+1=walk i x by omega] at h
  obtain ⟨t,cap,fin⟩ := hitOne_sound h
  have p : odds i x≤odds m x := by
    have r := odds_add i (m-i) x
    rw [show i+(m-i)=m by omega] at r; omega
  exact ⟨(i+odds i x)+t,by omega,by rw [compose,ordinary,fin]⟩

private theorem on_cycle (q x : Nat) (u : x=1 ∨ x=2) : odds (2*q) x=q := by
  induction q generalizing x with
  | zero => rfl
  | succ q ih =>
    rw [show 2*(q+1)=2+2*q by omega,odds_add]
    rcases u with e|e <;> rw [e]
    · change 1+odds (2*q) 1=q+1; rw [ih 1 (Or.inl rfl)]; omega
    · change 1+odds (2*q) 2=q+1; rw [ih 2 (Or.inr rfl)]; omega

private theorem cycle (t : Nat) : F t 1=1 ∨ F t 1=2 ∨ F t 1=4 := by
  induction t with
  | zero => simp [F]
  | succ t ih => rw [F]; rcases ih with h|h|h <;> rw [h] <;> decide

/-- Exact fixed-start equivalence. An unproved existential over m remains. -/
theorem criterion (x b : Nat) (pos : 0<x) (bits : x<2^b) :
    (∃ t, F t x=1) ↔ ∃ m, 100*odds m x+63*b≤63*m := by
  constructor
  · rintro ⟨t,hit⟩
    have c : walk t x=1 ∨ walk t x=2 ∨ walk t x=4 := by
      rw [←ordinary,compose,hit]; exact cycle _
    have u : walk (t+2) x=1 ∨ walk (t+2) x=2 := by
      rw [walk_add]; rcases c with h|h|h <;> rw [h] <;> decide
    let base := t+2
    let q := 100*odds base x+63*b
    refine ⟨base+2*q,?_⟩
    rw [odds_add,on_cycle q _ u]
    dsimp [q]; omega
  · rintro ⟨m,test⟩
    obtain ⟨t,_,yes⟩ := finish_by m x b pos bits test
    exact ⟨t,yes⟩

#print axioms finish_by
#print axioms criterion
end ParityDeadline
