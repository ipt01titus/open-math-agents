import ED
namespace ED
open Leaf EC

def go : Nat → Nat → Nat
 | 0,x => x
 | l+1,x => go l (T x)

theorem prepend (l m s : Nat) (ok : live l m s=1) (h : Bad (go l m)) : Always m s := by
  induction l generalizing m s with
  | zero => exact mono h (Nat.zero_le _)
  | succ l ih =>
    rw [live] at ok
    rw [go] at h
    split at ok
    next e =>
      split at ok
      next a => exact (even (y:=T m) (by unfold T;split <;> omega)).2 ⟨a,ih _ _ ok h⟩
      next => contradiction
    next e =>
      exact (odd (y:=T m) (by omega) (by unfold T;split <;> omega)).2 (ih _ _ ok h)

theorem affine (l m k : Nat) : go l (m+2^l*k) = go l m + 3^(count l m)*k := by
  induction l generalizing m k with
  | zero => simp [go,count]
  | succ l ih =>
    rw [go,go,count,show 2^(l+1)*k=k*(2*(2^l*1)) by rw [Nat.pow_succ,Nat.mul_one]; ac_rfl,
      shift, Nat.mul_one,Nat.mul_comm _ (2^l), ih, Nat.pow_add]
    by_cases h : m%2=0
    · rw [if_pos h,h,Nat.pow_zero,Nat.one_mul]
    · rw [if_neg h,show m%2=1 by omega,Nat.pow_one]
      ac_rfl

theorem liftBad (l m k : Nat) (ok : live l m 0 = 1)
    (h : Bad (go l m + 3^(count l m)*k)) : Bad (m+2^l*k) := by
  rw [← affine] at h
  apply prepend l _ _ _ h
  apply (meaning _ _ _).2
  intro j a b
  rw [show 2^l*k=2^j*(2^(l-j)*k) by
    rw [← Nat.mul_assoc,← Nat.pow_add,show j+(l-j)=l by omega],cylinder]
  exact (meaning _ _ _).1 ok j a b

def valid (l m : Nat) : Bool :=
  live l m 0 == 1 && m < go l m && 2^l < 3^(count l m)

theorem smaller (l m n : Nat) (ok : valid l m = true)
    (eq : n=go l m+3^(count l m)*(n/3^(count l m)))
    (co : (m+2^l*(n/3^(count l m)))%3 ≠ 0)
    (h : Bad n) : ∃ t, t<n ∧ t%3≠0 ∧ Bad t := by
  simp [valid] at ok
  let k := n/3^(count l m)
  have he : n=go l m+3^(count l m)*k := eq
  have le := Nat.mul_le_mul_right k (Nat.le_of_lt ok.2)
  have b := ok.1.2
  exact ⟨_,show m+2^l*k<n by omega,co,liftBad l m k ok.1.1 (he ▸ h)⟩

def Spare (D n : Nat) := Core n ∧
    ∀ l m, l ≤ D → m < 2^l → valid l m = true →
    n=go l m+3^(count l m)*(n/3^(count l m)) →
    (m+2^l*(n/3^(count l m)))%3 = 0

def Wins (n : Nat) := ∃ j : Nat, 1 ≤ j ∧ 27*count j n ≤ 17*j
theorem wins (n : Nat) : Wins n ↔ ¬ Bad n := by
  constructor
  · rintro ⟨j,hj,h⟩ fail
    have g := (meaning _ _ _).1 (fail j) j hj (Nat.le_refl j)
    omega
  · intro no
    apply Classical.byContradiction
    intro nw
    apply no
    intro k
    apply (meaning _ _ _).2
    intro j hj _
    have h : ¬ 27*count j n ≤ 17*j := fun a => nw ⟨j,hj,a⟩
    omega

theorem reduce (D : Nat) :
    (∀ n, Target n → Wins n) ↔ (∀ n, Spare D n → Wins n) := by
  constructor
  · exact fun g n c => g n c.1.1
  · intro g
    have aux (n : Nat) : n%3 ≠ 0 → ¬ Bad n := by
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro cop h
        apply (wins n).1 (g n ⟨minimal n h cop ih,?_⟩) h
        intro l m _ _ ok eq
        apply Classical.byContradiction
        intro co
        obtain ⟨t,lt,p,b⟩ := smaller l m n ok eq co h
        exact ih t lt p b
    intro n t
    have a := t.2.2
    unfold A at a
    exact (wins n).2 (aux n (by omega))
end ED
#print axioms ED.reduce
