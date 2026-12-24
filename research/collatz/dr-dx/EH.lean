import EGTransfer
namespace EH
open Leaf ED EC

structure Route (n m k : Nat) : Prop where
  small : m<n
  unit : m%3 ≠ 0
  alive : live k m 0 = 1
  credit : 17*k+27 ≤ 27*count k m
  goal : go k m=3*n+2

theorem transfer {n m k : Nat} (p : Route n m k)
    (avoid : EF.Avoid n) (bad : Bad n) : Bad m := by
  intro l
  apply (meaning l m 0).2
  intro j hj _
  by_cases h : j≤k
  · exact (meaning k m 0).1 p.alive j hj h
  · have g := (meaning _ _ _).1
      (EG.reverseCredit (j-k) n 0 (EG.noSync n avoid bad) bad) (j-k) (by omega) (by omega)
    have t := (EE.add k (j-k) m).2
    rw [show k+(j-k)=j by omega,p.goal] at t
    have q := p.credit
    omega

theorem necessary {n m k : Nat} (h : Nat) (div : 3^h ∣ n-1)
    (p : Route n m k) : h+2 ≤ count k m := by
  have g : go 1 (2*n+1)=3*n+2 := by simp only [go,T];split <;> omega
  have f : count 1 (2*n+1)=1 := by simp only [count];omega
  have u := EG.scaled n (2*n+1) 2 m 1 k h p.small (by omega) (by omega)
    (Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.mul_dvd_mul_left 2 div)) f
    (p.goal.trans g.symm)
  omega

theorem prefixBound (m L : Nat) (full : count L m=L) : 2^L ≤ m+1 := by
  have e := (EE.bounds L m).2.2.2 full
  have G : Nat.gcd (2^L) (3^L)=1 := by
    apply Nat.gcd_pow_left_of_gcd_eq_one
    rw [Nat.gcd_comm]
    apply Nat.gcd_pow_left_of_gcd_eq_one
    decide
  have t : 2^L ∣ 3^L*(m+1) := by
    rw [Nat.mul_succ,← e,← Nat.mul_succ]
    exact Nat.dvd_mul_right _ _
  have f := Nat.dvd_gcd (Nat.dvd_mul_right (2^L) (m+1)) t
  rw [Nat.gcd_mul_right,G,Nat.one_mul] at f
  exact Nat.le_of_dvd (by omega) f

def Block (n D m k : Nat) := Route n m k ∧
  ∃ L, count L m=L ∧ L+D=count k m

theorem budget {n D m k : Nat} (p : Block n D m k) :
    ∃ L E, 2^L ≤ n ∧ 17*E+27 ≤ 10*(L+D) ∧ k=L+D+E := by
  obtain ⟨r,L,a,b⟩ := p
  have t := prefixBound m L a
  have u := (EE.bounds k m).2.2.1
  have q := r.credit
  have v := r.small
  exact ⟨L,k-count k m,by omega,by omega,by omega⟩

theorem reduce (D : Nat) :
    (∀ n, Target n → Wins n) ↔
    (∀ n, Spare D n → EF.Avoid n → (∀ m k, ¬ Route n m k) → Wins n) := by
  constructor
  · exact fun g n c _ _ => g n c.1.1
  · intro g
    have aux (n : Nat) : n%3 ≠ 0 → ¬ Bad n := by
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro cop h
        have a := minimal n h cop ih
        have avoid := EF.restrict n a.1.1 h ih
        have block : ∀ m k, ¬ Route n m k := by
          intro m k p
          exact ih m p.small p.unit (transfer p avoid h)
        apply (wins n).1 (g n ⟨a,?_⟩ avoid block) h
        intro l m _ _ ok eq
        apply Classical.byContradiction
        intro co
        obtain ⟨t,lt,p,b⟩ := ED.smaller l m n ok eq co h
        exact ih t lt p b
    intro n t
    have a := t.2.2
    unfold A at a
    exact (wins n).2 (aux n (by omega))

theorem horizon : 2*967^21 < 1000^21 := by decide
theorem geometric : 8^10*160^17 < 3^10*285^17 := by decide
end EH
#print axioms EH.reduce
#print axioms EH.necessary
#print axioms EH.budget

namespace EH
open Leaf ED EC
theorem thin (j : Nat) :
    F j 0 * 1000^j ≤ (2*967)^j := by
  let D := 51^17*50^10
  have b := weight 51 50 j 0 (by decide)
  simp only [Nat.pow_zero,Nat.mul_one] at b
  have r : 1000*(51^27+50^27) ≤ (2*967)*D := by unfold D;decide
  have t := Nat.pow_le_pow_left r j
  rw [Nat.mul_pow,Nat.mul_pow] at t
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=j) (show 0<D by unfold D;decide))
  calc
    _ = 1000^j*(F j 0*D^j) := by ac_rfl
    _ ≤ 1000^j*(51^27+50^27)^j := Nat.mul_le_mul_left _ b
    _ ≤ _ := t

theorem horizonRate (j : Nat) :
    (F j 0)^21 * 2^j * (1000^21)^j ≤ (2^j)^21 * (2*967^21)^j := by
  have u := Nat.pow_le_pow_left (thin j) 21
  rw [Nat.mul_pow, Nat.mul_pow 2 967, Nat.mul_pow,← Nat.pow_mul 1000,← Nat.pow_mul 967] at u
  rw [Nat.mul_pow 2 (967^21), ← Nat.pow_mul 1000, ← Nat.pow_mul 967, Nat.mul_comm 21 j]
  have t := Nat.mul_le_mul_right (2^j) u
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans t (Nat.le_of_eq (by ac_rfl)))
end EH
#print axioms EH.horizonRate

namespace EH
open Leaf ED EC
def stops : List Nat := [3407,1135,1703,2555,3833,5750,2875,4313,6470,3235,4853,7280,3640,1820]

def clear : Nat → Nat → Nat → Bool
 | 0,_,_ => false
 | k+1,x,s => if x ∈ stops then false else
    if x%2=0 then (if 17<s then clear k (T x) (s-17) else true)
    else clear k (T x) (s+10)

theorem sound (k x s : Nat) (ok : clear k x s=true) :
    ∀ j, live j x s=1 → go j x ∉ stops := by
  induction k generalizing x s with
  | zero => contradiction
  | succ k ih =>
    rw [clear] at ok
    split at ok
    · contradiction
    next ht =>
      intro j a
      cases j with
      | zero => rw [go];exact ht
      | succ j =>
        rw [go]
        rw [live] at a
        split at ok <;> rename_i h
        · rw [if_pos h] at a
          split at ok <;> rename_i e
          · rw [if_pos e] at a
            exact ih _ _ ok j a
          · rw [if_neg e] at a;contradiction
        · rw [if_neg h] at a
          exact ih _ _ ok j a

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
theorem test : (List.range 1135).filter (fun x => !(clear 81 x 0)) = [] := by
  decide +kernel

theorem track (i : Nat) (p : live i 1135 0=1) : go i 1135 ∈ stops := by
  have b : i<13 := by
    apply Nat.lt_of_not_ge
    intro h
    have q := (meaning _ _ _).1 p 13 (by decide) h
    rw [show count 13 1135=8 by decide] at q
    omega
  have a : ∀ t ∈ List.range 13, go t 1135 ∈ stops := by decide
  exact a i (List.mem_range.mpr b)

theorem example1135 (m j : Nat) (small : m<1135) (p : live j m 0=1) :
    go j m ≠ 3*1135+2 ∧ ∀ i, live i 1135 0=1 → go j m ≠ go i 1135 := by
  have v : m ∉ (List.range 1135).filter (fun x => !(clear 81 x 0)) := by rw [test];simp
  simp [small] at v
  have a := sound 81 m 0 v j p
  constructor
  · intro h
    rw [h] at a
    exact a (by decide)
  · intro i q h
    rw [h] at a
    exact a (track i q)

theorem target1135 : Target 1135 ∧ live 12 1135 0=1 ∧ live 13 1135 0=0 := by
  unfold Target A
  decide
end EH
#print axioms EH.example1135
#print axioms EH.target1135
