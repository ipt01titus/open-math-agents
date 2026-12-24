import EMPath
namespace EM
open Leaf ED EC EK EL

theorem ord (a b t u : Nat) (eq : 3^a*t=3^b*u) (p : t%3≠0) (q : u%3≠0) :
    a=b ∧ t=u := by
  have cmp (i l v w : Nat) (e : 3^i*v=3^l*w) (z : v%3≠0) : l≤i := by
    by_cases h : l≤i
    · exact h
    obtain ⟨r,k⟩ : ∃ r, l=i+(1+r) := ⟨l-i-1,by omega⟩
    rw [k,Nat.pow_add,Nat.mul_assoc] at e
    have d := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<3)) e
    rw [Nat.pow_add,Nat.pow_one,Nat.mul_assoc] at d
    omega
  have h := Nat.le_antisymm (cmp b a u t eq.symm q) (cmp a b t u eq p)
  rw [h] at eq
  exact ⟨h,Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) eq⟩

theorem tailUnit (b u a v : Nat) (pos : 0<a)
    (h : 2*(2^b*u)=3^a*v+1) : u%3≠0 := by
  obtain ⟨l,z⟩ : ∃ l, a=1+l := ⟨a-1,by omega⟩
  rw [z,Nat.pow_add,Nat.pow_one,Nat.mul_assoc 3] at h
  intro e
  obtain ⟨w,r⟩ := Nat.dvd_of_mod_eq_zero e
  rw [r,Nat.mul_left_comm (2^b)] at h
  omega

theorem adj (j t u a v : Nat) (two : 2≤a)
    (f : 2*(2^j*t)=3^0*u+1) (g : 2*(2^0*u)=3^a*v+1) :
    ∃ r, t=3*r ∧ r%3≠0 ∧ 2*(2^(j+1)*r)=3^(a-1)*v+1 := by
  obtain ⟨l,z⟩ : ∃ l, a=1+l := ⟨a-1,by omega⟩
  rw [z,Nat.pow_add,Nat.pow_one,Nat.mul_assoc 3] at g
  simp only [Nat.pow_zero,Nat.one_mul] at f g
  have div (k : Nat) (d : (2^k*t)%3=0) : t%3=0 := by
    induction k with
    | zero => simpa using d
    | succ k ih =>
      rw [Nat.pow_succ',Nat.mul_assoc] at d
      exact ih (by omega)
  obtain ⟨r,e⟩ := Nat.dvd_of_mod_eq_zero (div j (by omega))
  rw [e,Nat.mul_left_comm (2^j)] at f
  have eq : 2*(2^(j+1)*r)=3^l*v+1 := by
    rw [Nat.pow_succ',Nat.mul_assoc];omega
  exact ⟨r,e,tailUnit _ _ _ _ (by omega) eq,by rw [show a-1=l by omega];exact eq⟩
end EM
