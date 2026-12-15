import Mathlib

/-! Integer form of the dyadic obstruction. M denotes a chosen precision
(typically a power of two). These are local lemmas, not the OEIS theorem. -/
namespace A262922.Alignment

theorem addition {G n q a u : ℤ} (h : n + q*a = G*u) :
    n + q*(a+G) = G*(u+q) := by
  linear_combination h

theorem division {G n q a u v g : ℤ} (h : n + q*a = G*u) (e : u = g*v) :
    n + q*a = (G*g)*v := by
  rw [h,e,mul_assoc]

/-- At the alignment, denoting the input by y, we have
J (n+q A) = q G y. Cancel the odd part of J after its dyadic part P. -/
theorem precision {G n q A J y P t M : ℕ} (h : J*(n+q*A) = q*G*y)
    (hj : J = P*t) (pos : 0 < P) (oddPart : Nat.Coprime M t)
    (prec : P*M ∣ G) : M ∣ n+q*A := by
  have hd : P*M ∣ J*(n+q*A) := by
    rw [h]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right prec q) y
  rw [hj,mul_assoc, mul_dvd_mul_iff_left pos.ne'] at hd
  exact oddPart.dvd_of_dvd_mul_left hd

theorem back {M A a G q n : ℕ} (h : M ∣ n + q*(a+G*A)) (d : M ∣ G) :
    M ∣ n + q*a := by
  rw [mul_add, ← add_assoc] at h
  exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_left d A) q)).mpr h

theorem determinant {M a j c q n : ℕ} (h : M ∣ c+j*a) (k : M ∣ n+q*a) :
    q*c ≡ j*n [MOD M] := by
  have hc : M ∣ q*c + q*j*a := by
    rw [mul_assoc, ← mul_add]
    exact dvd_mul_of_dvd_right h q
  have hn : M ∣ j*n + q*j*a := by
    rw [mul_comm q j, mul_assoc, ← mul_add]
    exact dvd_mul_of_dvd_right k j
  exact Nat.ModEq.add_right_cancel' _ ((Nat.modEq_zero_iff_dvd.mpr hc).trans
    (Nat.modEq_zero_iff_dvd.mpr hn).symm)

theorem uniqueness {M a j c q n : ℕ} (h : M ∣ c+j*a) (k : M ∣ n+q*a)
    (u : q*c < M) (v : j*n < M) : q*c = j*n :=
  (determinant h k).eq_of_lt_of_lt u v

theorem gap {M a j c q n : ℕ} (h : M ∣ c+j*a) (k : M ∣ n+q*a)
    (lt : j*n < q*c) : M ≤ q*c-j*n := by
  have he := (determinant h k).symm
  exact Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' lt.le).mp he)

theorem narrow {M R j c q n : ℕ} (hq : 0 < q)
    (lo : q < R*n) (hi : (R-7)*c < j) (r : 7 < R)
    (sep : j*n+M ≤ q*c) :
    R*(R-7)*M < 7*j*q := by
  have l := Nat.mul_lt_mul_of_pos_left lo (show 0 < (R-7)*j from
    Nat.mul_pos (by omega) (by omega))
  have u := Nat.mul_lt_mul_of_pos_left hi (show 0 < R*q from Nat.mul_pos (by omega) hq)
  have s := Nat.mul_le_mul_left (R*(R-7)) sep
  have eq : R = (R-7) + 7 := by omega
  generalize R-7 = t at *
  subst R
  nlinarith only [l,u,s]

#print axioms addition
#print axioms division
#print axioms precision
#print axioms back
#print axioms determinant
#print axioms uniqueness
#print axioms gap
#print axioms narrow
end A262922.Alignment
