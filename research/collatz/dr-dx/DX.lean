import Std
namespace DX

-- Every genuine odd-to-odd transition above 1 is covered.
-- In the nonrise case we only need the inequality, not the exact valuation.
inductive Edge (u v : Nat) : Nat → Prop
  | up (hu : 3 ≤ u) (eq : 2*v = 3*u+1) : Edge u v 1
  | down (hv : 3 ≤ v) (le : 4*v ≤ 3*u+1) : Edge u v 0

inductive Chain : Nat → Nat → Nat → Nat → Prop
  | nil (x : Nat) : Chain x x 0 0
  | cons {x y z i j r : Nat} (e : Edge x y r) (tail : Chain y z i j) :
      Chain x z (1+i) (r+j)

theorem cover (u v a : Nat) (hu : 3 ≤ u) (hv : 3 ≤ v) (ha : 1 ≤ a)
    (h : 2^a*v = 3*u+1) : Edge u v (if a = 1 then 1 else 0) := by
  split
  next e =>
    subst a
    exact Edge.up hu h
  next ne =>
    apply Edge.down hv
    rw [← h]
    exact Nat.mul_le_mul_right v (show 2^2 ≤ 2^a from Nat.pow_le_pow_right (by decide) (by omega))

theorem squareBound (x y : Nat) (h : 6*x ≤ 5*y) : 4*x^2 ≤ 3*y^2 := by
  have h2 := Nat.mul_le_mul h h
  rw [Nat.mul_mul_mul_comm 6 x 6 x, Nat.mul_mul_mul_comm 5 y 5 y] at h2
  rw [Nat.pow_two, Nat.pow_two]
  omega

theorem edgeCost {u v r : Nat} (h : Edge u v r) :
    4*(v+1)^2 ≤ 3^(1+r)*(u+1)^2 ∧ 4*(v-1) ≤ 3^(1+r)*(u-1) := by
  cases h with
  | up hu eq =>
    change 4*(v+1)^2 ≤ 9*(u+1)^2 ∧ 4*(v-1) ≤ 9*(u-1)
    have e : 2*(v+1) = 3*(u+1) := by omega
    have ee := congrArg (fun x : Nat => x^2) e
    dsimp only at ee
    rw [Nat.mul_pow, Nat.mul_pow] at ee
    exact ⟨Nat.le_of_eq ee, by omega⟩
  | down hv le =>
    change 4*(v+1)^2 ≤ 3*(u+1)^2 ∧ 4*(v-1) ≤ 3*(u-1)
    exact ⟨squareBound _ _ (by omega), by omega⟩

theorem compose (a b c d x y z : Nat) (h : a*y ≤ b*x) (g : c*z ≤ d*y) :
    a*c*z ≤ b*d*x := by
  calc
    _ = a*(c*z) := by ac_rfl
    _ ≤ a*(d*y) := Nat.mul_le_mul_left _ g
    _ = d*(a*y) := by ac_rfl
    _ ≤ d*(b*x) := Nat.mul_le_mul_left _ h
    _ = _ := by ac_rfl

theorem cost {u v m r : Nat} (h : Chain u v m r) :
    4^m*(v+1)^2 ≤ 3^(m+r)*(u+1)^2 ∧ 4^m*(v-1) ≤ 3^(m+r)*(u-1) := by
  induction h with
  | nil x => simp
  | @cons x y z i j r e tail ih =>
    rw [show 1+i+(r+j) = (1+r)+(i+j) by omega, Nat.pow_add, Nat.pow_add]
    exact ⟨compose _ _ _ _ _ _ _ (edgeCost e).1 ih.1,
           compose _ _ _ _ _ _ _ (edgeCost e).2 ih.2⟩

inductive Run : Nat → Nat → Nat → Prop
  | nil (x : Nat) : Run x x 0
  | cons {x y z i : Nat} (eq : 2*y = 3*x+1) (tail : Run y z i) : Run x z (1+i)

theorem identity {x y i : Nat} (h : Run x y i) : 2^i*(y+1) = 3^i*(x+1) := by
  induction h with
  | nil x => simp
  | @cons x u z j eq tail ih =>
    rw [Nat.pow_add, Nat.pow_add, Nat.pow_one, Nat.pow_one, Nat.mul_assoc, ih]
    have e : 2*(u+1) = 3*(x+1) := by omega
    rw [Nat.mul_left_comm 2, e]
    ac_rfl

theorem middle {x y i : Nat} (h : Run x y i) (odd : 2 ∣ y+1) :
    4^i*(2*(y+1)) ≤ 3^i*(x+1)^2 := by
  have eq := identity h
  have cop : Nat.gcd (2^(i+1)) (3^i) = 1 := by
    apply Nat.gcd_pow_left_of_gcd_eq_one
    rw [Nat.gcd_comm]
    apply Nat.gcd_pow_left_of_gcd_eq_one
    decide
  have hd : 2^(i+1) ∣ 3^i*(x+1) := by
    rw [← eq, Nat.pow_succ]
    exact Nat.mul_dvd_mul_left _ odd
  have g := Nat.dvd_gcd (Nat.dvd_mul_right (2^(i+1)) (x+1)) hd
  rw [Nat.gcd_mul_right, cop, Nat.one_mul] at g
  have ge := Nat.le_of_dvd (Nat.succ_pos x) g
  calc
    _ = (2^i*(y+1))*2^(i+1) := by
      rw [show 4^i = 2^i*2^i from Nat.mul_pow 2 2 i, Nat.pow_succ]
      ac_rfl
    _ = (3^i*(x+1))*2^(i+1) := by rw [eq]
    _ ≤ (3^i*(x+1))*(x+1) := Nat.mul_le_mul_left _ ge
    _ = _ := by rw [Nat.pow_two, Nat.mul_assoc]

theorem avoid {y u v z i l j r s : Nat}
    (front : Chain y u i r) (block : Run u v l) (odd : 2 ∣ v+1)
    (back : Chain v z j s) :
    4^(i+l+j)*(2*(z-1)) < 3^(i+l+j+(r+s))*(y+1)^2 := by
  have e := compose _ _ _ _ _ _ _ (cost front).1 (middle block odd)
  have f : 4^j*(2*(z-1)) < 3^(j+s)*(2*(v+1)) := by
    have hh := (cost back).2
    have lt := Nat.mul_lt_mul_of_pos_left (show v-1 < v+1 by omega)
      (Nat.pow_pos (n:=j+s) (by decide : 0 < 3))
    rw [Nat.mul_left_comm (4^j), Nat.mul_left_comm (3^(j+s))]
    omega
  rw [show i+l+j+(r+s) = (i+r+l)+(j+s) by omega,
      Nat.pow_add 4 (i+l) j, Nat.pow_add 4 i l, Nat.pow_add 3 (i+r+l) (j+s),
      Nat.pow_add 3 (i+r) l]
  calc
    _ = (4^i*4^l)*(4^j*(2*(z-1))) := by ac_rfl
    _ < (4^i*4^l)*(3^(j+s)*(2*(v+1))) :=
        Nat.mul_lt_mul_of_pos_left f (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
    _ = 3^(j+s)*((4^i*4^l)*(2*(v+1))) := by ac_rfl
    _ ≤ 3^(j+s)*((3^(i+r)*3^l)*(y+1)^2) := Nat.mul_le_mul_left _ e
    _ = _ := by ac_rfl

theorem cutoff {y u v z i l j r s : Nat}
    (front : Chain y u i r) (block : Run u v l) (odd : 2 ∣ v+1)
    (back : Chain v z j s) (hz : 3 ≤ z)
    (low : 3^(i+l+j+(r+s))*(y+1)^2 ≤ 4^(i+l+j+1)) : False := by
  have h := avoid front block odd back
  have hh := Nat.mul_le_mul_left (4^(i+l+j)) (show 4 ≤ 2*(z-1) by omega)
  rw [Nat.pow_succ 4 (i+l+j)] at low
  omega
end DX
#print axioms DX.cover
#print axioms DX.avoid
#print axioms DX.cutoff
