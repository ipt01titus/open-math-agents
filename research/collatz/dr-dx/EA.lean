import DZ
namespace EA
def bit (a : Nat) : Nat := if a = 1 then 1 else 0
def rises : List Nat → Nat
 | [] => 0
 | a::w => bit a + rises w
def first : List Nat → Nat
 | [] => 0
 | a::w => if a = 1 then 1 + first w else 0
def longest : List Nat → Nat
 | [] => 0
 | a::w => max (first (a::w)) (longest w)

theorem sizes (w : List Nat) : first w ≤ longest w ∧ longest w ≤ rises w := by
  induction w with
  | nil => simp [first, longest, rises]
  | cons a w ih =>
    by_cases h : a = 1 <;> simp only [longest, first, rises, bit, h, if_true, if_false] <;> omega

theorem add (p q : List Nat) : rises (p++q) = rises p + rises q := by
  induction p with
  | nil => simp [rises]
  | cons a p ih => simp only [List.cons_append, rises, ih, Nat.add_assoc]

theorem boundary (p q : List Nat) (hq : first q = 0) :
    first (p++q) = first p ∧ longest (p++q) = max (longest p) (longest q) := by
  induction p with
  | nil => simp [first, longest, hq]
  | cons a p ih =>
    simp only [List.cons_append, longest, first, ih.1, ih.2]
    exact ⟨True.intro, by omega⟩

-- Exact exponents, no 1 at either endpoint or in the interior.
inductive Path : Nat → List Nat → Nat → Prop
 | nil (x : Nat) (hx : 3 ≤ x) (ox : 2 ∣ x+1) : Path x [] x
 | step {x y z a : Nat} {w : List Nat}
   (hx : 3 ≤ x) (ox : 2 ∣ x+1) (ha : 1 ≤ a)
   (eq : 2^a*y = 3*x+1) (t : Path y w z) : Path x (a::w) z

variable {x y z : Nat} {w : List Nat}
theorem start (h : Path x w z) : 3 ≤ x ∧ 2 ∣ x+1 := by
  cases h with
  | nil _ hx ox => exact ⟨hx,ox⟩
  | step hx ox _ _ _ => exact ⟨hx,ox⟩

theorem chain (h : Path x w z) : DX.Chain x z w.length (rises w) := by
  induction h with
  | nil => exact DX.Chain.nil _
  | @step x y z a w hx _ ha eq t ih =>
    rw [List.length_cons, Nat.add_comm w.length 1]
    exact DX.Chain.cons (DX.cover x y a hx (start t).1 ha eq) ih

theorem initial (h : Path x w z) :
    ∃ v j s, DX.Run x v (first w) ∧ 2 ∣ v+1 ∧ DX.Chain v z j s ∧
      first w+j=w.length ∧ first w+s=rises w := by
  induction h with
  | nil x hx ox => exact ⟨x,0,0,DX.Run.nil _,ox,DX.Chain.nil _,rfl,rfl⟩
  | @step x y z a w hx ox ha eq t ih =>
    by_cases e : a = 1
    · subst a
      obtain ⟨v,j,s,b,o,c,hj,hs⟩ := ih
      refine ⟨v,j,s,DX.Run.cons eq b,o,c,?_⟩
      simp only [first, rises, bit, if_true, List.length_cons]
      omega
    · have h := Path.step hx ox ha eq t
      refine ⟨x,_,_,?_,ox,chain h,?_⟩
      · rw [show first (a::w) = 0 by simp [first,e]]
        exact DX.Run.nil _
      · simp [first,e]

theorem extract (h : Path x w z) :
    ∃ u v i j r s, DX.Chain x u i r ∧ DX.Run u v (longest w) ∧
      2 ∣ v+1 ∧ DX.Chain v z j s ∧ i+longest w+j=w.length ∧ r+longest w+s=rises w := by
  induction h with
  | nil x hx ox => exact ⟨x,x,0,0,0,0,DX.Chain.nil _,DX.Run.nil _,ox,DX.Chain.nil _,rfl,rfl⟩
  | @step x y z a w hx ox ha eq t ih =>
    by_cases e : longest w ≤ first (a::w)
    · obtain ⟨v,j,s,b,o,c,hj,hs⟩ := initial (Path.step hx ox ha eq t)
      rw [show longest (a::w) = first (a::w) by rw [longest]; omega]
      exact ⟨x,v,0,j,0,s,DX.Chain.nil _,b,o,c,by omega,by omega⟩
    · obtain ⟨u,v,i,j,r,s,f,b,o,c,hi,hr⟩ := ih
      rw [show longest (a::w) = longest w by rw [longest]; omega]
      refine ⟨u,v,1+i,j,bit a+r,s,DX.Chain.cons (DX.cover x y a hx (start t).1 ha eq) f,b,o,c,?_⟩
      rw [List.length_cons, rises]
      omega

theorem bound (h : Path x w z) :
    4^w.length*(2*(z-1)) < 3^(w.length+(rises w-longest w))*(x+1)^2 := by
  obtain ⟨u,v,i,j,r,s,f,b,o,c,hi,hr⟩ := extract h
  have g := DX.avoid f b o c
  rw [hi, show r+s = rises w-longest w by omega] at g
  exact g

def test (x B : Nat) (w : List Nat) : Prop :=
  3^(w.length+B+(rises w-longest w))*(x+1)^2 ≤ 4^(w.length+B+1)

theorem safe {p q : List Nat} {B : Nat}
    (path : Path y p x) (cut : first q = 0)
    (hit : test y B (p++q))
    (large : 4^(q.length+B+1) ≤ 2*(x-1)*3^(q.length+B+rises q)) :
    longest p < longest q ∧ test x B q := by
  unfold test at hit
  rw [List.length_append, add, (boundary p q cut).2] at hit
  exact DZ.split x y p.length q.length (rises p) (rises q) (longest p) (longest q) B
    (sizes p).2 (sizes q).2 (chain path) (bound path) hit large

end EA
#print axioms EA.bound
#print axioms EA.safe

namespace EA
-- Full list including possible visits to 1.
inductive Trace : Nat → List Nat → Nat → Prop
 | nil (x : Nat) (hx : 1 ≤ x) (ox : 2 ∣ x+1) : Trace x [] x
 | step {x y z a : Nat} {w : List Nat}
   (hx : 1 ≤ x) (ox : 2 ∣ x+1) (ha : 1 ≤ a)
   (eq : 2^a*y = 3*x+1) (t : Trace y w z) : Trace x (a::w) z

variable {x z : Nat} {w : List Nat}
theorem ends (h : Trace x w z) : 1 ≤ z ∧ 2 ∣ z+1 := by
  induction h with
  | nil _ hx ox => exact ⟨hx,ox⟩
  | step _ _ _ _ _ ih => exact ih

theorem above (h : Trace x w z) (hz : z ≠ 1) : Path x w z := by
  induction h with
  | nil x hx ox => exact Path.nil x (by omega) ox
  | @step x y z a w hx ox ha eq t ih =>
    have hy := (start (ih hz)).1
    have le := Nat.mul_le_mul_right y (show 2^1 ≤ 2^a from Nat.pow_le_pow_right (by decide) ha)
    change 2*y ≤ 2^a*y at le
    exact Path.step (by omega) ox ha eq (ih hz)

theorem one (h : Trace x w z) (ok : test x 0 w) : z = 1 := by
  apply Classical.byContradiction
  intro hn
  have g := bound (above h hn)
  have he := ends h
  have le := Nat.mul_le_mul_left (4^w.length) (show 4 ≤ 2*(z-1) by omega)
  unfold test at ok
  rw [Nat.add_zero, Nat.pow_succ 4 w.length] at ok
  omega

def C (n : Nat) := if n%2=0 then n/2 else 3*n+1
def iter : Nat → Nat → Nat
 | 0,n => n
 | k+1,n => iter k (C n)

theorem halve (k n m : Nat) : iter (k+m) (2^k*n) = iter m n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_add, iter, Nat.pow_succ, Nat.mul_right_comm (2^k) 2 n]
    have ce (v : Nat) : C (v*2) = v := by
      unfold C
      split <;> omega
    rw [ce, ih]

theorem ordinary (h : Trace x w z) : iter (w.length+w.sum) x = z := by
  induction h with
  | nil => rfl
  | @step x y z a w hx ox ha eq t ih =>
    have ce : C x = 3*x+1 := by
      unfold C
      split <;> omega
    rw [List.length_cons, List.sum_cons,
        show w.length+1+(a+w.sum) = (a+(w.length+w.sum))+1 by omega,
        iter, ce, ← eq, halve, ih]

theorem certificate (h : Trace x w z) (ok : test x 0 w) :
    iter (w.length+w.sum) x = 1 := (ordinary h).trans (one h ok)

end EA
#print axioms EA.certificate

namespace EA

theorem strip (n : Nat) (hn : 1 ≤ n) : ∃ k y : Nat, 1 ≤ y ∧ 2 ∣ y+1 ∧ 2^k*y=n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : 2 ∣ n+1
    · exact ⟨0,n,hn,h,by simp⟩
    · obtain ⟨k,y,hy,oy,e⟩ := ih (n/2) (by omega) (by omega)
      refine ⟨k+1,y,hy,oy,?_⟩
      rw [Nat.pow_succ, Nat.mul_right_comm (2^k) 2 y, e]
      omega

theorem total (m x : Nat) (hx : 1 ≤ x) (ox : 2 ∣ x+1) :
    ∃ w z, Trace x w z ∧ w.length=m := by
  induction m generalizing x with
  | zero => exact ⟨[],x,Trace.nil x hx ox,rfl⟩
  | succ m ih =>
    obtain ⟨k,y,hy,oy,e⟩ := strip ((3*x+1)/2) (by omega)
    obtain ⟨w,z,t,hw⟩ := ih y hy oy
    refine ⟨(k+1)::w,z,Trace.step hx ox (by omega) ?_ t,by simp [hw]⟩
    rw [Nat.pow_succ, Nat.mul_right_comm (2^k) 2 y, e]
    omega

-- One remaining sufficient hypothesis. It includes no assumption about terminal values.
theorem sufficient
    (progress : ∀ x : Nat, 1 ≤ x → 2 ∣ x+1 →
      ∃ m : Nat, ∀ w z, Trace x w z → w.length=m → test x 0 w)
    (n : Nat) (hn : 1 ≤ n) : ∃ t, iter t n = 1 := by
  obtain ⟨k,x,hx,ox,e⟩ := strip n hn
  obtain ⟨m,hm⟩ := progress x hx ox
  obtain ⟨w,z,h,hw⟩ := total m x hx ox
  exact ⟨k+(w.length+w.sum),by rw [← e, halve]; exact certificate h (hm w z h hw)⟩

example : test 7 5 [1,1,2,3,4] := by unfold test; decide
example : ¬ test 11 5 [1,2,3,4] := by unfold test; decide
example : 4^(4+5+1) ≤ 2*(11-1)*3^(4+5+rises [1,2,3,4]) := by decide
end EA
#print axioms EA.total
#print axioms EA.sufficient

namespace EA

theorem iter_add (n i j : Nat) : iter (i+j) n = iter j (iter i n) := by
  induction i generalizing n with
  | zero => simp [iter]
  | succ i ih => rw [Nat.succ_add, iter, ih]; rfl

def small (n : Nat) : Prop := n = 1 ∨ n = 2 ∨ n = 4
theorem cycle (t : Nat) : small (iter t 1) := by
  induction t with
  | zero => exact Or.inl rfl
  | succ t ih =>
    rw [iter_add, iter, iter]
    rcases ih with h|h|h <;> rw [h] <;> unfold small C <;> decide

theorem after_hit {n t i : Nat} (hit : iter t n = 1) (le : t ≤ i)
    (odd : 2 ∣ iter i n+1) : iter i n = 1 := by
  have sm : small (iter i n) := by
    rw [show i=t+(i-t) by omega, iter_add, hit]
    exact cycle _
  unfold small at sm
  omega

theorem count_bound {x w z n t} (h : Trace x w z) (hit : iter t n = 1)
    (i : Nat) (atx : iter i n = x) : rises w ≤ t-i := by
  induction h generalizing i with
  | nil => simp [rises]
  | @step x y z a w hx ox ha eq tail ih =>
    have oy : 2 ∣ y+1 := by
      cases tail with
      | nil _ _ o => exact o
      | step _ o _ _ _ => exact o
    have aty : iter (i+(a+1)) n = y := by
      rw [iter_add, atx, iter, show C x = 3*x+1 by unfold C; split <;> omega,
        ← eq]
      exact halve a y 0
    have r := ih (i+(a+1)) aty
    rw [rises,bit]
    split
    next h =>
      subst a
      change 2*y=3*x+1 at eq
      have ne : x ≠ 1 := by omega
      have lt : i < t := by
        apply Nat.lt_of_not_ge
        intro le
        have o : 2 ∣ iter i n+1 := by rw [atx]; exact ox
        exact ne (atx.symm.trans (after_hit hit le o))
      omega
    next => omega

theorem growth (m : Nat) : 3^m*(m+3) ≤ 4^m*3 := by
  induction m with
  | zero => decide
  | succ m ih =>
    have h := Nat.mul_le_mul_left 4 ih
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc (3^m),
        show 3*(m+1+3) = 4*(m+3)-m by omega]
    have g := Nat.mul_le_mul_left (3^m) (show 4*(m+3)-m ≤ 4*(m+3) by omega)
    rw [Nat.mul_left_comm (3^m) 4 (m+3)] at g
    rw [Nat.mul_right_comm (4^m) 4 3, Nat.mul_comm _ 4]
    exact Nat.le_trans g h

theorem necessary {x t : Nat} (hit : iter t x = 1) :
    ∃ m : Nat, ∀ w z, Trace x w z → w.length=m → test x 0 w := by
  let m := 3^t*(x+1)^2
  refine ⟨m, ?_⟩
  intro w z path hw
  have r := count_bound path hit 0 rfl
  unfold test
  rw [hw, Nat.add_zero, Nat.pow_add, Nat.mul_assoc, Nat.pow_succ 4 m]
  have u := Nat.mul_le_mul_right ((x+1)^2)
    (show 3^(rises w-longest w) ≤ 3^t from Nat.pow_le_pow_right (by decide) (by omega))
  have p := Nat.mul_le_mul_left (3^m) (show 3^(rises w-longest w)*(x+1)^2 ≤ m+3 from
    Nat.le_trans u (Nat.le_add_right m 3))
  exact Nat.le_trans p (Nat.le_trans (growth m) (Nat.mul_le_mul_left _ (by decide : 3 ≤ 4)))

end EA
#print axioms EA.necessary

namespace EA
theorem equivalence :
    (∀ n : Nat, 1 ≤ n → ∃ t, iter t n = 1) ↔
    (∀ x : Nat, 1 ≤ x → 2 ∣ x+1 →
      ∃ m : Nat, ∀ w z, Trace x w z → w.length=m → test x 0 w) := by
  constructor
  · intro h x hx _
    obtain ⟨_,hit⟩ := h x hx
    exact necessary hit
  · exact sufficient
end EA
#print axioms EA.equivalence
