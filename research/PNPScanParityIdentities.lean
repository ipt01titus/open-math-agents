import Mathlib
/-! Polynomial identities used by a degree-three polynomial-calculus certificate.
The ring may itself be a polynomial ring. The symbols are unrestricted. -/
namespace ScanParityIdentities
variable {R : Type} [CommRing R] [CharP R 2]
private theorem two_zero : (2:R)=0 := CharP.cast_eq_zero R 2
private theorem four_zero : (4:R)=0 := by
  calc (4:R) = 2+2 := by norm_num
       _ = 0 := by simp [two_zero (R:=R)]
private theorem three_one : (3:R)=1 := by
  calc (3:R) = 2+1 := by norm_num
       _ = 1 := by simp [two_zero (R:=R)]
macro "parity_ring" : tactic => `(tactic| (ring_nf <;> simp [two_zero,three_one,four_zero]))

theorem backwards (d e x : R) :
    d*(1+x)*(1+e) + d*x*(1+e) + d*e = d := by parity_ring

theorem partition (z o d : R) :
    (1+z)*(1+o)*(1+d) + z*o + z*d + o*d + (z*o)*d + d = 1+z+o := by parity_ring

theorem begin_odd (z o : R) : (1+z)*o + z*o = o := by parity_ring

theorem dest_even (t z o : R) : t*(1+z) + t*(1+z+o) = t*o := by parity_ring

theorem dest_dead (t d : R) : t*(1+d) + t*d = t := by parity_ring

theorem middle (z o x a : R) :
    z*(1+x)*a + z*x*(1+a) + o*(1+x)*(1+a) + o*x*a +
      (1+z+o)*a + (1+z+o)*x = a+o+x := by parity_ring

theorem reset (z o x a : R) :
    z*(1+x)*a + z*x*a + o*(1+x)*a + o*x*a + (1+z+o)*a = a := by parity_ring

theorem bad_even (z o x : R) :
    z*x + o*(1+x) + (1+z+o)*x = o+x := by parity_ring

theorem bad_odd (z o x : R) :
    z*(1+x) + o*x + (1+z+o)*(1+x) = 1+o+x := by parity_ring

def rows (a : R) : List (R × R) → List R
  | [] => []
  | (x,b)::t => (a+x+b)::rows b t

theorem telescope (a : R) (xs : List (R × R)) :
    (rows a xs).sum = a+(xs.map Prod.fst).sum+(xs.map Prod.snd).getLastD a := by
  induction xs generalizing a with
  | nil => simp [rows,CharTwo.add_self_eq_zero]
  | cons h t ih =>
    rcases h with ⟨x,b⟩
    simp only [rows,List.sum_cons,ih,List.map_cons,List.getLastD_cons]
    parity_ring

theorem cancel_words (xs ys : List R) (hp : xs.Perm ys) : xs.sum + ys.sum = 0 := by
  rw [hp.sum_eq,CharTwo.add_self_eq_zero]

#print axioms backwards
#print axioms partition
#print axioms middle
#print axioms telescope
#print axioms cancel_words
end ScanParityIdentities
