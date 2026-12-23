import Std
namespace DK
def it (f : Nat → Nat) (x : Nat) : Nat → Nat
 | 0 => x
 | t+1 => f (it f x t)

theorem add (f : Nat → Nat) (x a b : Nat) :
    it f x (a+b) = it f (it f x a) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.add_succ, it, it, ih]

theorem transfer (f : Nat → Nat) (x y : Nat)
    (period : it f 1 3 = 1)
    (h : ∀ z, 0<z → z<x → ∃ j, it f z j = 1)
    (bad : ∀ j, it f x j ≠ 1) (a b : Nat) (hy : 0<y)
    (eq : it f x a = it f y b) : x ≤ y := by
  apply Nat.le_of_not_gt
  intro small
  obtain ⟨j,hj⟩ := h y hy small
  have rep : ∀ t, it f 1 (3*t) = 1 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [Nat.mul_succ, add, ih, period]
  apply bad (a+(j+3*b-b))
  rw [add, eq, ← add, show b+(j+3*b-b)=j+3*b by omega, add, hj, rep]

def T (x : Nat) := if x%2=0 then x/2 else (3*x+1)/2

-- A witness in each residue class used by the depth-two inverse test.
theorem inverse (x : Nat) (hx : x > 0) :
    ∃ b j : Nat, 0 < b ∧ j ≤ 3 ∧ it T b j = x ∧
    9*b ≤ (if x%9=8 then 4*x else if x%3=2 then 6*x
           else if x%9=4 then 8*x else 9*x) := by
  by_cases a : x%9=8
  · refine ⟨(4*x-5)/9, 2, ?_⟩
    simp only [it,T,a,if_true]
    split <;> split <;> omega
  by_cases c : x%3=2
  · refine ⟨(2*x-1)/3, 1, ?_⟩
    simp only [it,T,a,c,if_true,if_false]
    split <;> omega
  by_cases d : x%9=4
  · refine ⟨(8*x-5)/9, 3, ?_⟩
    simp only [it,T,a,c,d,show (4:Nat) ≠ 8 by decide,if_false,if_true]
    split <;> split <;> split <;> omega
  exact ⟨x,0,hx,by decide,rfl,by simp [a,c,d]⟩
#print axioms transfer
#print axioms inverse

theorem deadline (n H t j b z r : Nat)
    (ht : t ≤ H) (hj : j ≤ 62) (hr : r ≤ 3) (hz : 0 < z)
    (eq : it T z r = it T (it T n t) j)
    (hb : z ≤ b) (small : 100000*b ≤ 99716*n + 6014000)
    (floorN : 2^71 ≤ n) :
    ∃ c a d, 0<c ∧ c<n ∧ a≤H+62 ∧ d≤3 ∧ it T n a = it T c d := by
  refine ⟨z,t+j,r,hz,by omega,by omega,hr,?_⟩
  rw [add,eq]
#print axioms deadline
end DK
