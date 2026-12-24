import ELRest
namespace EL
open Leaf EC ED
theorem liftLive (i n t : Nat) (h : live i n 0=1) :
    live i (n+2^i*t) 0=1 := by
  apply (meaning _ _ _).2
  intro j l u
  rw [show 2^i*t=2^j*(2^(i-j)*t) by
    rw [← Nat.mul_assoc,← Nat.pow_add,show j+(i-j)=i by omega],cylinder]
  exact (meaning _ _ _).1 h j l u

theorem tie (t : Nat) :
    let n := 4399+2^31*t
    let m := 4235+2^4*(3^17*t)
    live 31 n 0=1 ∧ EJ.Match n m 31 4 ∧
      27*count 31 n = 17*31+13 ∧ 27*count 4 m = 17*4+13 := by
  intro n m
  have a : live 31 n 0=1 := liftLive _ _ _ (by decide)
  have b : live 4 m 0=1 := liftLive _ _ _ (by decide)
  have c : count 31 n=20 := by unfold n;rw [cylinder];decide
  have d : count 4 m=3 := by unfold m;rw [cylinder];decide
  have g : go 4 m=go 31 n := by
    unfold n m
    rw [affine,affine,show go 4 4235=7148 by decide,show go 31 4399=7148 by decide,
      show count 4 4235=3 by decide,show count 31 4399=20 by decide,← Nat.mul_assoc]
  refine ⟨a,?_,by omega,by omega⟩
  exact credit n 31 m 4 1 (by unfold n;omega) a (by decide) (by omega) (by omega)
    (by omega) (by unfold m;omega) b g
end EL
#print axioms EL.tie
