import Std
namespace EG
theorem choice (x : Nat) (u : x%3≠0) :
    (∃ e : Nat, e≤3 ∧ ∃ v : Nat, 3*v+1=2^(e+1)*x ∧ v%3≠0) ∧
    (∃ e : Nat, e≤3 ∧ ∃ v : Nat, 3*v+1=2^(e+1)*x ∧ v%3≠2) := by
  have sm : ∀ a : Nat, a<9 → a%3≠0 →
      (∃ e : Nat, e≤3 ∧ (2^(e+1)*a)%9 ∈ [4,7]) ∧
      (∃ e : Nat, e≤3 ∧ (2^(e+1)*a)%9 ∈ [1,4]) := by
    intro a ha hu
    have d : a=1 ∨ a=2 ∨ a=4 ∨ a=5 ∨ a=7 ∨ a=8 := by omega
    rcases d with d|d|d|d|d|d <;> subst a <;> constructor <;>
      first | exact ⟨0,by decide,by decide⟩ | exact ⟨1,by decide,by decide⟩ |
              exact ⟨2,by decide,by decide⟩ | exact ⟨3,by decide,by decide⟩
  obtain ⟨⟨e,he,b⟩,⟨f,hf,c⟩⟩ := sm (x%9) (by omega) (by omega)
  have r (i : Nat) : (2^(i+1)*(x%9))%9=(2^(i+1)*x)%9 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rw [r] at b c
  simp at b c
  exact ⟨⟨e,he,(2^(e+1)*x)/3,by omega,by omega⟩,
    ⟨f,hf,(2^(f+1)*x)/3,by omega,by omega⟩⟩
end EG
#print axioms EG.choice
