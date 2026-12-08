import Mathlib

/-! Local Boolean and counting identities for the scanner lifts. -/
namespace ScanSyndromeImmunity

def offsetA (a : Bool) : Bool × Bool := (!a, false)
def offsetB (b : Bool) : Bool × Bool := (false, !b)

/-- Only a pair of accepting cores requests the same suffix syndrome. -/
theorem commonOffset (a b : Bool) : offsetA a = offsetB b ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide

def symbol (a b c : Bool) : Bool × Bool := (xor a c, xor b c)

/-- Fixing the third raw bit gives a bijection from the other two to the symbol. -/
theorem encodeSymbol (u v c : Bool) : symbol (xor u c) (xor v c) c = (u,v) := by
  cases u <;> cases v <;> cases c <;> decide

theorem decodeSymbol (a b c : Bool) :
    (xor (symbol a b c).1 c, xor (symbol a b c).2 c) = (a,b) := by
  cases a <;> cases b <;> cases c <;> decide

/-- Two remaining selector types, in any of the three pairs, realize any syndrome. -/
theorem twoTypes (p q : Bool) :
    (∃ a b, symbol a b false = (p,q)) ∧
    (∃ a c, symbol a false c = (p,q)) ∧
    (∃ b c, symbol false b c = (p,q)) := by
  cases p <;> cases q <;> decide

theorem halfGap (h : ℕ) :
    h+3*(h+1) = 2*(2*(h+1)-1)+1 := by omega

theorem exactSlack (h l : ℕ) : 2*(h+3*l) = 3*(2*l)+2*h := by omega

/-- The unique spare primary parity and secondary parity required by a core. -/
theorem uniqueLast (p v g : Bool) :
    ∃! z : Bool × Bool, xor p z.1 = false ∧ xor v z.2 = g := by
  refine ⟨(p, xor v g), ?_, ?_⟩
  · cases p <;> cases v <;> cases g <;> decide
  · rintro ⟨a,b⟩ hz
    cases p <;> cases v <;> cases g <;> cases a <;> cases b <;> simp_all

theorem guardCondition (a b v : Bool) :
    (v = a ∧ v = b ∧ v = true) ↔ (v = true ∧ a = true ∧ b = true) := by
  cases a <;> cases b <;> cases v <;> decide

/-- Agreement and the two marginal counts recover the intersection count. -/
theorem agreementRecover (n00 n01 n10 n11 : ℕ) :
    (n00+n11)+(n10+n11)+(n01+n11) = (n00+n01+n10+n11)+2*n11 := by omega

theorem liftMultiplicity (h : ℕ) :
    (2:ℕ)^(h+1)*2^h = 2^(2*h+1) := by
  rw [← pow_add]
  congr 1
  omega

/-- Excess is the number of collisions minus the number of uncovered points. -/
theorem excessIdentity (onlyA onlyB both uncovered : ℤ) :
    (onlyA+both)+(onlyB+both)-(onlyA+onlyB+both+uncovered) = both-uncovered := by ring

theorem zeroChildren (e₀ e₁ : ℤ) (parent : 0 ≤ e₀+e₁)
    (h₀ : e₀ ≤ 0) (h₁ : e₁ ≤ 0) : e₀ = 0 ∧ e₁ = 0 := by omega

end ScanSyndromeImmunity
