import Mathlib

/-! A satisfying assignment to the reverse encoding contains one-hot states at
every boundary. The transition implications force those states to be precisely
the unique trajectory of the given word. -/
namespace ScanReverseTrace

abbrev Q := Fin 3
def One (bits : Q → Bool) := ∃! q, bits q = true
def Gates (f : Q → Bool → Q) (b : Bool) (x y : Q → Bool) :=
  ∀ q bit, x q = true → bit=b → y (f q bit) = true

theorem one_clauses (bits : Q → Bool) : One bits ↔
    (bits 0 = true ∨ bits 1 = true ∨ bits 2 = true) ∧
    ¬(bits 0 = true ∧ bits 1 = true) ∧ ¬(bits 0 = true ∧ bits 2 = true) ∧
    ¬(bits 1 = true ∧ bits 2 = true) := by
  have general : ∀ a b c : Bool, (∃! q : Q, (if q=0 then a else if q=1 then b else c) = true) ↔
    (a=true ∨ b=true ∨ c=true) ∧ ¬(a=true ∧ b=true) ∧ ¬(a=true ∧ c=true) ∧ ¬(b=true ∧ c=true) := by unfold ExistsUnique; decide
  rw [← general]
  have extb : bits = (fun q => if q=0 then bits 0 else if q=1 then bits 1 else bits 2) := by
    funext q; fin_cases q <;> simp
  change (∃! q, bits q = true) ↔ _
  conv_lhs => rw [extb]

def trace (bits : ℕ → Q → Bool) (i : ℕ) (layers : List ((Q → Bool → Q) × Bool)) : Prop :=
  match layers with
  | [] => One (bits i)
  | (f,b)::ls => One (bits i) ∧ Gates f b (bits i) (bits (i+1)) ∧ trace bits (i+1) ls

def run (q : Q) : List ((Q → Bool → Q) × Bool) → Q
  | [] => q
  | (f,b)::ls => run (f q b) ls

theorem forced (bits : ℕ → Q → Bool) (i : ℕ) (ls : List ((Q → Bool → Q) × Bool))
    (q : Q) (h : trace bits i ls) (hq : bits i q = true) :
    ∀ r, bits (i+ls.length) r = true ↔ r=run q ls := by
  induction ls generalizing i q with
  | nil =>
    obtain ⟨s,_,unique⟩ := h
    intro r
    simp only [List.length_nil,Nat.add_zero,run]
    exact ⟨fun hr => (unique r hr).trans (unique q hq).symm,fun e => e ▸ hq⟩
  | cons p ls ih =>
    rcases p with ⟨f,b⟩
    obtain ⟨_,hg,ht⟩ := h
    have e : i+((f,b)::ls).length = (i+1)+ls.length := by simp; omega
    rw [e]
    exact ih (i+1) (f q b) ht (hg q b hq rfl)

def visit (q : Q) : List ((Q → Bool → Q) × Bool) → ℕ → Q
  | [], _ => q
  | _::_, 0 => q
  | (f,b)::ls, i+1 => visit (f q b) ls i

theorem realized (ls : List ((Q → Bool → Q) × Bool)) (q : Q) (i : ℕ)
    (bits : ℕ → Q → Bool)
    (h : ∀ j r, bits (i+j) r = decide (r=visit q ls j)) : trace bits i ls := by
  have first : One (bits i) := by
    have v : visit q ls 0 = q := by cases ls <;> rfl
    have eqn (r : Q) := h 0 r
    simp [v] at eqn
    exact ⟨q,by simp [eqn],fun r hr => by simpa [eqn] using hr⟩
  induction ls generalizing q i with
  | nil => exact first
  | cons p ls ih =>
    rcases p with ⟨f,b⟩
    have tail (j r) : bits (i+1+j) r = decide (r=visit (f q b) ls j) := by
      rw [show i+1+j = i+(j+1) by omega]
      exact h (j+1) r
    refine ⟨first,?_,?_⟩
    · intro r bit hr hb
      have er : r=q := by
        have e := h 0 r
        change bits (i+0) r = decide (r=q) at e
        simpa [hr] using e.symm
      subst r
      subst bit
      have v : visit (f q b) ls 0 = f q b := by cases ls <;> rfl
      simpa [v] using tail 0 (f q b)
    · apply ih (f q b) (i+1) tail
      have v : visit (f q b) ls 0 = f q b := by cases ls <;> rfl
      refine ⟨f q b,?_,?_⟩
      · simpa [v] using tail 0 (f q b)
      · intro r hr
        have h0 := tail 0 r
        simpa [v,hr] using h0.symm

#print axioms one_clauses
#print axioms forced
#print axioms realized
end ScanReverseTrace
