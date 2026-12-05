import Mathlib

/-! Sorting a transcript by address and chronological identifier lets a local
adjacency test check all read and write events. The original execution has the
same per-address traces as the routed sequence. -/
namespace ScanMemoryTrace

variable {V : Type*}
variable (key : ℕ → ℕ) (rd wr : ℕ → V)

def trace (mem : ℕ → V) : List ℕ → Prop
  | [] => True
  | i::xs => rd i = mem (key i) ∧ trace (Function.update mem (key i) (wr i)) xs

def chain (rd wr : ℕ → V) (v : V) : List ℕ → Prop
  | [] => True
  | i::xs => rd i = v ∧ chain rd wr (wr i) xs

def group (k : ℕ) (xs : List ℕ) := xs.filter (fun i => decide (key i=k))

theorem per_key (xs : List ℕ) (mem : ℕ → V) :
    trace key rd wr mem xs ↔ ∀ k, chain rd wr (mem k) (group key k xs) := by
  induction xs generalizing mem with
  | nil => simp [trace,group,chain]
  | cons i xs ih =>
    rw [trace,ih]
    constructor
    · rintro ⟨hi,ht⟩ k
      by_cases e : key i=k
      · subst k
        simpa [group,chain,hi] using ht (key i)
      · simpa [group,e,Function.update_of_ne (Ne.symm e)] using ht k
    · intro h
      have atKey := h (key i)
      simp [group,chain] at atKey
      refine ⟨atKey.1,?_⟩
      intro k
      by_cases e : key i=k
      · subst k
        simpa [group] using atKey.2
      · simpa [group,e,Function.update_of_ne (Ne.symm e)] using h k

def prevValue (base : ℕ → V) (prev : Option ℕ) (k : ℕ) : V :=
  match prev with
  | none => base k
  | some i => if key i = k then wr i else base k

def adjacent (base : ℕ → V) : Option ℕ → List ℕ → Prop
  | _, [] => True
  | prev, i::xs => rd i = prevValue key wr base prev (key i) ∧ adjacent base (some i) xs

theorem local_reads (xs : List ℕ) (ordered : xs.Pairwise (fun i j => key i ≤ key j))
    (base mem : ℕ → V) (prev : Option ℕ)
    (earlier : ∀ a ∈ prev, ∀ b ∈ xs, key a ≤ key b)
    (init : ∀ b ∈ xs, mem (key b) = prevValue key wr base prev (key b)) :
    trace key rd wr mem xs ↔ adjacent key rd wr base prev xs := by
  induction xs generalizing mem prev with
  | nil => rfl
  | cons i xs ih =>
    obtain ⟨hi,ht⟩ := List.pairwise_cons.mp ordered
    rw [trace,adjacent,init i (by simp)]
    apply and_congr_right
    intro _
    apply ih ht
    · intro a ha b hb
      have : a=i := by simpa [eq_comm] using ha
      simpa [this] using hi b hb
    · intro b hb
      by_cases e : key b=key i
      · simp [e,prevValue]
      · rw [Function.update_of_ne e,init b (by simp [hb])]
        simp only [prevValue, if_neg (Ne.symm e)]
        cases prev with
        | none => rfl
        | some a =>
          have prior := earlier a (by simp) i (by simp)
          have next := hi b hb
          have neq : key a ≠ key b := by omega
          simp [neq]

theorem sorted_replay (source out : List ℕ) (base : ℕ → V) (perm : source.Perm out)
    (chron : source.Pairwise (· ≤ ·))
    (timestamps : ∀ k, (group key k out).Pairwise (· ≤ ·))
    (ordered : out.Pairwise (fun i j => key i ≤ key j)) :
    trace key rd wr base source ↔ adjacent key rd wr base none out := by
  have same (k) : group key k source = group key k out :=
    (perm.filter _).eq_of_pairwise' (chron.filter _) (timestamps k)
  rw [← local_reads key rd wr out ordered base base none (by simp) (by simp [prevValue])]
  simp_rw [per_key, same]

#print axioms per_key
#print axioms local_reads
#print axioms sorted_replay
end ScanMemoryTrace
