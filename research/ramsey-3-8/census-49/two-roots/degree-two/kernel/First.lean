import WalkProof

/-! Split work at the least available row meeting an initial demand. -/
namespace TwoContacts.Kernel
open Finset RamseyCensus

def initial (r : Pool) (k a : Nat) :=
  let full := 2^r.size - 1
  full ^^^ (hits r k &&& (2^a - 1))

def Branch (j : Fin seven.size) (r : Pool) (k a : Nat) : Prop :=
  ∀ (T : Rows) (f : L → Nat) (i : L), Tracks r T f → Good seven[j] T →
    f i = a → Keeps f [i] (initial r k a) → Result j T

theorem solve_branch {j : Fin seven.size} {d : Book} {r : Pool} {k a : Nat}
    (db : Sound seven[j] d) (valid : Valid seven[j] d r)
    {blocks : Array Nat} {h z : Nat}
    (pass : walk j d r blocks h [a] (initial r k a) (initial r k a) z = true) :
    Branch j r k a := by
  intro T f i track good eq keep
  have nd : [i].Nodup := by simp
  apply walk_sound db valid track good nd keep (needed_of_keeps nd keep)
    (blocks:=blocks) (z:=z) (h:=h)
  simpa only [List.map_cons,List.map_nil,eq] using pass

theorem solve_from_list {j : Fin seven.size} {d : Book} {r : Pool} (k : Fin d.len)
    (db : Sound seven[j] d) (valid : Valid seven[j] d r)
    (nonempty : 0 < weight d k.val) (indices : List Nat)
    (full : ∀ a : Fin r.size, (hits r k.val).testBit a.val = true → a.val ∈ indices)
    (done : ∀ a ∈ indices, Branch j r k.val a) : BaseCoverage j := by
  intro T stable good
  choose q sub using fun i => assign valid (T i) (stable i)
  let f (i : L) := (q i).val
  have track : Tracks r T f := fun i => ⟨(q i).isLt,sub i⟩
  let R := univ.filter (fun i => (hits r k.val).testBit (f i) = true)
  have he : R.Nonempty := by
    obtain ⟨i,_,hi⟩ := (rules db valid track good k [] List.nodup_nil).2
      (by simpa [misses] using nonempty)
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨i,hi,least⟩ := Finset.exists_min_image R f he
  have listed := full (q i) (mem_filter.mp hi).2
  apply done (f i) listed T f i track good rfl
  intro a _
  have lt : f a < r.size := (q a).isLt
  have b : ((hits r k.val).testBit (f a) && decide (f a < f i)) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact (Nat.not_lt_of_ge (least a (mem_filter.mpr ⟨mem_univ _,h.1⟩))) h.2
  simp only [initial,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_two_pow_sub_one,b,
    decide_eq_true lt]
  decide

end TwoContacts.Kernel
