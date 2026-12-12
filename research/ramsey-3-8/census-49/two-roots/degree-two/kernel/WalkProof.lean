import Selection
import Permute
import Tree

/-! Any full assignment follows some checked path. No assumption on the
order of the seven rows, and no distinctness of the row values, is used. -/
namespace TwoContacts.Kernel
open Finset RamseyCensus

def Keeps (f : L → Nat) (I : List L) (c : Nat) : Prop :=
  ∀ i ∉ I, c.testBit (f i) = true

def Needed (f : L → Nat) (I : List L) (w : Nat) : Prop :=
  I.length < 7 → ∃ i ∉ I, w.testBit (f i) = true

lemma needed_of_keeps {f : L → Nat} {I : List L} {c : Nat}
    (nd : I.Nodup) (h : Keeps f I c) : Needed f I c := by
  intro sm
  have lt : I.toFinset.card < (univ : Finset L).card := by
    rw [List.toFinset_card_of_nodup nd,card_univ,Fintype.card_fin]
    exact sm
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
  have hi' : i ∉ I := by simpa using hi
  exact ⟨i,hi',h i hi'⟩

lemma preserve_bit {a b k : Nat} (h : a.testBit k = true) (ne : k ≠ b) :
    (removeBit a b).testBit k = true := by
  simp [removeBit,Nat.testBit_xor,Nat.testBit_and,h,Ne.symm ne]

def Result (j : Fin seven.size) (T : Rows) : Prop :=
  ∃ ms ∈ family j, ∀ U A, Feasible seven[j] T U A → Covered ms U

variable {j : Fin seven.size} {d : Book} {r : Pool} {T : Rows} {f : L → Nat}

theorem walk_sound (db : Sound seven[j] d) (valid : Valid seven[j] d r)
    (track : Tracks r T f) (good : Good seven[j] T) {blocks : Array Nat}
    {h c w z : Nat} {I : List L} (nd : I.Nodup) (kc : Keeps f I c) (nw : Needed f I w)
    (acc : walk j d r blocks h (I.map f) c w z = true) : Result j T := by
  induction h generalizing I c w z with
  | zero => simp [walk] at acc
  | succ h ih =>
    simp only [walk] at acc
    split at acc
    · simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.length_map] at acc
      obtain ⟨i,_,b⟩ := nw acc.1
      rw [acc.2] at b
      simp at b
    split at acc
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at acc
      obtain ⟨⟨idx,tight⟩,next⟩ := acc
      have all := (rules db valid track good ⟨_,idx⟩ I nd).1 tight
      refine ih nd ?_ ?_ next
      · intro i hi
        rw [Nat.testBit_and,kc i hi,all i hi]
        rfl
      · intro lt
        obtain ⟨i,hi,b⟩ := nw lt
        exact ⟨i,hi,by rw [Nat.testBit_and,b,all i hi]; rfl⟩
    split at acc
    · simp only [Bool.and_eq_true,decide_eq_true_eq,List.length_map] at acc
      obtain ⟨⟨idx,need⟩,next⟩ := acc
      obtain ⟨i,hi,b⟩ := (rules db valid track good ⟨_,idx⟩ I nd).2 need
      refine ih nd kc ?_ next
      intro _
      exact ⟨i,hi,by rw [Nat.testBit_and,kc i hi,b]; rfl⟩
    split at acc
    · simp only [Bool.and_eq_true] at acc
      let a := (z >>> 3) % 128
      by_cases existsIndex : ∃ i ∉ I, f i = a
      · obtain ⟨i,hi,eq⟩ := existsIndex
        have fresh : (i::I).Nodup := List.nodup_cons.mpr ⟨hi,nd⟩
        have keep : Keeps f (i::I) c :=
          fun v hv => kc v (fun mem => hv (List.mem_cons_of_mem _ mem))
        apply ih fresh keep (needed_of_keeps fresh keep) (z := z >>> 32)
        rw [List.map_cons,eq]
        exact acc.1
      · have diff (i : L) (hi : i ∉ I) : f i ≠ a := fun e => existsIndex ⟨i,hi,e⟩
        refine ih nd (fun i hi => preserve_bit (kc i hi) (diff i hi)) ?_ acc.2
        intro lt
        obtain ⟨i,hi,b⟩ := nw lt
        exact ⟨i,hi,preserve_bit b (diff i hi)⟩
    split at acc
    · simp only [Bool.and_eq_true,beq_iff_eq,List.length_map] at acc
      obtain ⟨e,rep⟩ := repacked track I nd acc.1
      obtain ⟨ms,hm,hit⟩ := accepted_sound db rep acc.2
      exact ⟨ms,hm,fun U A ok => hit U _ (relabel_feasible ok e)⟩
    exact ih nd kc nw acc

def BaseCoverage (j : Fin seven.size) : Prop :=
  ∀ T : Rows, (∀ i, Stable seven[j] (T i)) → Good seven[j] T → Result j T

theorem solve_base (db : Sound seven[j] d) (valid : Valid seven[j] d r)
    {blocks : Array Nat} {z h : Nat} (pass : verified j d r blocks z h = true) :
    BaseCoverage j := by
  intro T stable good
  choose q sub using fun i => assign valid (T i) (stable i)
  let f (i : L) := (q i).val
  have track : Tracks r T f := fun i => ⟨(q i).isLt,sub i⟩
  have keep : Keeps f [] (2^r.size - 1) := by
    intro i _
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (q i).isLt
  exact walk_sound db valid track good List.nodup_nil keep
    (needed_of_keeps List.nodup_nil keep) pass

#print axioms solve_base
end TwoContacts.Kernel
