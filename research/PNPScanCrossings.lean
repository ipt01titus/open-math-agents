import Mathlib
/-! Mixed inputs, crossing transcripts, and one hard input across many cuts. -/
namespace ScanCrossings
open Finset
variable {X M : Type}

abbrev Party (X M : Type) := X → List M → M ⊕ Bool

def action (a b : Party X M) (x y : X) (left : Bool) (hist : List M) :=
  if left then a x hist else b y hist

def Valid (a b : Party X M) (x y : X) (left : Bool) (hist : List M) :
    List M → Bool → Prop
  | [], verdict => action a b x y left hist = .inr verdict
  | m::ms, verdict => action a b x y left hist = .inl m ∧
      Valid a b x y (!left) (m::hist) ms verdict

theorem splice (a b : Party X M) (x y x' y' : X) (side : Bool) (hist ms : List M) (z : Bool) :
    Valid a b x y side hist ms z → Valid a b x' y' side hist ms z →
    Valid a b x y' side hist ms z := by
  induction ms generalizing side hist with
  | nil =>
    intro h h'
    cases side
    · exact h'
    · exact h
  | cons m ms ih =>
    rintro ⟨step,tail⟩ ⟨step',tail'⟩
    refine ⟨?_,ih _ _ tail tail'⟩
    cases side
    · exact step'
    · exact step

theorem distinct_diagonals (a b : Party X M) (code : X → List M)
    (diag : ∀ x, Valid a b x x true [] (code x) false)
    (reject : ∀ x y t, Valid a b x y true [] t false → x=y) : Function.Injective code := by
  intro x y he
  exact reject x y _ (splice a b x x y y true [] (code x) false (diag x) (he ▸ diag y))

variable [Fintype X] [Fintype M]
theorem short_count (t : ℕ) (code : X → List M) (inj : Function.Injective code) :
    (univ.filter (fun x => (code x).length < t)).card ≤ (Fintype.card M + 1)^t := by
  classical
  let S := univ.filter (fun x => (code x).length < t)
  let f : S → Fin t → Option M := fun x j => (code x.val)[j.val]?
  have hf : Function.Injective f := by
    intro x y e
    apply Subtype.ext
    apply inj
    apply List.ext_getElem?
    intro j
    by_cases h : j < t
    · exact congrFun e ⟨j,h⟩
    · have hx : (code x.val).length < t := (mem_filter.mp x.property).2
      have hy : (code y.val).length < t := (mem_filter.mp y.property).2
      simp [List.getElem?_eq_none (by omega : (code x.val).length ≤ j),
        List.getElem?_eq_none (by omega : (code y.val).length ≤ j)]
  have bound := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_coe,Fintype.card_fun,Fintype.card_option,Fintype.card_fin] at bound
  exact bound

theorem one_cut (t : ℕ) (code : X → List M) (inj : Function.Injective code) :
    (Fintype.card X - (Fintype.card M+1)^t) * t ≤ ∑ x, (code x).length := by
  classical
  let long := univ.filter (fun x => ¬ (code x).length < t)
  have short := short_count t code inj
  have partition := card_filter_add_card_filter_not (s := (univ : Finset X)) (fun x => (code x).length < t)
  have size : Fintype.card X - (Fintype.card M + 1)^t ≤ long.card := by
    dsimp [long]
    simp only [card_univ] at partition
    omega
  calc
    _ ≤ long.card*t := Nat.mul_le_mul_right _ size
    _ = ∑ _x ∈ long, t := by simp
    _ ≤ ∑ x ∈ long, (code x).length := sum_le_sum (fun x hx => Nat.le_of_not_gt (mem_filter.mp hx).2)
    _ ≤ _ := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

theorem one_input_many_cuts {C : Type} [Fintype C] [Nonempty X]
    (t : ℕ) (code : C → X → List M) (inj : ∀ c, Function.Injective (code c)) :
    ∃ x, Fintype.card C * ((Fintype.card X - (Fintype.card M+1)^t) * t)
      ≤ Fintype.card X * ∑ c, (code c x).length := by
  classical
  obtain ⟨w,_,best⟩ := exists_max_image (univ : Finset X)
    (fun x => ∑ c, (code c x).length) univ_nonempty
  refine ⟨w,?_⟩
  calc
    _ = ∑ _c : C, (Fintype.card X - (Fintype.card M+1)^t) * t := by simp
    _ ≤ ∑ c, ∑ x, (code c x).length := sum_le_sum (fun c _ => one_cut t (code c) (inj c))
    _ = ∑ x, ∑ c, (code c x).length := sum_comm
    _ ≤ ∑ _x : X, ∑ c, (code c w).length := sum_le_sum (fun x _ => best x (mem_univ x))
    _ = _ := by simp


theorem few_bad_inputs [DecidableEq X] {C : Type} [Fintype C] (t : ℕ) (code : C → X → List M)
    (inj : ∀ c, Function.Injective (code c)) :
    (univ.biUnion (fun c => univ.filter (fun x => (code c x).length < t))).card ≤
      Fintype.card C * (Fintype.card M+1)^t := by
  classical
  calc
    _ ≤ ∑ c, (univ.filter (fun x => (code c x).length < t)).card := card_biUnion_le
    _ ≤ ∑ _c : C, (Fintype.card M+1)^t := sum_le_sum (fun c _ => short_count t _ (inj c))
    _ = _ := by simp

theorem simultaneously {C : Type} [Fintype C] (t : ℕ) (code : C → X → List M)
    (inj : ∀ c, Function.Injective (code c))
    (room : Fintype.card C * (Fintype.card M+1)^t < Fintype.card X) :
    ∃ x, ∀ c, t ≤ (code c x).length := by
  classical
  by_contra! h
  have all : univ.biUnion (fun c => univ.filter (fun x => (code c x).length < t)) = univ := by
    ext x
    simp [h x]
  have bound := few_bad_inputs t code inj
  rw [all,card_univ] at bound
  omega

#print axioms simultaneously

#print axioms distinct_diagonals
#print axioms one_input_many_cuts
end ScanCrossings
