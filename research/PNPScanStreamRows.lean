import Mathlib
/-! Width-two pin checks and marked disagreement checks in arbitrary orders.
The input lists contain coordinates. The two sides can visit them in different orders. -/
namespace ScanStreamRows
variable {I : Type}

def pin (x w : I → Bool) : List I → Bool → Bool
  | [], s => s
  | i::is, s => pin x w is (s || (x i != w i))

theorem pin_ok (x w : I → Bool) (is : List I) (s : Bool) :
    pin x w is s = false ↔ s=false ∧ ∀ i ∈ is, x i = w i := by
  induction is generalizing s with
  | nil => simp [pin]
  | cons i is ih => simp [pin,ih,and_assoc]

theorem pins_joint (x y : I → Bool) (a b : List I)
    (ha : ∀ i, i ∈ a) (hb : ∀ i, i ∈ b) :
    (∃ w, pin x w a false = false ∧ pin y w b false = false) ↔ x=y := by
  simp only [pin_ok,true_and]
  constructor
  · rintro ⟨w,ax,by'⟩
    exact funext (fun i => (ax i (ha i)).trans (by' i (hb i)).symm)
  · rintro rfl
    exact ⟨x,fun _ _ => rfl,fun _ _ => rfl⟩

def mark (v : I → Bool) (w : I × Bool → Bool) : List (I × Bool) → Bool → Bool
  | [], s => s
  | j::js, s => mark v w js (s || (w j && (j.2 == v j.1)))

theorem mark_yes (v : I → Bool) (w : I × Bool → Bool) (js : List (I × Bool)) (s : Bool) :
    mark v w js s = true ↔ s=true ∨ ∃ j ∈ js, w j=true ∧ j.2=v j.1 := by
  induction js generalizing s with
  | nil => simp [mark]
  | cons j js ih => simp [mark,ih]; tauto

theorem mark_no (v : I → Bool) (w : I × Bool → Bool) (js : List (I × Bool)) :
    mark v w js false = false ↔ ∀ j ∈ js, w j=true → j.2≠v j.1 := by
  rw [← Bool.not_eq_true,mark_yes]
  constructor
  · intro hn j hj hit eq
    exact hn (Or.inr ⟨j,hj,hit,eq⟩)
  · intro none hit
    rcases hit with h | ⟨j,hj,ok,eq⟩
    · contradiction
    · exact none j hj ok eq

theorem marks_joint [DecidableEq I] (x y : I → Bool) (a b : List (I × Bool))
    (ha : ∀ j, j ∈ a) (hb : ∀ j, j ∈ b) :
    (∃ w, mark x w a false = true ∧ mark y w b false = false) ↔ x≠y := by
  constructor
  · rintro ⟨w,hit,miss⟩ rfl
    obtain ⟨j,_,hj,e⟩ := (mark_yes _ _ _ _).mp hit |>.resolve_left (by decide)
    exact (mark_no _ _ _ |>.mp miss) j (hb j) hj e
  · intro neq
    classical
    obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! h
      exact neq (funext h)
    let w : I × Bool → Bool := fun j => decide (j = (i,x i))
    refine ⟨w,(mark_yes _ _ _ _).mpr (Or.inr ⟨(i,x i),ha _,by simp [w],rfl⟩),?_⟩
    apply (mark_no _ _ _).mpr
    intro j _ hj
    have e : j=(i,x i) := by simpa [w] using hj
    simpa [e] using hi

/-- Two independently encoded sides accept together by sharing a Boolean word. -/
theorem witness_budget {X : Type} [Fintype X] (bits rows : ℕ)
    (amount : Fintype.card X=2^bits) (A B : X → (Fin rows → Bool) → Prop)
    (diagonal : ∀ x, ∃ w, A x w ∧ B x w)
    (sound : ∀ x y w, A x w → B y w → x=y) : bits ≤ rows := by
  classical
  choose witness hw using diagonal
  have inj : Function.Injective witness := by
    intro x y he
    exact sound x y _ (hw x).1 (he ▸ (hw y).2)
  have size := Fintype.card_le_of_injective witness inj
  rw [amount] at size
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by simpa using size)


def parity (y w : I → Bool) : List I → Bool → Bool
  | [], s => s
  | i::is, s => parity y w is (xor s (y i && w i))

def inner (x y : I → Bool) : List I → Bool
  | [] => false
  | i::is => xor (y i && x i) (inner x y is)

theorem parity_eval (y w : I → Bool) (is : List I) (s : Bool) :
    parity y w is s = xor s (inner w y is) := by
  induction is generalizing s with
  | nil => cases s <;> rfl
  | cons i is ih => simp only [parity,inner,ih,Bool.xor_assoc]

theorem pinned_parity (x y : I → Bool) (a b : List I) (all : ∀ i, i ∈ a) :
    (∃ w, pin x w a false = false ∧ parity y w b false = true) ↔ inner x y b = true := by
  constructor
  · rintro ⟨w,ok,ans⟩
    have eq : x=w := funext (fun i => ((pin_ok _ _ _ _).mp ok).2 i (all i))
    simpa [eq,parity_eval] using ans
  · intro h
    exact ⟨x,(pin_ok _ _ _ _).mpr ⟨rfl,fun _ _ => rfl⟩,by simpa [parity_eval] using h⟩

#print axioms pinned_parity

#print axioms pins_joint
#print axioms marks_joint
#print axioms witness_budget
end ScanStreamRows
