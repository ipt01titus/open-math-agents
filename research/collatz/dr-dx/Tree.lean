import EB
namespace EB
open EA

structure Node where
  x : Nat
  w : List Nat

def keep (B : Nat) (u : Node) : Prop :=
  first u.w = 0 →
  4^(u.w.length+B+1) ≤ 2*(u.x-1)*3^(u.w.length+B+rises u.w) →
  test u.x B u.w

-- Even the DZ gate alone suffices. The DY optimization may remove more nodes.
structure Child (B : Nat) (u v : Node) : Prop where
  big : 3 ≤ u.x
  odd : 2 ∣ u.x+1
  par : 1 ≤ v.x
  edge : ∃ a : Nat, 1 ≤ a ∧ 2^a*v.x = 3*u.x+1 ∧ u.w = a :: v.w
  passes : keep B u

variable {B : Nat}
theorem noChain (f : Nat → Node) (h : ∀ i, Child B (f (i+1)) (f i)) : False := by
  let a := fun i => Classical.choose (h (i+1)).edge
  have spec := fun i => Classical.choose_spec (h (i+1)).edge
  let r : Ray := {
    x := fun i => (f (i+1)).x
    a := a
    w := fun i => (f (i+1)).w
    big := fun i => (h i).big
    odd := fun i => (h i).odd
    pos := fun i => (spec i).1
    edge := fun i => (spec i).2.1
    word := fun i => (spec i).2.2 }
  obtain ⟨j,_,cut,highj,fail⟩ := excluded r B 0
  exact fail ((h j).passes cut highj)

def limit (B : Nat) (v : Node) := 4^(v.w.length+1+B+1)
def pred (v : Node) (a : Nat) : Node :=
  ⟨(2^a*v.x-1)/3, a::v.w⟩

theorem finiteBranch {u v : Node} (h : Child B u v) :
    ∃ a, a ≤ 3*(limit B v+1)+1 ∧ u = pred v a := by
  obtain ⟨a,ha,e,w⟩ := h.edge
  have b := h.big
  have p := h.par
  refine ⟨a,?_,?_⟩
  · by_cases eq : a=1
    · omega
    have d : 4^(u.w.length+B+1) = limit B v := by rw [w, List.length_cons]; rfl
    have small : u.x ≤ limit B v + 1 := by
      by_cases g : 4^(u.w.length+B+1) ≤ 2*(u.x-1)*3^(u.w.length+B+rises u.w)
      · have ok := h.passes (by simp [w,first,eq]) g
        unfold test at ok
        rw [d] at ok
        have l := Nat.mul_le_mul_right ((u.x+1)^2)
          (show 1 ≤ 3^(u.w.length+B+(rises u.w-longest u.w)) from Nat.pow_pos (by decide))
        rw [Nat.one_mul] at l
        have q : u.x+1 ≤ (u.x+1)^2 := by
          simpa using Nat.pow_le_pow_right (by omega : 0 < u.x+1) (by decide : 1 ≤ 2)
        omega
      · have l := Nat.mul_le_mul_left (2*(u.x-1))
          (show 1 ≤ 3^(u.w.length+B+rises u.w) from Nat.pow_pos (by decide))
        rw [Nat.mul_one] at l
        omega
    have power : ∀ k : Nat, k ≤ 2^k := by
      intro k
      induction k with
      | zero => decide
      | succ k ih =>
        have pos : 0 < 2^k := Nat.pow_pos (by decide)
        rw [Nat.pow_succ]
        omega
    have l := Nat.mul_le_mul_left (2^a) p
    rw [Nat.mul_one] at l
    have q := power a
    omega
  · have x : (2^a*v.x-1)/3 = u.x := by omega
    unfold pred
    rw [x,← w]

inductive Reach (B : Nat) : Node → Node → Prop
 | here (v : Node) : Reach B v v
 | via {u v t : Node} (edge : Child B u v) (tail : Reach B u t) : Reach B v t

def Good (B : Nat) (v : Node) := ∃ l : List Node, ∀ t, Reach B v t → t ∈ l

theorem closed (v : Node) (all : ∀ u, Child B u v → Good B u) : Good B v := by
  have cover : ∀ n : Nat, ∃ l : List Node, ∀ a, a ≤ n → Child B (pred v a) v →
      ∀ t, Reach B (pred v a) t → t ∈ l := by
    intro n
    induction n with
    | zero =>
      by_cases c : Child B (pred v 0) v
      · obtain ⟨l,h⟩ := all _ c
        refine ⟨l,fun a ha => ?_⟩
        have eq : a=0 := by omega
        subst a
        exact fun _ => h
      · refine ⟨[],fun a ha g => ?_⟩
        have eq : a=0 := by omega
        subst a
        exact False.elim (c g)
    | succ n ih =>
      obtain ⟨l,h⟩ := ih
      by_cases c : Child B (pred v (n+1)) v
      · obtain ⟨m,g⟩ := all _ c
        refine ⟨l++m,fun a ha edge t tr => ?_⟩
        rw [List.mem_append]
        by_cases eq : a=n+1
        · subst a; exact Or.inr (g _ tr)
        · exact Or.inl (h a (by omega) edge t tr)
      · refine ⟨l,fun a ha edge => ?_⟩
        by_cases eq : a=n+1
        · subst a; exact False.elim (c edge)
        · exact h a (by omega) edge
  obtain ⟨l,h⟩ := cover (3*(limit B v+1)+1)
  refine ⟨v::l,fun t path => ?_⟩
  cases path with
  | here => exact List.mem_cons_self
  | @via u _ _ edge tail =>
    obtain ⟨a,ha,eq⟩ := finiteBranch edge
    subst u
    exact List.mem_cons_of_mem _ (h a ha edge _ tail)

theorem finiteTree (B : Nat) (v : Node) : Good B v := by
  apply Classical.byContradiction
  intro bad
  let Bad := {u : Node // ¬ Good B u}
  have step : ∀ u : Bad, ∃ t : Bad, Child B t.val u.val := by
    intro u
    apply Classical.byContradiction
    intro no
    apply u.property
    apply closed
    intro t ht
    exact Classical.byContradiction (fun g => no ⟨⟨t,g⟩,ht⟩)
  let f : Nat → Bad := Nat.rec (motive := fun _ => Bad) ⟨v,bad⟩
    (fun _ u => Classical.choose (step u))
  exact noChain (B:=B) (fun i => (f i).val) (fun i => Classical.choose_spec (step (f i)))

end EB
#print axioms EB.finiteTree

namespace EB
open EA

-- A first-hit trace has no earlier 1. Its final input can go directly to 1.
inductive Hit : Nat → List Nat → Prop
 | stop : Hit 1 []
 | step {x y a : Nat} {w : List Nat} (hx : 3 ≤ x) (ox : 2 ∣ x+1)
    (ha : 1 ≤ a) (eq : 2^a*y = 3*x+1) (t : Hit y w) : Hit x (a::w)

theorem trace {x w} (h : Hit x w) : Trace x w 1 := by
  induction h with
  | stop => exact Trace.nil _ (by decide) (by decide)
  | step hx ox ha e _ ih => exact Trace.step (by omega) ox ha e ih

theorem snoc {B u v t} (h : Reach B v t) (e : Child B u t) : Reach B v u := by
  induction h with
  | here => exact Reach.via e (.here _)
  | via g _ ih => exact Reach.via g (ih e)

theorem included {x w B} (h : Hit x w)
    (good : ∀ y p q, Path x p y → w=p++q → keep B ⟨y,q⟩) :
    Reach B ⟨1,[]⟩ ⟨x,w⟩ := by
  induction h with
  | stop => exact Reach.here _
  | @step x y a w hx ox ha eq t ih =>
    have sub : ∀ u p q, Path y p u → w=p++q → keep B ⟨u,q⟩ := by
      intro u p q path he
      exact good u (a::p) q (Path.step hx ox ha eq path) (by rw [he,List.cons_append])
    have hy : 1 ≤ y := by
      cases t with
      | stop => decide
      | step b _ _ _ _ => omega
    exact snoc (ih sub) ⟨hx,ox,hy,⟨a,ha,eq,rfl⟩,good x [] _ (Path.nil x hx ox) rfl⟩

theorem complete {x w B} (h : Hit x w) (ok : test x B w) :
    Reach B ⟨1,[]⟩ ⟨x,w⟩ := by
  apply included h
  intro y p q path he cut large
  rw [he] at ok
  exact (safe path cut ok large).2

theorem finiteHits (B : Nat) :
    ∃ l : List Node, ∀ x w, Hit x w → test x B w → (⟨x,w⟩ : Node) ∈ l := by
  obtain ⟨l,g⟩ := finiteTree B ⟨1,[]⟩
  exact ⟨l,fun _ _ h ok => g _ (complete h ok)⟩
end EB
#print axioms EB.complete
#print axioms EB.finiteHits
