import Classes
namespace ED
open Leaf EC

def Always (x s : Nat) := ∀ j, live j x s = 1
def Bad (x : Nat) := Always x 0

theorem mono {x s t} (h : Always x s) (st : s ≤ t) : Always x t := by
  intro k
  apply (meaning _ _ _).2
  intro j a b
  have g := (meaning _ _ _).1 (h k) j a b
  omega

theorem odd {x y s : Nat} (o : x%2=1) (e : 2*y=3*x+1) :
    Always x s ↔ Always y (s+10) := by
  have go (k : Nat) : live (k+1) x s = live k y (s+10) := by
    have q : T x=y := by unfold T; split <;> omega
    rw [live, if_neg (by omega : ¬ x%2=0), q]
  constructor
  · intro h k; rw [← go]; exact h _
  · intro h k
    cases k with
    | zero => rfl
    | succ k => rw [go]; exact h _

theorem even {x y s : Nat} (e : 2*y=x) :
    Always x s ↔ 17<s ∧ Always y (s-17) := by
  have go (k : Nat) : live (k+1) x s =
      if 17<s then live k y (s-17) else 0 := by
    have q : T x=y := by unfold T; split <;> omega
    rw [live, if_pos (by omega : x%2=0), q]
  constructor
  · intro h
    have a : 17<s := by
      have g := h 1
      rw [go] at g
      split at g <;> omega
    refine ⟨a,fun k => ?_⟩
    have v := h (k+1)
    rw [go,if_pos a] at v
    exact v
  · rintro ⟨a,h⟩ k
    cases k with
    | zero => rfl
    | succ k => rw [go, if_pos a]; exact h _

-- The first even input is divisible by four and occurs within fuel odd steps.
def sync : Nat → Nat → Bool
 | 0,n => n%4 == 0
 | k+1,n => if n%2=0 then n%4 == 0 else sync k (T n)

theorem meet (k m s : Nat) (cut : sync k (3*m+2) = true)
    (h : Always (3*m+2) s) : Always m s := by
  have base (v s : Nat) (e : (3*v+2)%4=0) (t : Always (3*v+2) s) : Always v s := by
    let u := (3*v+2)/4
    have a := (even (y:=2*u) (by unfold u; omega)).1 t
    have b := (even (y:=u) (by omega)).1 a.2
    apply (even (y:=v/2) (by omega)).2
    refine ⟨a.1, ?_⟩
    apply (odd (y:=u) (by omega) (by unfold u; omega)).2
    exact mono b.2 (by omega)
  induction k generalizing m s with
  | zero =>
    simp [sync] at cut
    exact base m s cut h
  | succ k ih =>
    rw [sync] at cut
    split at cut
    next e =>
      simp at cut
      exact base m s cut h
    next e =>
      let y := (3*m+1)/2
      have g : T (3*m+2) = 3*y+2 := by unfold T y; split <;> omega
      rw [g] at cut
      apply (odd (y:=y) (by omega) (by unfold y; omega)).2
      exact ih y (s+10) cut ((odd (y:=3*y+2) (by omega) (by unfold y; omega)).1 h)

theorem pre1 (k : Nat) (h : Bad (3*k+2)) : Bad (2*k+1) := by
  apply (odd (y:=3*k+2) (by omega) (by omega)).2
  exact mono h (by decide)

theorem pre3 (k : Nat) (h : Bad (9*k+4)) : Bad (8*k+3) := by
  apply (odd (y:=12*k+5) (by omega) (by omega)).2
  apply (odd (y:=18*k+8) (by omega) (by omega)).2
  apply (even (y:=9*k+4) (by omega)).2
  exact ⟨by decide,mono h (by decide)⟩

theorem pre6 (k : Nat) (h : Bad (81*k+10)) : Bad (64*k+7) := by
  apply (odd (y:=96*k+11) (by omega) (by omega)).2
  apply (odd (y:=144*k+17) (by omega) (by omega)).2
  apply (odd (y:=216*k+26) (by omega) (by omega)).2
  apply (even (y:=108*k+13) (by omega)).2
  refine ⟨by decide,?_⟩
  apply (odd (y:=162*k+20) (by omega) (by omega)).2
  apply (even (y:=81*k+10) (by omega)).2
  exact ⟨by decide,mono h (by decide)⟩

def A (n : Nat) := n%9=1 ∨ n%9=5 ∨ n%9=7 ∨ n%27=4
def Target (n : Nat) := 1000 ≤ n ∧ n%1024 ∈ source ∧ A n
def Core (n : Nat) := Target n ∧ n%243 ≠ 10 ∧ n%243 ≠ 91 ∧
  (n%9=5 → ∀ k, sync k n = false)

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
theorem tiny : (List.range 1000).filter (fun x => live 81 x 0 == 1) = [] := by
  decide +kernel

theorem domain {n : Nat} (h : Bad n) : 1000 ≤ n ∧ n%1024 ∈ source := by
  constructor
  · have e := h 81
    have q : n ∉ (List.range 1000).filter (fun x => live 81 x 0 == 1) := by rw [tiny]; simp
    simp [e] at q
    exact q
  · rw [← classes, List.mem_filter]
    refine ⟨List.mem_range.mpr (by omega),?_⟩
    have g : live 10 (n%1024) 0 = 1 := by
      apply (meaning _ _ _).2
      intro j a b
      have t := (meaning _ _ _).1 (h 10) j a b
      have e : n = n%1024 + 2^j*(2^(10-j)*(n/1024)) := by
        rw [← Nat.mul_assoc, ← Nat.pow_add, show j+(10-j)=10 by omega]
        exact (Nat.mod_add_div n 1024).symm
      have c : count j n = count j (n%1024) := by
        exact (congrArg (count j) e).trans (cylinder _ _ _)
      rw [c] at t
      exact t
    simp [g]

theorem minimal (n : Nat) (h : Bad n) (cop : n%3 ≠ 0)
    (least : ∀ m, m<n → m%3 ≠ 0 → ¬ Bad m) : Core n := by
  have large := (domain h).1
  have p1 : n%3=2 → n%9=5 := by
    intro e
    by_cases q : n%9=5
    · exact q
    let k := n/3
    have eq : n = 3*k+2 := by unfold k; omega
    rw [eq] at h
    exact False.elim (least (2*k+1) (by omega) (by omega) (pre1 k h))
  have p3 : n%9=4 → n%27=4 := by
    intro e
    by_cases q : n%27=4
    · exact q
    let k := n/9
    have eq : n = 9*k+4 := by unfold k; omega
    rw [eq] at h
    exact False.elim (least (8*k+3) (by omega) (by omega) (pre3 k h))
  have p6 : ¬ (n%243=10 ∨ n%243=91) := by
    intro e
    let k := n/81
    have eq : n = 81*k+10 := by unfold k; omega
    rw [eq] at h
    exact least (64*k+7) (by omega) (by omega) (pre6 k h)
  refine ⟨⟨large,(domain h).2,?_⟩,by omega,by omega,?_⟩
  · unfold A; omega
  · intro q k
    by_cases e : sync k n = true
    · let m := (n-2)/3
      have eq : n = 3*m+2 := by unfold m; omega
      rw [eq] at h e
      exact False.elim (least m (by omega) (by omega) (meet k m 0 e h))
    · simpa using e

theorem reduction :
    (∀ n, Target n → ¬ Bad n) ↔ (∀ n, Core n → ¬ Bad n) := by
  constructor
  · exact fun g n c => g n c.1
  · intro g
    have aux (n : Nat) : n%3 ≠ 0 → ¬ Bad n := by
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro cop h
        exact g n (minimal n h cop ih) h
    intro n t
    have a := t.2.2
    unfold A at a
    exact aux n (by omega)
end ED
#print axioms ED.meet
#print axioms ED.minimal
#print axioms ED.reduction
