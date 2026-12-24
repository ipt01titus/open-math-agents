import EILimit
namespace EJ
open Leaf ED EC
def back (L : List Nat) := L.map (2*·) ++ L.map (fun x => (2*x-1)/3)
def tree (L : List Nat) : Nat → List Nat
 | 0 => L
 | i+1 => L ++ back (tree L i)

theorem contains (L : List Nat) (I i n : Nat) (p : i ≤ I) (h : go i n ∈ L) :
    n ∈ tree L I := by
  induction I generalizing i n with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact h
  | succ I ih =>
    rw [tree]
    cases i with
    | zero => exact List.mem_append.mpr (Or.inl h)
    | succ i =>
      have y := ih i (T n) (by omega) h
      apply List.mem_append.mpr
      right
      apply List.mem_append.mpr
      by_cases e : n%2=0
      · exact Or.inl (List.mem_map.mpr ⟨T n,y,by unfold T;rw [if_pos e];omega⟩)
      · exact Or.inr (List.mem_map.mpr ⟨T n,y,by unfold T;rw [if_neg e];omega⟩)

theorem capacity (L : List Nat) (I : Nat) :
    (tree L I).length + L.length = 2^(I+1)*L.length := by
  induction I with
  | zero => simp [tree];omega
  | succ I ih =>
    simp only [tree,back,List.length_append,List.length_map]
    rw [Nat.pow_succ, Nat.mul_right_comm, ← ih]
    omega

theorem height (i n : Nat) : go i n ≤ 2^i*n := by
  induction i generalizing n with
  | zero => simp [go]
  | succ i ih =>
    have h : T n ≤ 2*n := by unfold T;split <;> omega
    rw [go,Nat.pow_succ,Nat.mul_assoc]
    exact Nat.le_trans (ih _) (Nat.mul_le_mul_left _ h)

def Long (q x : Nat) := ∃ m k, m<32^q ∧ 5*q≤k ∧ live k m 0=1 ∧ go k m=x

theorem early (q I : Nat) :
    ∃ R : List Nat, R.length ≤ 2^(I+1)*((5*q+3)*29^q) ∧
      ∀ n i, 2^I*n < 32^q → i ≤ I → Long q (go i n) → n ∈ R := by
  classical
  let L := (List.range (32^q)).filter (fun x => decide (Long q x))
  have mem (x : Nat) : x ∈ L ↔ x < 32^q ∧ Long q x := by simp [L]
  have r := EI.rate q L (List.nodup_range.filter _) (fun x hx => ((mem x).1 hx).1)
    (fun x hx => ((mem x).1 hx).2)
  refine ⟨tree L I,?_,?_⟩
  · have a := Nat.mul_le_mul_left (2^(I+1)) r
    rw [← capacity] at a
    omega
  · intro n i lt le p
    have t := Nat.mul_le_mul_right n (Nat.pow_le_pow_right (by decide : 2>0) le)
    exact contains L I i n le ((mem _).2 ⟨Nat.lt_of_le_of_lt (Nat.le_trans (height i n) t) lt,p⟩)
end EJ
#print axioms EJ.early

namespace EJ
open Leaf ED EC
theorem late (s N : Nat) :
    ∃ R : List Nat, R.length ≤ N*29^s ∧
      ∀ n i, n<N*32^s → 5*s≤i → live i n 0=1 → n ∈ R := by
  let J := 5*s
  have eq : 2^J=32^s := Nat.pow_mul _ _ _
  let f := fun b : Nat => (EI.seeds J).map (fun r => r+2^J*b)
  have size (a : List Nat) : (a.flatMap f).length=a.length*(EI.seeds J).length := by
    induction a with
    | nil => simp
    | cons b a ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul]
      simp only [f,List.length_map,Nat.add_comm]
  refine ⟨(List.range N).flatMap f,?_,?_⟩
  · rw [size,List.length_range]
    apply Nat.mul_le_mul_left
    apply Nat.le_trans (EI.sparse J)
    have r := EH.thin (5*s)
    rw [Nat.pow_mul 1000, Nat.pow_mul (2*967) 5] at r
    have t := Nat.pow_le_pow_left (by decide : (2*967)^5 ≤ 29*1000^5) s
    rw [Nat.mul_pow 29] at t
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans r t) (Nat.pow_pos (by decide))
  · intro n i lt le p
    rw [← eq] at lt
    have pos : 0 < 2^J := Nat.pow_pos (by decide)
    have dec := Nat.mod_add_div n (2^J)
    have ok : live J (n%2^J) 0=1 := by
      apply (meaning _ _ _).2
      intro j a b
      have g := (meaning _ _ _).1 p j a (Nat.le_trans b le)
      have e : count j n = count j (n%2^J) := by
        have u := cylinder j (n%2^J) (2^(J-j)*(n/2^J))
        rw [← Nat.mul_assoc,← Nat.pow_add,show j+(J-j)=J by omega,dec] at u
        exact u
      rw [← e]
      exact g
    apply List.mem_flatMap.mpr
    refine ⟨n/2^J,List.mem_range.mpr ((Nat.div_lt_iff_lt_mul pos).mpr lt),?_⟩
    exact List.mem_map.mpr ⟨n%2^J,List.mem_filter.mpr
      ⟨List.mem_range.mpr (Nat.mod_lt n pos),by simp [ok]⟩,dec⟩

def Exceptional (s n : Nat) :=
    ∃ i m k, (i≤5*s ∨ live i n 0=1) ∧ m<n ∧ 405*s≤k ∧ live k m 0=1 ∧ go k m=go i n

theorem moving (s : Nat) (S : List Nat) (nd : S.Nodup)
    (lt : ∀ n ∈ S, n<32^(80*s)) (hit : ∀ n ∈ S, Exceptional s n) :
    S.length ≤ (810*s+7)*29^s*32^(79*s) := by
  obtain ⟨A,u,a⟩ := early (81*s) (5*s)
  obtain ⟨B,v,b⟩ := late s (32^(79*s))
  have sub : S ⊆ A++B := by
    intro n hn
    obtain ⟨i,m,k,h,r,l,p,e⟩ := hit n hn
    have t := lt n hn
    apply List.mem_append.mpr
    by_cases g : i≤5*s
    · have eq : 32^(81*s)=2^(5*s)*32^(80*s) := by
        rw [show 81*s=s+80*s by omega,Nat.pow_add, Nat.pow_mul 2 5]
      have ht : 2^(5*s)*n<32^(81*s) := by
        rw [eq]
        exact Nat.mul_lt_mul_of_pos_left t (Nat.pow_pos (by decide))
      have sm := Nat.lt_of_lt_of_le (Nat.lt_trans r t)
        (Nat.pow_le_pow_right (by decide : 32>0) (by omega : 80*s≤81*s))
      exact Or.inl (a n i ht g ⟨m,k,sm,by omega,p,e⟩)
    · rw [show 80*s=79*s+s by omega,Nat.pow_add] at t
      exact Or.inr (b n i t (by omega) (h.resolve_left g))
  have j := EI.card nd sub
  rw [List.length_append] at j
  have f := Nat.pow_le_pow_left (by decide : 32*29^81 ≤ 29*32^79) s
  rw [Nat.mul_pow,Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at f
  have w : A.length ≤ (810*s+6)*(29^s*32^(79*s)) := by
    apply Nat.le_trans u
    rw [Nat.pow_succ,Nat.pow_mul 2 5, show 810*s+6=2*(5*(81*s)+3) by omega]
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ f)
    change 32^s*2*((5*(81*s)+3)*29^(81*s)) ≤ _
    exact Nat.le_of_eq (by ac_rfl)
  apply Nat.le_trans j
  rw [Nat.mul_assoc,show 810*s+7=810*s+6+1 by omega,Nat.succ_mul]
  exact Nat.add_le_add w (by rw [Nat.mul_comm];exact v)
end EJ
#print axioms EJ.moving

namespace EJ
theorem negligible (M s : Nat) (big : 20+162000*M<s) (S : List Nat) (nd : S.Nodup)
    (lt : ∀ n ∈ S, n<32^(80*s)) (hit : ∀ n ∈ S, Exceptional s n) :
    M*S.length < 32^(80*s) := by
  have h := EI.decay s (by omega)
  have f := Nat.mul_le_mul_right (29^s) (show 810*s+7≤162*(5*s+3) by omega)
  have r : s*((810*s+7)*29^s) ≤ 162000*32^s := by
    apply Nat.le_trans (Nat.mul_le_mul_left s f)
    rw [Nat.mul_assoc 162,Nat.mul_left_comm s 162]
    exact Nat.le_trans (Nat.mul_le_mul_left 162 h) (Nat.le_of_eq (by rw [← Nat.mul_assoc]))
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left M (moving s S nd lt hit))
  rw [← Nat.mul_assoc, show 80*s=s+79*s by omega,Nat.pow_add]
  apply Nat.mul_lt_mul_of_pos_right _ (Nat.pow_pos (by decide))
  apply Nat.lt_of_mul_lt_mul_left (a:=s)
  rw [Nat.mul_left_comm s M]
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left M r)
  rw [← Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by decide))
end EJ
#print axioms EJ.negligible

namespace EJ
open Leaf ED EC
structure Match (n m i k : Nat) : Prop where
  small : m<n
  unit : m%3 ≠ 0
  alive : live k m 0=1
  credit : 17*k + 27*count i n ≤ 17*i + 27*count k m
  goal : go k m=go i n

theorem transfer {n m i k : Nat} (p : Match n m i k) (h : Bad n) : Bad m := by
  intro l
  apply (meaning l m 0).2
  intro j hj _
  by_cases a : j≤k
  · exact (meaning k m 0).1 p.alive j hj a
  · have g := (meaning _ _ _).1 (h (i+(j-k))) (i+(j-k)) (by omega) (by omega)
    rw [(EE.add i (j-k) n).2] at g
    have t := (EE.add k (j-k) m).2
    rw [show k+(j-k)=j by omega,p.goal] at t
    have b := p.credit
    omega

theorem reduce (D : Nat) :
    (∀ n, Target n → Wins n) ↔
    (∀ n, Spare D n → EF.Avoid n → (∀ m k, ¬ EH.Route n m k) →
      (∀ m i k, ¬ Match n m i k) → Wins n) := by
  constructor
  · exact fun g n c _ _ _ => g n c.1.1
  · intro g
    have aux (n : Nat) : n%3 ≠ 0 → ¬ Bad n := by
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro cop h
        have a := minimal n h cop ih
        have avoid := EF.restrict n a.1.1 h ih
        have block : ∀ m k, ¬ EH.Route n m k := by
          intro m k p
          exact ih m p.small p.unit (EH.transfer p avoid h)
        have exclude : ∀ m i k, ¬ Match n m i k := by
          intro m i k p
          exact ih m p.small p.unit (transfer p h)
        apply (wins n).1 (g n ⟨a,?_⟩ avoid block exclude) h
        intro l m _ _ ok eq
        apply Classical.byContradiction
        intro co
        obtain ⟨t,lt,p,b⟩ := ED.smaller l m n ok eq co h
        exact ih t lt p b
    intro n t
    have a := t.2.2
    unfold A at a
    exact (wins n).2 (aux n (by omega))

theorem sample (t : Nat) : Match (487+512*t) (463+486*t) 9 1 := by
  have x : go 9 (487+512*t)=695+729*t := by
    rw [show 512=2^9 by decide]
    rw [affine,show go 9 487=695 by decide,show count 9 487=6 by decide]
  have y : count 9 (487+512*t)=6 := by
    rw [show 512=2^9 by decide]
    rw [cylinder];decide
  have a : (463+486*t)%2=1 := by omega
  constructor
  · omega
  · omega
  · simp [live,a]
  · rw [y, count, count, a];decide
  · rw [x,go,go]
    unfold T
    split <;> omega
end EJ
#print axioms EJ.reduce
#print axioms EJ.sample

namespace EJ
open Leaf ED EC
theorem margin (n x s : Nat) (b : EF.Bound n x s) (low : s≤9) (large : 1000≤n) :
    2*x<3*n := by
  have c : ∀ i : Nat, i≤9 → 1501^i*2^10 < 1000^i*3^10 := by
    intro i hi
    have choices : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 := by omega
    rcases choices with h|h|h|h|h|h|h|h|h|h <;> subst i <;> decide
  apply Nat.lt_of_not_ge
  intro ge
  have f := Nat.pow_le_pow_left ge 10
  rw [Nat.mul_pow,Nat.mul_pow] at f
  have q := Nat.mul_lt_mul_of_pos_right (c s low)
    (Nat.pow_pos (n:=10) (by omega : 0<n))
  apply Nat.not_le_of_lt q
  calc
    _ = 1000^s*(3^10*n^10) := by ac_rfl
    _ ≤ 1000^s*(2^10*x^10) := Nat.mul_le_mul_left _ f
    _ = 2^10*(1000^s*x^10) := by ac_rfl
    _ ≤ 2^10*(1501^s*n^10) := Nat.mul_le_mul_left _ b
    _ = _ := by ac_rfl

open EF
theorem finiteControl (n i x s : Nat) (large : 1000≤n) (b : Bound n x s)
    (h : live i x s=1) : ∃ t, t+17*i=s+27*count i x ∧
    Bound n (go i x) t := by
  induction i generalizing x s with
  | zero => exact ⟨s,by simp [count],b⟩
  | succ i ih =>
    rw [go,count]
    by_cases e : x%2=0
    · rw [live,if_pos e] at h
      by_cases good : 17<s
      · rw [if_pos good] at h
        obtain ⟨t,eq,g⟩ := ih _ _ (EF.shrink n x s b e good) h
        exact ⟨t,by omega,g⟩
      · rw [if_neg good] at h
        contradiction
    · rw [live,if_neg e] at h
      obtain ⟨t,eq,g⟩ := ih _ _ (EF.grow n x s large b (by omega)) h
      exact ⟨t,by omega,g⟩

theorem one (n i : Nat) (large : 1000≤n) (h : live i n 0=1)
    (low : 27*count i n ≤ 17*i+9) (res : go i n % 9=2 ∨ go i n % 9=8) :
    ∃ m, Match n m i 1 := by
  obtain ⟨s,e,b⟩ := finiteControl n i n 0 large (by simp [EF.Bound]) h
  have t := margin n _ s b (by omega) large
  let m := (2*go i n-1)/3
  have a : m%2=1 := by unfold m;omega
  refine ⟨m,⟨?_,?_,?_,?_,?_⟩⟩
  · unfold m;omega
  · unfold m;omega
  · simp [live,a]
  · rw [count,count,a];omega
  · rw [go,go]
    unfold T
    rw [if_neg (by omega : ¬m%2=0)]
    unfold m
    omega
end EJ
#print axioms EJ.one
