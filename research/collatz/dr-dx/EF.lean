import More
namespace EF
open ED EC Leaf

-- Two paths with different initial credits. At the first even, the
-- smaller path must still be able to pay for that halving.
theorem transfer (k m s t : Nat) (cut : sync k (3*m+2)=true)
    (pay : 17 < t ∨ (7 < t ∧ m%2=1) ∨ m%4=3)
    (gap : s ≤ t+27) (h : Always (3*m+2) s) : Always m t := by
  have base (v s t : Nat) (e : (3*v+2)%4=0)
      (p : 17 < t ∨ (7 < t ∧ v%2=1) ∨ v%4=3)
      (g : s ≤ t+27) (a : Always (3*v+2) s) : Always v t := by
    let u := (3*v+2)/4
    have q := (even (y:=2*u) (by unfold u; omega)).1 a
    have b := (even (y:=u) (by omega)).1 q.2
    apply (even (y:=v/2) (by omega)).2
    refine ⟨by omega,?_⟩
    apply (odd (y:=u) (by omega) (by unfold u;omega)).2
    exact mono b.2 (by omega)
  induction k generalizing m s t with
  | zero => simp [sync] at cut; exact base m s t cut pay gap h
  | succ k ih =>
    rw [sync] at cut
    split at cut
    next => simp at cut; exact base m s t cut pay gap h
    next e =>
      let y := (3*m+1)/2
      have g : T (3*m+2) = 3*y+2 := by unfold T y; split <;> omega
      rw [g] at cut
      apply (odd (y:=y) (by omega) (by unfold y;omega)).2
      exact ih y (s+10) (t+10) cut (by unfold y;omega) (by omega)
        ((odd (y:=3*y+2) (by omega) (by unfold y; omega)).1 h)

theorem shortcut (x s k : Nat) (low : s ≤ 7) (run : x%16=15)
    (cut : sync k x=true) (h : Always x s) : Bad ((3*x-1)/4) := by
  let m := (3*x-1)/4
  let y := (3*x+1)/2
  have a := (odd (x:=x) (y:=y) (by omega) (by unfold y;omega)).1 h
  have b := (odd (x:=y) (y:=3*m+2) (by unfold y;omega) (by unfold y m;omega)).1 a
  have g : sync (k+2) x=true := by
    have ext (l z : Nat) (hz : sync l z=true) : sync (l+1) z=true := by
      induction l generalizing z with
      | zero =>
        simp [sync] at hz
        rw [sync,if_pos (by omega : z%2=0)]
        simp [hz]
      | succ l ih =>
        rw [sync] at hz ⊢
        split at hz <;> rename_i e
        · rw [if_pos e];exact hz
        · rw [if_neg e];exact ih _ hz
    exact ext _ _ (ext _ _ cut)
  rw [sync,if_neg (by omega : ¬ x%2=0),
      show T x=y by unfold T y;split <;> omega,
      sync,if_neg (by unfold y;omega : ¬ y%2=0),
      show T y=3*m+2 by unfold T y m; split <;> omega] at g
  exact transfer k m _ 0 g (by unfold m;omega) (by omega) b

def Bound (n x s : Nat) := 1000^s*x^10 ≤ 1501^s*n^10

theorem grow (n x s : Nat) (large : 1000 ≤ n) (b : Bound n x s)
    (o : x%2=1) : Bound n (T x) (s+10) := by
  let z := max x n
  have bz : Bound n z s := by
    unfold z
    by_cases h : n ≤ x
    · rw [show max x n=x by omega];exact b
    · rw [show max x n=n by omega]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 1000 ≤ 1501) s)
  have f : 1000*T x ≤ 1501*z := by unfold T z;split <;> omega
  have h := Nat.pow_le_pow_left f 10
  rw [Nat.mul_pow,Nat.mul_pow] at h
  unfold Bound at bz ⊢
  rw [Nat.pow_add,Nat.pow_add 1501]
  calc
    _ = 1000^s*(1000^10*(T x)^10) := by ac_rfl
    _ ≤ 1000^s*(1501^10*z^10) := Nat.mul_le_mul_left _ h
    _ = 1501^10*(1000^s*z^10) := by ac_rfl
    _ ≤ 1501^10*(1501^s*n^10) := Nat.mul_le_mul_left _ bz
    _ = _ := by ac_rfl

theorem shrink (n x s : Nat) (b : Bound n x s) (e : x%2=0) (p : 17<s) :
    Bound n (T x) (s-17) := by
  have v : x=2*T x := by unfold T;split <;> omega
  unfold Bound at b ⊢
  rw [show s=s-17+17 by omega,Nat.pow_add,Nat.pow_add 1501,v,Nat.mul_pow] at b
  have c : 1501^17 ≤ 1000^17*2^10 := by decide
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=17) (by decide : 0 < 1501))
  calc
    _ ≤ (1000^17*2^10)*(1000^(s-17)*(T x)^10) := Nat.mul_le_mul_right _ c
    _ = 1000^(s-17)*1000^17*(2^10*(T x)^10) := by ac_rfl
    _ ≤ 1501^(s-17)*1501^17*n^10 := b
    _ = _ := by ac_rfl

theorem smaller (n x s : Nat) (b : Bound n x s) (low : s≤7) (large : 1000≤n) :
    3*x<4*n := by
  have c : ∀ i : Nat, i≤7 → 1501^i*3^10 < 1000^i*4^10 := by
    intro i hi
    have choices : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
    rcases choices with h|h|h|h|h|h|h|h <;> subst i <;> decide
  apply Nat.lt_of_not_ge
  intro ge
  have f := Nat.pow_le_pow_left ge 10
  rw [Nat.mul_pow,Nat.mul_pow] at f
  have q := Nat.mul_lt_mul_of_pos_right (c s low)
    (Nat.pow_pos (n:=10) (by omega : 0<n))
  apply Nat.not_le_of_lt q
  calc
    _ = 1000^s*(4^10*n^10) := by ac_rfl
    _ ≤ 1000^s*(3^10*x^10) := Nat.mul_le_mul_left _ f
    _ = 3^10*(1000^s*x^10) := by ac_rfl
    _ ≤ 3^10*(1501^s*n^10) := Nat.mul_le_mul_left _ b
    _ = _ := by ac_rfl

theorem control (n i x s : Nat) (large : 1000≤n) (b : Bound n x s)
    (h : Always x s) : ∃ t, t+17*i=s+27*count i x ∧
    Bound n (go i x) t ∧ Always (go i x) t := by
  induction i generalizing x s with
  | zero => exact ⟨s,by simp [count],b,h⟩
  | succ i ih =>
    rw [go,count]
    by_cases e : x%2=0
    · have a := (even (x:=x) (y:=T x) (by unfold T;split <;> omega)).1 h
      obtain ⟨t,eq,g,w⟩ := ih _ _ (shrink n x s b e a.1) a.2
      exact ⟨t,by omega,g,w⟩
    · have o : x%2=1 := by omega
      have a := (odd (x:=x) (y:=T x) o (by unfold T;split <;> omega)).1 h
      obtain ⟨t,eq,g,w⟩ := ih _ _ (grow n x s large b o) a
      exact ⟨t,by omega,g,w⟩

def Avoid (n : Nat) := ∀ i k, 27*count i n ≤ 17*i+7 →
    go i n % 16 = 15 → sync k (go i n) = false

theorem restrict (n : Nat) (large : 1000≤n) (h : Bad n)
    (least : ∀ m, m<n → m%3 ≠ 0 → ¬ Bad m) : Avoid n := by
  intro i k cost run
  obtain ⟨s,eq,b,a⟩ := control n i n 0 large (by simp [Bound]) h
  have low : s≤7 := by omega
  have u := smaller n _ s b low large
  by_cases cut : sync k (go i n)=true
  · exact False.elim (least ((3*go i n-1)/4) (by omega) (by omega)
      (shortcut _ _ _ low run cut a))
  · simpa using cut

theorem reduce (D : Nat) :
    (∀ n, Target n → Wins n) ↔ (∀ n, Spare D n → Avoid n → Wins n) := by
  constructor
  · exact fun g n c _ => g n c.1.1
  · intro g
    have aux (n : Nat) : n%3 ≠ 0 → ¬ Bad n := by
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro cop h
        have a := minimal n h cop ih
        apply (wins n).1 (g n ⟨a,?_⟩ (restrict n a.1.1 h ih)) h
        intro l m _ _ ok eq
        apply Classical.byContradiction
        intro co
        obtain ⟨t,lt,p,b⟩ := ED.smaller l m n ok eq co h
        exact ih t lt p b
    intro n t
    have a := t.2.2
    unfold A at a
    exact (wins n).2 (aux n (by omega))
-- An exact first-even index for the unbounded odd run.
def first4 : Nat → Nat → Prop
 | 0,x => x%4=0
 | r+1,x => x%2=1 ∧ first4 r (T x)

theorem align (r v : Nat) (a : first4 r (3*v+2)) :
    go (r+2) (3*v+2) = go (r+2) v := by
  induction r generalizing v with
  | zero =>
    rw [first4] at a
    have p : T (3*v+2)=(3*v+2)/2 := by unfold T; split <;> omega
    have q : T v=v/2 := by unfold T; split <;> omega
    simp only [go,p,q]
    unfold T
    split <;> split <;> omega
  | succ r ih =>
    rw [first4] at a
    have p : T (3*v+2)=3*T v+2 := by
      unfold T
      split <;> split <;> omega
    rw [p] at a
    rw [Nat.succ_add,go,go,p]
    exact ih _ a.2

theorem meeting (r x : Nat) (a : first4 (r+2) x) :
    go (r+2+2) x = go (r+2) ((3*x-1)/4) := by
  rw [first4,first4] at a
  have p : T x=(3*x+1)/2 := by unfold T; split <;> omega
  have q : T (T x)=3*((3*x-1)/4)+2 := by
    unfold T
    split <;> split <;> omega
  rw [q] at a
  rw [go,go,q]
  exact align _ _ a.2.2
end EF
#print axioms EF.meeting
#print axioms EF.shortcut
#print axioms EF.control
#print axioms EF.reduce
