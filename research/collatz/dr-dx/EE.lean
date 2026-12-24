import More
namespace EE
open Leaf ED

theorem bounds (j x : Nat) :
    3^(count j x)*x ≤ 2^j*go j x ∧
    2^j*go j x+2^j ≤ 3^(count j x)*x+3^j ∧ count j x ≤ j ∧
    (count j x=j → 2^j*go j x+2^j=3^j*x+3^j) := by
  induction j generalizing x with
  | zero => simp [count,go]
  | succ j ih =>
    obtain ⟨l,u,b,e⟩ := ih (T x)
    have cap : 3^(count j (T x)) ≤ 3^j := Nat.pow_le_pow_right (by decide) b
    rw [go,count,Nat.pow_succ 2, Nat.pow_succ 3,Nat.pow_add,
      Nat.mul_right_comm (2^j) 2 (go j (T x))]
    by_cases h : x%2=0
    · have eq : x=2*T x := by unfold T;split <;> omega
      have g := congrArg (fun z => 3^(count j (T x))*z) eq
      dsimp only at g
      rw [Nat.mul_left_comm _ 2] at g
      rw [h,Nat.pow_zero,Nat.one_mul]
      omega
    · have eq : 2*T x=3*x+1 := by unfold T;split <;> omega
      have g := congrArg (fun z => 3^(count j (T x))*z) eq
      dsimp only at g
      rw [Nat.mul_left_comm _ 2, Nat.mul_add, Nat.mul_left_comm _ 3, Nat.mul_one] at g
      rw [show x%2=1 by omega,Nat.pow_one,Nat.mul_assoc 3]
      have v : 0 < 3^(count j (T x)) := Nat.pow_pos (by decide)
      refine ⟨by omega,by omega,by omega,?_⟩
      intro q
      have t : count j (T x)=j := by omega
      have r := e t
      rw [t] at g
      rw [Nat.mul_right_comm (3^j) 3 x]
      omega

theorem cycle (j : Nat) : go j 1 ≤ 2 ∧ go j 2 ≤ 2 := by
  induction j with
  | zero => decide
  | succ j ih => exact ⟨ih.2,ih.1⟩

theorem pull (l m t : Nat) (big : 3^(count l m)*t < go l m) :
    ∃ a, 1 ≤ a ∧ m=a+2^l*t ∧ go l m=go l a+3^(count l m)*t := by
  induction l generalizing m t with
  | zero =>
    simp [count,go] at big
    exact ⟨m-t,by omega,by simp;omega,by simp [go,count];omega⟩
  | succ l ih =>
    rw [go,count,Nat.pow_add,Nat.mul_right_comm _ _ t] at big
    have q : 3^(count l (T m))*(3^(m%2)*t) < go l (T m) := by
      rw [show 3^(count l (T m))*(3^(m%2)*t) = 3^(m%2)*t*3^(count l (T m)) by ac_rfl];exact big
    obtain ⟨a,pos,eq,fin⟩ := ih _ _ q
    rw [go,count,Nat.pow_add,Nat.pow_succ]
    by_cases h : m%2=0
    · rw [h,Nat.pow_zero,Nat.one_mul] at eq fin ⊢
      have u : m=2*T m := by unfold T;split <;> omega
      refine ⟨2*a,by omega,?_,?_⟩
      · rw [Nat.mul_right_comm (2^l) 2 t];omega
      · rw [go,show T (2*a)=a by unfold T;split <;> omega,Nat.zero_add];exact fin
    · have o : m%2=1 := by omega
      rw [o,Nat.pow_one,Nat.mul_left_comm (2^l) 3] at eq
      rw [o,Nat.pow_one,Nat.mul_left_comm _ 3] at fin
      have u : 2*T m=3*m+1 := by unfold T;split <;> omega
      let v := m-2^l*t*2
      have tv : T v=a := by unfold T v;split <;> omega
      refine ⟨v,by unfold v;omega,?_,?_⟩
      · rw [Nat.mul_right_comm (2^l) 2 t];unfold v;omega
      · rw [go,tv,o,Nat.pow_add,Nat.pow_one,Nat.mul_assoc 3];exact fin

theorem add (l j x : Nat) :
    go (l+j) x = go j (go l x) ∧ count (l+j) x = count l x + count j (go l x) := by
  induction l generalizing x with
  | zero => simp [go,count]
  | succ l ih =>
    rw [Nat.succ_add,go,count,go,count,(ih (T x)).1,(ih (T x)).2,Nat.add_assoc]
    exact ⟨rfl,rfl⟩

theorem window (n v j : Nat) (full : count j n=j) (same : go j v=go j n) :
    let M := 3^(j-count j v)
    M*n ≤ v ∧ v < M*n+M := by
  intro M
  obtain ⟨l,u,b,_⟩ := bounds j v
  have eq := (bounds j n).2.2.2 full
  rw [same] at l u
  have p : 0 < 3^(count j v) := Nat.pow_pos (by decide)
  have f : 3^(count j v)*M=3^j := by
    unfold M;rw [← Nat.pow_add,show count j v+(j-count j v)=j by omega]
  constructor
  · apply Nat.le_of_mul_le_mul_left _ p
    rw [← Nat.mul_assoc,f]
    omega
  · apply Nat.lt_of_mul_lt_mul_left (a:=3^(count j v))
    rw [Nat.mul_add,← Nat.mul_assoc,f]
    have z : 0 < 2^j := Nat.pow_pos (by decide)
    omega

theorem compare (m l M t : Nat) 
    (lo : 3^(count l m)*t+M ≤ go l m)
    (hi : go l m < 3^(count l m)*t+2*M) :
    3^(count l m) ≤ 2^l*M := by
  obtain ⟨a,pos,ma,e⟩ := pull l m t (by omega)
  have c := Leaf.cylinder l a t
  have lower := (bounds l a).1
  have z : M ≤ go l a ∧ go l a < 2*M := by omega
  rw [ma,c]
  by_cases small : a=1
  · subst a
    have cap := (cycle l).1
    have low : go l 1 ≤ M := by omega
    rw [Nat.mul_one] at lower
    exact Nat.le_trans lower (Nat.mul_le_mul_left _ low)
  · have u := Nat.mul_le_mul_left (3^(count l a)) (show 2≤a by omega)
    have v := Nat.mul_le_mul_left (2^l) (Nat.le_of_lt z.2)
    rw [Nat.mul_left_comm (2^l) 2] at v
    omega

theorem delay (n m j l h : Nat) (pos : 1 ≤ n) (small : m < n)
    (div : 3^h ∣ n-1) (full : count j n=j) (meet : go (l+j) m=go j n) :
    h+j < count (l+j) m := by
  obtain ⟨step,counts⟩ := add l j m
  rw [step] at meet
  obtain ⟨lo,hi⟩ := window n (go l m) j full meet
  let M := 3^(j-count j (go l m))
  change M*n ≤ go l m at lo
  change go l m < M*n+M at hi
  have em : M=1 ∨ 3 ≤ M := by
    unfold M
    cases j-count j (go l m) with
    | zero => exact Or.inl rfl
    | succ k => exact Or.inr (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 1 ≤ k+1))
  have p : 0 < M := by omega
  apply Nat.lt_of_not_ge
  intro b
  have dv : 3^(count l m) ∣ M*(n-1) := by
    have d := Nat.mul_dvd_mul_left M div
    apply Nat.dvd_trans _ d
    unfold M
    rw [← Nat.pow_add]
    apply Nat.pow_dvd_pow
    omega
  obtain ⟨t,eq⟩ := dv
  have id : M*n = 3^(count l m)*t+M := by
    rw [← eq, ← Nat.mul_succ, show (n-1).succ=n by omega]
  rw [id] at lo hi
  have le := compare m l M t lo (by omega)
  obtain ⟨a,pa,ma,_⟩ := pull l m t (by omega)
  have f := Nat.mul_le_mul_right t le
  rw [Nat.mul_right_comm (2^l) M,← eq,Nat.mul_comm M] at f
  have q := Nat.le_of_mul_le_mul_right f p
  omega

end EE
#print axioms EE.delay

namespace EE
open Leaf ED
theorem noEarly (n m j k : Nat) (small : m<n) (full : count j n=j)
    (meet : go k m=go j n) : j<k := by
  apply Nat.lt_of_not_ge
  intro le
  have b : ∀ i x : Nat, 2^i*(go i x+1) ≤ 3^i*(x+1) := by
    intro i x
    obtain ⟨_,u,f,_⟩ := bounds i x
    have q := Nat.mul_le_mul_right x (Nat.pow_le_pow_right (by decide : 0 < 3) f)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_add,Nat.mul_one]
    omega
  have g : 2^k*(go j n+1) ≤ 3^k*(m+1) := by rw [← meet];exact b k m
  have e : 2^j*(go j n+1) = 3^j*(n+1) := by
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_add,Nat.mul_one]
    exact (bounds j n).2.2.2 full
  have f := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 2 ≤ 3) (j-k)) g
  rw [← Nat.mul_assoc,← Nat.mul_assoc (3^(j-k)),← Nat.pow_add,← Nat.pow_add,
    show j-k+k=j by omega,e] at f
  have q := Nat.le_of_mul_le_mul_left f (Nat.pow_pos (by decide))
  omega

theorem obstruction (n m j k h : Nat) (small : m<n) (div : 3^h ∣ n-1)
    (full : count j n=j) (meet : go k m=go j n) :
    h+j < count k m ∧ h+j < k := by
  have le := noEarly n m j k small full meet
  have q : go (k-j+j) m=go j n := by rw [Nat.sub_add_cancel (by omega : j ≤ k),meet]
  have u := delay n m j (k-j) h (by omega) small div full q
  rw [Nat.sub_add_cancel (by omega : j ≤ k)] at u
  have f := (bounds k m).2.2.1
  omega
end EE
#print axioms EE.obstruction

namespace EE
open Leaf ED
theorem extra (n m j k h : Nat) (small : m<n) (div : 3^h ∣ n-1)
    (hp : 1 ≤ h) (full : count j n=j) (meet : go k m=go j n) :
    h+j+2 ≤ k ∧ h+j+1 ≤ count k m ∧ 2*h+3 ≤ k+count k m-2*j := by
  obtain ⟨u,v⟩ := obstruction n m j k h small div full meet
  have b := (bounds k m).2.2.1
  have ne : count k m ≠ k := by
    intro all
    have d := (bounds k m).2.2.2 all
    have e := (bounds j n).2.2.2 full
    rw [meet, ← Nat.mul_succ,← Nat.mul_succ] at d
    rw [← Nat.mul_succ,← Nat.mul_succ] at e
    have g : 3 ∣ 2^(k-j)*n.succ := by
      have z : 3^j*(2^(k-j)*n.succ) = 3^j*(3^(k-j)*m.succ) := by
        rw [Nat.mul_left_comm, ← e, ← Nat.mul_assoc, ← Nat.pow_add,
          Nat.sub_add_cancel (by omega : j ≤ k),d,← Nat.mul_assoc,← Nat.pow_add,
          show j+(k-j)=k by omega]
      have f := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 3)) z
      rw [f]
      exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 3 (by omega : 1 ≤ k-j)) _
    have c : Nat.gcd 3 (2^(k-j)) = 1 := by
      rw [Nat.gcd_comm]
      apply Nat.gcd_pow_left_of_gcd_eq_one
      decide
    have f := Nat.dvd_gcd (Nat.dvd_mul_right 3 n.succ) g
    rw [Nat.gcd_mul_right,c,Nat.one_mul] at f
    have t : 3 ∣ n-1 := Nat.dvd_trans (Nat.pow_dvd_pow 3 hp) div
    omega
  omega
end EE
#print axioms EE.extra
