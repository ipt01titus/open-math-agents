import EH
namespace EI
open Leaf ED EC
theorem card {S R : List Nat} (nd : S.Nodup) (sub : S ⊆ R) :
    S.length ≤ R.length := by
  induction S generalizing R with
  | nil => simp
  | cons a S ih =>
    obtain ⟨p,q⟩ := List.nodup_cons.mp nd
    have mem : a ∈ R := sub (by simp)
    have h : S ⊆ R.erase a := by
      intro b hb
      have ne : b≠a := by intro eq;subst b;contradiction
      exact (List.mem_erase_of_ne ne).2 (sub (by simp [hb]))
    have l := ih q h
    rw [List.length_erase_of_mem mem] at l
    have pos := List.length_pos_of_mem mem
    simp only [List.length_cons];omega

theorem clean (B : List Nat) : ∃ R : List Nat, R.Nodup ∧ ∀ x, x ∈ R ↔ x ∈ B := by
  induction B with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons b B ih =>
    obtain ⟨R,nd,eq⟩ := ih
    by_cases h : b ∈ R
    · refine ⟨R,nd,?_⟩
      intro x
      rw [List.mem_cons,← eq]
      by_cases e : x=b <;> simp [e,h]
    · exact ⟨b::R,List.nodup_cons.mpr ⟨h,nd⟩,by simp [eq]⟩

def span (A : List Nat) (k : Nat) :=
  A.flatMap (fun x => (List.range k).map (fun i => go i x))

theorem memSpan (A : List Nat) (k x : Nat) :
    x ∈ span A k ↔ ∃ a ∈ A, ∃ i<k, go i a=x := by
  simp [span]

theorem size (A : List Nat) (k : Nat) : (span A k).length=A.length*k := by
  induction A with
  | nil => simp [span]
  | cons a A ih =>
    unfold span at *
    simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_range,
      List.length_cons,ih,Nat.succ_mul,Nat.add_comm k]

theorem bounded (A S : List Nat)
    (h : ∀ x ∈ S, ∃ a ∈ A, ∃ i, go i a=x) :
    ∃ k, S ⊆ span A k := by
  induction S with
  | nil => exact ⟨0,by simp⟩
  | cons x S ih =>
    obtain ⟨a,p,i,q⟩ := h x (by simp)
    obtain ⟨k,g⟩ := ih (fun y hy => h y (by simp [hy]))
    refine ⟨k+i+1,?_⟩
    intro z hz
    apply (memSpan _ _ _).mpr
    rcases List.mem_cons.mp hz with rfl|u
    · exact ⟨a,p,i,by omega,q⟩
    obtain ⟨b,r,j,v,t⟩ := (memSpan _ _ _).mp (g u)
    exact ⟨b,r,j,by omega,t⟩

-- Arbitrary hitting times. I covers the J-step images of S.
theorem compress (A S I : List Nat) (J : Nat) (nd : S.Nodup)
    (h : ∀ x ∈ S, ∃ a ∈ A, ∃ i, go i a=x)
    (cover : ∀ x ∈ S, go J x ∈ I) :
    S.length ≤ A.length*J + I.length := by
  obtain ⟨k,b⟩ := bounded A S h
  obtain ⟨R,u,e⟩ := clean (span A k)
  let D := R.filter (fun x => decide (x ∉ S))
  have dm (x : Nat) : x ∈ D ↔ x ∈ R ∧ x ∉ S := by simp [D]
  have sub : S++D ⊆ R := by
    intro x hx
    rcases List.mem_append.mp hx with g|g
    · exact (e x).mpr (b g)
    · exact ((dm x).mp g).1
  have unique : (S++D).Nodup := by
    apply List.pairwise_append.mpr
    refine ⟨nd,List.Pairwise.filter _ u,?_⟩
    intro x hx y hy eq
    subst y
    exact ((dm x).mp hy).2 hx
  have bound : R ⊆ span A J ++ (I ++ D.map (go J)) := by
    intro x hx
    obtain ⟨a,p,i,l,q⟩ := (memSpan _ _ _).mp ((e x).mp hx)
    apply List.mem_append.mpr
    by_cases cut : i<J
    · exact Or.inl ((memSpan _ _ _).mpr ⟨a,p,i,cut,q⟩)
    right
    have v : go J (go (i-J) a)=x := by
      rw [← (EE.add (i-J) J a).1,Nat.sub_add_cancel (by omega : J≤i),q]
    apply List.mem_append.mpr
    by_cases g : go (i-J) a ∈ S
    · exact Or.inl (v ▸ cover _ g)
    · right
      refine List.mem_map.mpr ⟨go (i-J) a, (dm _).mpr ⟨?_,g⟩,v⟩
      exact (e _).mpr ((memSpan _ _ _).mpr ⟨a,p,i-J,by omega,rfl⟩)
  have f := card unique sub
  have t := card u bound
  simp only [List.length_append,List.length_map,size] at f t
  omega
end EI
#print axioms EI.compress

namespace EI
open Leaf ED EC

def mass : Nat → Nat → Nat
 | 0,_ => 1
 | j+1,x => (if x%2=0 then 2 else 3)*mass j (T x)

theorem form (j x : Nat) :
    mass j x = 3^(count j x)*2^(j-count j x) := by
  induction j generalizing x with
  | zero => simp [count,mass]
  | succ j ih =>
    have b := (EE.bounds j (T x)).2.2.1
    rw [mass,count,ih]
    by_cases h : x%2=0
    · rw [if_pos h,h,Nat.zero_add,show j+1-count j (T x)=j-count j (T x)+1 by omega,
        Nat.pow_succ]
      ac_rfl
    · rw [if_neg h,show x%2=1 by omega,show j+1-(1+count j (T x))=j-count j (T x) by omega,
        Nat.pow_add,Nat.pow_one]
      ac_rfl

theorem scalar (j a : Nat) (f : Nat → Nat) :
    row j (fun i => a*f i)=a*row j f := by
  induction j generalizing f with
  | zero => rfl
  | succ j ih => rw [row,row,ih (fun i => f (2*i)),ih (fun i => f (2*i+1)),Nat.mul_add]

theorem moment (j x d : Nat) (odd : d%2=1) :
    row j (fun i => mass j (x+d*i))=5^j := by
  induction j generalizing x d with
  | zero => rfl
  | succ j ih =>
    have half (y : Nat) : row j (fun i => mass (j+1) (y+d*(2*i))) =
        (if y%2=0 then 2 else 3)*5^j := by
      have par (i : Nat) : (y+d*(2*i))%2 = y%2 := by rw [Nat.mul_left_comm d 2];omega
      simp only [mass,par,shift]
      rw [scalar,ih _ _ (by split <;> omega)]
    have idx (i : Nat) : x+d*(2*i+1)=x+d+d*(2*i) := by rw [Nat.mul_add,Nat.mul_one];omega
    rw [row,Nat.pow_succ]
    simp only [idx,half]
    split <;> split <;> omega

theorem heavy (q x : Nat) (p : 3*q ≤ count (5*q) x) :
    108^q ≤ mass (5*q) x := by
  let c := count (5*q) x
  have b : c≤5*q := (EE.bounds (5*q) x).2.2.1
  have a : 3*q≤c := p
  have t := Nat.pow_le_pow_left (by decide : 2≤3) (c-3*q)
  rw [form]
  change _ ≤ 3^c*2^(5*q-c)
  calc
    _ = 3^(3*q)*2^(2*q) := by rw [Nat.pow_mul,Nat.pow_mul,← Nat.mul_pow]
    _ = 3^(3*q)*(2^(c-3*q)*2^(5*q-c)) := by rw [← Nat.pow_add,show c-3*q+(5*q-c)=2*q by omega]
    _ ≤ 3^(3*q)*(3^(c-3*q)*2^(5*q-c)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ t)
    _ = _ := by rw [← Nat.mul_assoc,← Nat.pow_add, Nat.add_sub_of_le a]

theorem mark (N M : Nat) (p : Nat → Bool) (f : Nat → Nat)
    (test : ∀ x, p x=true → M ≤ f x) :
    ((List.range N).filter p).length*M ≤ total N f := by
  induction N with
  | zero => simp [total]
  | succ n ih =>
    rw [List.range_succ,List.filter_append,List.length_append,total,Nat.add_mul]
    apply Nat.add_le_add ih
    cases e : p n with
    | false => simp [e]
    | true => simpa [e] using test n e

def large (q : Nat) := (List.range (2^(5*q))).filter
  (fun x => decide (3*q ≤ count (5*q) x))
theorem few (q : Nat) : (large q).length*108^q ≤ 3125^q := by
  have t := moment (5*q) 0 1 (by decide)
  rw [asTotal,Nat.pow_mul 5 5 q] at t
  simp only [Nat.one_mul,Nat.zero_add] at t
  change _ ≤ (5^5)^q
  rw [← t]
  exact mark _ _ _ _ (fun x e => heavy q x (by simpa using e))
end EI
#print axioms EI.few

namespace EI
open Leaf ED EC
theorem smallImage (q x : Nat) (lt : x<2^(5*q)) (low : count (5*q) x≤3*q) :
    go (5*q) x < 2*27^q := by
  let J := 5*q
  have b := (EE.bounds J x).2.1
  have l : 3^(count J x)*x ≤ 27^q*2^J := by
    have a := Nat.pow_le_pow_right (by decide : 0<3) low
    rw [Nat.pow_mul] at a
    exact Nat.mul_le_mul a (Nat.le_of_lt lt)
  have g : 3^J ≤ 27^q*2^J := by
    unfold J
    rw [Nat.pow_mul,Nat.pow_mul,← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by decide) q
  have pos : 0<2^J := Nat.pow_pos (by decide)
  apply Nat.lt_of_mul_lt_mul_left (a:=2^J)
  rw [show 2^J*(2*27^q)=2*(27^q*2^J) by ac_rfl]
  change 2^J*go J x < _
  omega

def seeds (j : Nat) := (List.range (2^j)).filter (fun x => live j x 0 == 1)

theorem sparse (j : Nat) : (seeds j).length ≤ F j 0 := by
  have t := uniform j 0 1 (by decide)
  simp only [Nat.one_mul,Nat.zero_add] at t
  rw [← t]
  have u := mark (2^j) 1 (fun x => live j x 0 == 1) (fun x => live j x 0)
     (by intro x e; change 1 ≤ live j x 0; simp at e; exact Nat.le_of_eq e.symm)
  rw [Nat.mul_one] at u
  exact u

theorem unlimited (q : Nat) (S : List Nat) (nd : S.Nodup)
    (bound : ∀ x ∈ S, x<2^(5*q))
    (hit : ∀ x ∈ S, ∃ m k, m<2^(5*q) ∧ 5*q≤k ∧ live k m 0=1 ∧ go k m=x) :
    S.length ≤ F (5*q) 0*(5*q) + (2*27^q + 3125^q/108^q) := by
  let J := 5*q
  let I := List.range (2*27^q) ++ (large q).map (go J)
  have reach : ∀ x ∈ S, ∃ m ∈ seeds J, ∃ k, go k m=x := by
    intro x hx
    obtain ⟨m,k,l,g,p,e⟩ := hit x hx
    have a : live J m 0=1 := (meaning _ _ _).2 fun i hi t =>
      (meaning _ _ _).1 p i hi (Nat.le_trans t g)
    exact ⟨m,List.mem_filter.mpr ⟨List.mem_range.mpr l,by simp [a]⟩,k,e⟩
  have cover : ∀ x ∈ S, go J x ∈ I := by
    intro x hx
    have t := bound x hx
    apply List.mem_append.mpr
    by_cases h : 3*q ≤ count (5*q) x
    · exact Or.inr (List.mem_map.mpr ⟨x,List.mem_filter.mpr
        ⟨List.mem_range.mpr t,by simp [h]⟩,rfl⟩)
    · exact Or.inl (List.mem_range.mpr (smallImage q x t (by omega)))
  have a := compress _ _ _ J nd reach cover
  simp only [I,List.length_append,List.length_range,List.length_map] at a
  have g : (large q).length ≤ 3125^q/108^q := (Nat.le_div_iff_mul_le (show 0<108^q from Nat.pow_pos (by decide))).mpr (few q)
  exact Nat.le_trans a (Nat.add_le_add (Nat.mul_le_mul_right J (sparse J))
    (Nat.add_le_add_left g _))
end EI
#print axioms EI.unlimited

namespace EI
open Leaf ED EC
theorem rate (q : Nat) (S : List Nat) (nd : S.Nodup)
    (bound : ∀ x ∈ S, x<32^q)
    (hit : ∀ x ∈ S, ∃ m k, m<32^q ∧ 5*q≤k ∧ live k m 0=1 ∧ go k m=x) :
    S.length ≤ (5*q+3)*29^q := by
  have eq : 2^(5*q)=32^q := Nat.pow_mul _ _ _
  rw [← eq] at bound hit
  apply Nat.le_trans (unlimited q S nd bound hit)
  have f : F (5*q) 0 ≤ 29^q := by
    have r := EH.thin (5*q)
    rw [Nat.pow_mul 1000, Nat.pow_mul (2*967) 5] at r
    have t := Nat.pow_le_pow_left (by decide : (2*967)^5 ≤ 29*1000^5) q
    rw [Nat.mul_pow 29] at t
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans r t) (Nat.pow_pos (by decide))
  have g : 3125^q/108^q ≤ 29^q := by
    have a := Nat.pow_le_pow_left (by decide : 3125 ≤ 29*108) q
    rw [Nat.mul_pow] at a
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.div_mul_le_self _ _) a)
      (Nat.pow_pos (by decide))
  have r := Nat.mul_le_mul_right (5*q) f
  have v := Nat.pow_le_pow_left (by decide : 27≤29) q
  rw [Nat.add_mul, Nat.mul_comm (5*q)]
  omega
end EI
#print axioms EI.rate
