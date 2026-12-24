import EG
import EF
namespace EG
open Leaf ED EC

def Class (n : Nat) := ∃ b, n=136+2187*b ∧ b%3≠1

theorem entry (b : Nat) :
    let m := 127+2048*b
    go 11 m=3*(136+2187*b)+2 ∧ count 11 m=8 ∧ live 11 m 0=1 := by
  intro m
  have eq : m=127+2^11*b := rfl
  rw [eq,affine,cylinder,show count 11 127=8 by decide,show go 11 127=410 by decide]
  refine ⟨by omega,rfl,?_⟩
  apply (meaning _ _ _).2
  intro j hj le
  rw [show 2^11*b=2^j*(2^(11-j)*b) by
    rw [← Nat.mul_assoc,← Nat.pow_add,show j+(11-j)=11 by omega],cylinder]
  exact (meaning _ _ _).1 (by decide : live 11 127 0=1) j hj le

theorem join01 (n r a b : Nat) (eq : n=136+2187*b)
    (full : count r n=r) (endpt : go r n=12*a+2) :
    let m := 127+2048*b
    go (11+r+2) m=9*a+2 ∧ count (11+r+2) m=r+8 ∧ go (11+r) m=36*a+8 := by
  intro m
  obtain ⟨p,q,_⟩ := entry b
  rw [← eq] at p
  have c : count r (3*n+2)=r ∧ go r (3*n+2)=3*go r n+2 := by
    obtain ⟨_,u,v⟩ := rise r n full
    rw [count] at u
    rw [go] at v
    rw [show T (2*n+1)=3*n+2 by unfold T;split <;> omega] at u v
    omega
  have e : go (11+r) m=36*a+8 := by rw [(EE.add 11 r m).1,p,c.2,endpt];omega
  have f : count (11+r) m=r+8 := by rw [(EE.add 11 r m).2,p,q,c.1];omega
  rw [(EE.add (11+r) 2 m).1,(EE.add (11+r) 2 m).2,e,f]
  have g : T (36*a+8)=18*a+4 := by unfold T; split <;> omega
  have t : T (18*a+4)=9*a+2 := by unfold T; split <;> omega
  simp only [go,count,g,t]
  simp [show (36*a+8)%2=0 by omega,show (18*a+4)%2=0 by omega]

theorem reverseCredit (k n s : Nat) (avoid : ∀ l, sync l n=false)
    (bad : Always n s) : live k (3*n+2) (s+27)=1 := by
  induction k generalizing n s with
  | zero => rfl
  | succ k ih =>
    by_cases h : n%2=0
    · have a := avoid 0
      simp [sync] at a
      let v := (n/2*3+1)/2
      have g := (even (x:=n) (y:=n/2) (by omega)).1 bad
      have c := (odd (x:=n/2) (y:=v) (by omega) (by unfold v;omega)).1 g.2
      have d : Always (3*n+2) (s+27) := by
        apply (even (y:=2*v) (by unfold v;omega)).2
        refine ⟨by omega,?_⟩
        apply (even (y:=v) (by omega)).2
        exact ⟨by omega,mono c (by omega)⟩
      exact d _
    · have t : T (3*n+2)=3*T n+2 := by unfold T;split <;> omega
      have g := (odd (x:=n) (y:=T n) (by omega) (by unfold T;split <;> omega)).1 bad
      have u (l : Nat) : sync l (T n)=false := by
        have v := avoid (l+1)
        rw [sync,if_neg h] at v
        exact v
      rw [live,if_neg (by omega : ¬(3*n+2)%2=0),t,show s+27+10=s+10+27 by omega]
      exact ih _ _ u g

theorem forces (n s k : Nat) (cut : sync k n=true)
    (low : s≤30) (bad : Always n s) :
    n%2=1 ∧ Always (T n) (s+10) ∧ sync (k-1) (T n)=true := by
  have neq : n%4 ≠ 0 := by
    intro e
    have p := (even (x:=n) (y:=n/2) (by omega)).1 bad
    have q := (even (x:=n/2) (y:=n/4) (by omega)).1 p.2
    omega
  cases k with
  | zero => simp [sync,neq] at cut
  | succ k =>
    rw [sync] at cut
    split at cut
    · simp [neq] at cut
    · exact ⟨by omega,(odd (x:=n) (y:=T n) (by omega)
        (by unfold T;split <;> omega)).1 bad,cut⟩

theorem noSync (n : Nat) (avoid : EF.Avoid n) (bad : Bad n) :
    ∀ k, sync k n=false := by
  intro k
  by_cases cut : sync k n=true
  · obtain ⟨a,p,u⟩ := forces n 0 k cut (by decide) bad
    obtain ⟨b,q,v⟩ := forces _ _ _ u (by decide) p
    obtain ⟨c,d,w⟩ := forces _ _ _ v (by decide) q
    have e := (forces _ _ _ w (by decide) d).1
    have rel (z : Nat) (h : z%2=1) : 2*T z=3*z+1 := by unfold T; split <;> omega
    have i := rel _ a
    have j := rel _ b
    have t := rel _ c
    exact avoid 0 k (by simp [count]) (show n%16=15 by omega)
  · simpa using cut

theorem transfer (n b : Nat) (eq : n=136+2187*b)
    (avoid : EF.Avoid n) (bad : Bad n) : Bad (127+2048*b) := by
  let m := 127+2048*b
  obtain ⟨p,q,u⟩ := entry b
  rw [← eq] at p
  intro k
  apply (meaning k m 0).2
  intro j hj le
  by_cases h : j≤11
  · exact (meaning _ _ _).1 u j hj h
  · have g := (meaning _ _ _).1
      (reverseCredit (j-11) n 0 (noSync n avoid bad) bad) (j-11) (by omega) (by omega)
    have t := (EE.add 11 (j-11) m).2
    rw [show 11+(j-11)=j by omega,p,q] at t
    omega

theorem exclude (n : Nat) (bad : Bad n)
    (least : ∀ m, m<n → m%3 ≠ 0 → ¬ Bad m) : ¬ Class n := by
  rintro ⟨b,eq,rest⟩
  have avoid := EF.restrict n (domain bad).1 bad least
  exact least _ (by show 127+2048*b<n;omega) (by omega) (transfer n b eq avoid bad)
end EG
#print axioms EG.join01
#print axioms EG.exclude

namespace EG
open Leaf ED EC
theorem reduce (D : Nat) :
    (∀ n, Target n → Wins n) ↔
    (∀ n, Spare D n → EF.Avoid n → ¬ Class n → Wins n) := by
  constructor
  · exact fun g n c _ _ => g n c.1.1
  · intro g
    have aux (n : Nat) : n%3 ≠ 0 → ¬ Bad n := by
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro cop h
        have a := minimal n h cop ih
        apply (wins n).1 (g n ⟨a,?_⟩ (EF.restrict n a.1.1 h ih) (exclude n h ih)) h
        intro l m _ _ ok eq
        apply Classical.byContradiction
        intro co
        obtain ⟨t,lt,p,b⟩ := ED.smaller l m n ok eq co h
        exact ih t lt p b
    intro n t
    have a := t.2.2
    unfold A at a
    exact (wins n).2 (aux n (by omega))
end EG
#print axioms EG.reduce
