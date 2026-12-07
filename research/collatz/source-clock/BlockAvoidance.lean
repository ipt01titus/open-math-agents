import ProgressionGate
import WindowCount

namespace BlockAvoidance
open IndexWords ProgressionGate WindowCount

theorem total_const (n c : Nat) : total n (fun _=>c)=n*c := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp [total,ih,Nat.succ_mul]

theorem append (a b : Nat) (f : Nat→Nat) :
    total (a+b) f= total a f + total b (fun i=>f (a+i)) := by
  induction b with
  | zero => simp [total]
  | succ b ih => simp [total,ih,Nat.add_assoc]

theorem rectangle (r s : Nat) (f : Nat→Nat) :
    total (r*s) f=total r (fun i=>total s (fun z=>f (r*z+i))) := by
  induction s with
  | zero => simp [total,total_const]
  | succ s ih =>
    rw [Nat.mul_succ,append,ih]
    simp only [total,WindowCount.add]

theorem puncture (n r c : Nat) :
    total n (fun i=>if i=r then 0 else c)+(if r<n then c else 0)=n*c := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    simp only [total,Nat.succ_mul]
    by_cases p : n=r
    · subst r; simp_all
    · by_cases t : r<n
      · simp_all [show r<n+1 by omega]
      · simp_all [show ¬ r<n+1 by omega]

/-- Absence of a block of h consecutive even steps among q disjoint blocks. -/
def avoids (h : Nat) : Nat → Nat → Bool
  | 0,_ => true
  | q+1,x => decide (x%2^h≠0) && avoids h q (walk h x)

theorem avoid_count (h q d b : Nat) (odd : d%2=1) :
    total (2^(h*q)) (fun i=>flag (avoids h q (b+d*i)=true))≤(2^h-1)^q := by
  induction q generalizing d b with
  | zero => simp [total,flag,avoids]
  | succ q ih =>
    let R := 2^h
    let N := 2^(h*q)
    let V := (2^h-1)^q
    obtain ⟨r,u,small,eq⟩ := divisibility_lane h b d odd
    change r<R at small
    have localBound (i : Nat) :
        total N (fun z=>flag (avoids h (q+1) (b+d*(R*z+i))=true))≤if i=r then 0 else V := by
      let x := b+d*i
      let c := 3^(odds h x)*d
      have shift (z : Nat) : b+d*(R*z+i)=x+2^h*(d*z) := by dsimp [x,R]; grind only
      have md (z : Nat) : (x+2^h*(d*z))%2^h=x%2^h := by
        rw [Nat.add_comm,Nat.mul_add_mod_self_left]
      by_cases hit : x%2^h=0
      · have f (z : Nat) : flag (avoids h (q+1) (b+d*(R*z+i))=true)=0 := by
          simp [shift,avoids,md,hit,flag]
        rw [same _ f,total_const]; simp
      · have ne : i≠r := by
          intro z; apply hit; change (b+d*i)%2^h=0; rw [z,eq]; simp
        have oc : c%2=1 := by simp [c,Nat.mul_mod,Nat.pow_mod,odd]
        have f (z : Nat) : flag (avoids h (q+1) (b+d*(R*z+i))=true)=
            flag (avoids h q (walk h x+c*z)=true) := by
          simp only [shift,avoids,md,(lift h x (d*z)).2]; simp [hit,c,Nat.mul_assoc,flag]
        rw [if_neg ne,same _ f]; exact ih c (walk h x) oc
    have eqN : 2^(h*(q+1))=R*N := by dsimp [R,N]; rw [Nat.mul_succ,Nat.pow_add,Nat.mul_comm]
    rw [eqN,rectangle,Nat.pow_succ]
    have z := mono R localBound
    have pu := puncture R r V
    rw [if_pos small] at pu
    have sr : R=(R-1)+1 := by have pos : 0<R := Nat.pow_pos (by decide); omega
    have form : R*V=(R-1)*V+V := by conv => lhs; rw [sr,Nat.succ_mul]
    change _≤V*(R-1); rw [Nat.mul_comm]; omega

theorem walk_sum (a b x : Nat) : walk (a+b) x=walk b (walk a x) := by
  induction a generalizing x with
  | zero => simp [walk]
  | succ a ih => rw [Nat.succ_add,walk,walk,ih]

theorem find_run (h q x : Nat) (hit : avoids h q x=false) :
    ∃ t, t+h≤h*q ∧ walk t x%2^h=0 := by
  induction q generalizing x with
  | zero => simp [avoids] at hit
  | succ q ih =>
    by_cases yes : x%2^h=0
    · exact ⟨0,by rw [Nat.mul_succ]; omega,yes⟩
    · have tail : avoids h q (walk h x)=false := by simpa [avoids,yes] using hit
      obtain ⟨t,cap,eq⟩ := ih (walk h x) tail
      exact ⟨h+t,by rw [Nat.mul_succ]; omega,by rw [walk_sum,eq]⟩

#print axioms avoid_count
end BlockAvoidance
