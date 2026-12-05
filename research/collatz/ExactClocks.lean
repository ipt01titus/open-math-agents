import Std

/-! First hitting times in residue classes modulo powers of 2 and 3.
The orbit and affine prefix lemmas are reused from the prior cylinder certificate. -/
namespace CollatzPointwiseWindows

def step (n : Nat) : Nat := if n % 2 = 0 then n/2 else 3*n+1

def orbit : Nat → Nat → Nat
  | 0, x => x
  | t+1, x => orbit t (step x)

theorem orbit_add (u v x : Nat) : orbit (u+v) x=orbit v (orbit u x) := by
  induction u generalizing x with
  | zero => simp [orbit]
  | succ u ih => simpa [Nat.succ_add,orbit] using ih (step x)

end CollatzPointwiseWindows
namespace CollatzCylinderDeadline
open CollatzPointwiseWindows

/-- A shortcut pairs an odd operation with its compulsory halving. -/
def bit (x : Nat) := if x % 2 = 0 then 0 else 1
def shortcut (x : Nat) := if x % 2 = 0 then x/2 else (3*x+1)/2
def endValue : Nat → Nat → Nat
  | 0, x => x
  | d+1, x => endValue d (shortcut x)
def odds : Nat → Nat → Nat
  | 0, _ => 0
  | d+1, x => bit x + odds d (shortcut x)

private theorem block (b z : Nat) :
    orbit (1+bit b) (b+2*z) = shortcut b+3^(bit b)*z := by
  by_cases h : b%2=0
  · simp [bit,shortcut,h,orbit,step]; omega
  · have even : (3*(b+2*z)+1)%2=0 := by omega
    simp [bit,shortcut,h,orbit,step,even]; omega

/-- The coefficient of the lift counts only the odd operations in the prefix. -/
theorem lift_word (d b q : Nat) :
    orbit (d+odds d b) (b+2^d*q) = endValue d b + 3^(odds d b)*q := by
  induction d generalizing b q with
  | zero => simp [odds,endValue,orbit]
  | succ d ih =>
    simp only [odds,endValue]
    rw [show d+1+(bit b+odds d (shortcut b)) =
        (1+bit b)+(d+odds d (shortcut b)) by omega,orbit_add,
      show b+2^(d+1)*q=b+2*(2^d*q) by rw [Nat.pow_succ]; grind only,block,
      show 3^(bit b)*(2^d*q)=2^d*(3^(bit b)*q) by grind only,ih,Nat.pow_add]
    grind only

theorem halvings (h w : Nat) : orbit h (2^h*w)=w := by
  induction h with
  | zero => simp [orbit]
  | succ h ih =>
    rw [Nat.pow_succ,show 2^h*2*w=2*(2^h*w) by grind only]
    simpa [orbit,step] using ih

private theorem cycle_le (s x : Nat) (hx : x=1 ∨ x=2 ∨ x=4) : orbit s x≤4 := by
  induction s generalizing x with
  | zero => change x≤4; omega
  | succ s ih => apply ih; rcases hx with rfl|rfl|rfl <;> decide

end CollatzCylinderDeadline

namespace CollatzExactClocks
open CollatzPointwiseWindows CollatzCylinderDeadline

private theorem period (s : Nat) :
    ∃ v : Int, (2:Int)^(2*3^s) = 1+3*(3:Int)^s*(1+3*v) := by
  induction s with
  | zero => exact ⟨0, rfl⟩
  | succ s ih =>
    obtain ⟨v,h⟩ := ih
    let m := (3:Int)^s
    let a := 1+3*v
    refine ⟨v+m*a*a+m*m*a*a*a, ?_⟩
    rw [show 2*3^(s+1)=2*3^s+(2*3^s+2*3^s) by rw [Nat.pow_succ]; omega,
        Int.pow_add,Int.pow_add,h,Int.pow_succ]
    dsimp [m,a]
    grind only

private theorem lift_log (s : Nat) (w : Int) (hw : w%3 ≠ 0) :
    ∃ l<2*3^s, ∃ q : Int, (2:Int)^l=w+3*(3:Int)^s*q := by
  induction s with
  | zero =>
    by_cases h : w%3=1
    · exact ⟨0,by decide,(1-w)/3,by simp; omega⟩
    · exact ⟨1,by decide,(2-w)/3,by simp; omega⟩
  | succ s ih =>
    obtain ⟨l,hl,q,hq⟩ := ih
    obtain ⟨v,hv⟩ := period s
    let m := (3:Int)^s
    let a := 1+3*v
    let x := (2:Int)^l
    let L := 2*3^s
    change x=w+3*m*q at hq
    change (2:Int)^L=1+3*m*a at hv
    have ux : x%3≠0 := by
      have h : x=w+3*(m*q) := by rw [hq]; grind only
      omega
    let b := x*a
    have ub : b%3=x%3 := by
      have h : b=x+3*(x*v) := by dsimp [b,a]; grind only
      omega
    let q₁ := q+b
    let q₂ := q+2*b+3*(m*a*b)
    have one : (2:Int)^(l+L)=w+3*m*q₁ := by
      rw [Int.pow_add,hv]; change x*(1+3*m*a)=_
      dsimp [q₁,b]; grind only
    have two : (2:Int)^(l+L+L)=w+3*m*q₂ := by
      rw [Int.pow_add,Int.pow_add,hv]; change x*(1+3*m*a)*(1+3*m*a)=_
      dsimp [q₂,b]; grind only
    have mag : 2*3^(s+1)=3*L := by dsimp [L]; rw [Nat.pow_succ]; omega
    have finish (i : Nat) (r : Int) (hi : i<3*L) (hr : r%3=0)
        (eq : (2:Int)^i=w+3*m*r) :
        ∃ j<2*3^(s+1), ∃ k : Int, (2:Int)^j=w+3*(3:Int)^(s+1)*k := by
      refine ⟨i,mag ▸ hi,r/3,?_⟩
      have splitR : r=3*(r/3) := by omega
      rw [eq,Int.pow_succ]; change w+3*m*r=w+3*(m*3)*(r/3)
      calc
        _ = w+3*m*(3*(r/3)) := congrArg (fun z => w+3*m*z) splitR
        _ = _ := by grind only
    change l<L at hl
    by_cases h0 : q%3=0
    · exact finish l q (by omega) h0 hq
    by_cases h1 : q₁%3=0
    · exact finish (l+L) q₁ (by omega) h1 one
    · apply finish (l+L+L) q₂ (by omega) _ two
      dsimp [q₁] at h1
      dsimp [q₂]
      have hb : b%3=1 ∨ b%3=2 := by omega
      have hq' : q%3=1 ∨ q%3=2 := by omega
      rcases hb with hb|hb <;> rcases hq' with hq'|hq' <;> omega

private theorem two_unit (k : Nat) : (2:Int)^k%3=1 ∨ (2:Int)^k%3=2 := by
  induction k with
  | zero => decide
  | succ k ih => rw [Int.pow_succ,Int.mul_emod]; rcases ih with h|h <;> rw [h] <;> decide

/-- After a prefix that lands on a power above the 1-4-2 cycle, the first
    hit is exactly j halvings later. -/
private theorem first_from_peak (n t j : Nat) (hj : 3≤j) (visit : orbit t n=2^j) :
    orbit (t+j) n=1 ∧ ∀ i<t+j, orbit i n≠1 := by
  constructor
  · rw [orbit_add,visit]; simpa using halvings j 1
  · intro i hi bad
    by_cases h : i≤t
    · have eq : i+(t-i)=t := by omega
      have small := CollatzCylinderDeadline.cycle_le (t-i) 1 (Or.inl rfl)
      rw [←bad,←orbit_add,eq,visit] at small
      have big : 8≤2^j := Nat.pow_le_pow_right (by decide : 0<2) hj
      omega
    · let u := i-t
      have eq : t+u=i := by dsimp [u]; omega
      have ej : u+(j-u)=j := by dsimp [u]; omega
      have big := Nat.one_lt_pow (n:=j-u) (by dsimp [u]; omega) (by decide : 1<2)
      rw [←eq,orbit_add,visit,←ej,Nat.pow_add,halvings] at bad
      omega

/-- Every mixed residue class realizes every sufficiently large exact clock.
    K counts tail halvings, with one additional odd operation. -/
theorem every_large_clock (d e b K : Nat)
    (room : 2*3^(odds d b+e)+2 ≤ K)
    (height : endValue d b ≤ 5*2^(K-4)) :
    ∃ q : Nat, let n := b+2^d*(3^e*q)
               let t := d+odds d b+K+1
               orbit t n=1 ∧ ∀ i<t, orbit i n≠1 := by
  let s := odds d b+e
  let y := endValue d b
  let w := (2:Int)^K-3*(y:Int)
  have hw : w%3≠0 := by
    have := two_unit K
    dsimp [w]; omega
  obtain ⟨l,hl,c,hc⟩ := lift_log s w hw
  let j := K-l
  have splitK : l+j=K := by dsimp [j]; dsimp [s] at hl; omega
  have hj : 3≤j := by dsimp [j]; dsimp [s] at hl; omega
  have delta : (2:Int)^K-(2:Int)^l = 3*((y:Int)-(3:Int)^s*c) := by
    dsimp [w] at hc; grind only
  have dj : (2:Int)^j%3=1 := by
    rw [←splitK,Int.pow_add] at delta
    have h : ((2:Int)^l*((2:Int)^j-1))%3=0 := by
      have h' : (2:Int)^l*((2:Int)^j-1)=3*((y:Int)-(3:Int)^s*c) := by grind only
      rw [h']; omega
    rw [Int.mul_emod] at h
    have hu := two_unit l
    rcases hu with hu|hu <;> rw [hu] at h <;> omega
  have j4 : 4≤j := by
    have hn : j≠3 := by
      intro eq; rw [eq] at dj; contradiction
    omega
  let z := (2^j-1)/3
  have div3 : (2^j:Nat)%3=1 := by
    have cast : ((2^j:Nat):Int) = (2:Int)^j := Int.natCast_pow 2 j
    rw [←cast] at dj; omega
  have powerpos : 0<(2:Nat)^j := Nat.pow_pos (by decide)
  have eqz : 3*z+1=2^j := by dsimp [z]; omega
  have even : (2:Nat)^j%2=0 := by
    have splitJ : j=(j-1)+1 := by omega
    conv => lhs; lhs; rw [splitJ,Nat.pow_succ]
    omega
  have odd : z%2≠0 := by omega
  have stepz : step z=2^j := by simp [step,odd,eqz]
  let a := 2^l*z
  have eqA : 3*a+2^l=2^K := by
    rw [←splitK,Nat.pow_add,←eqz]; dsimp [a]; grind only
  have aLow : 5*2^(K-4)≤a := by
    have cut : l≤K-4 := by omega
    have lp := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) cut
    have idx : K-4+4=K := by omega
    have top : (2:Nat)^K=2^(K-4)*16 := by conv => lhs; rw [←idx,Nat.pow_add]
    omega
  have yLow : y≤a := Nat.le_trans height aLow
  have eqAi : (a:Int)=(y:Int)-(3:Int)^s*c := by
    have eq := congrArg (fun u:Nat => (u:Int)) eqA
    change ((3*a+2^l:Nat):Int)=((2^K:Nat):Int) at eq
    simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow,Int.cast_ofNat_Int] at eq
    omega
  have nonpos : c≤0 := by
    have hp : (0:Int)<3^s := Int.pow_pos (by decide)
    have hle : (y:Int)≤(a:Int) := Int.ofNat_le.mpr yLow
    by_cases h : c≤0
    · exact h
    · have := Int.mul_pos hp (show 0<c by omega)
      omega
  let q := (-c).toNat
  have hq : (q:Int) = -c := Int.toNat_of_nonneg (by omega)
  have roweq : y+3^s*q=a := by
    apply Int.ofNat_inj.mp
    simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow]
    rw [hq]; grind only
  let n := b+2^d*(3^e*q)
  let D := d+odds d b
  have visit : orbit D n=a := by
    have h := lift_word d b (3^e*q)
    change orbit D n=y+3^(odds d b)*(3^e*q) at h
    rw [←Nat.mul_assoc,←Nat.pow_add] at h
    exact h.trans roweq
  have peak : orbit (D+l+1) n=2^j := by
    rw [orbit_add,orbit_add,visit]; change orbit 1 (orbit l (2^l*z))=2^j
    rw [halvings]; exact stepz
  refine ⟨q,?_⟩
  change orbit (D+K+1) n=1 ∧ ∀ i<D+K+1, orbit i n≠1
  rw [show D+K+1=D+l+1+j by omega]
  exact first_from_peak _ _ _ hj peak

/-- The first hitting times of positive members contain an infinite tail. -/
theorem cofinite_first_times (d e b : Nat) :
    ∃ B, ∀ t≥B, ∃ q : Nat,
      let n := b+2^d*(3^e*q)
      0<n ∧ orbit t n=1 ∧ ∀ i<t, orbit i n≠1 := by
  let D := d+odds d b
  let H := max (2*3^(odds d b+e)+2) (endValue d b+4)
  refine ⟨D+H+1,?_⟩
  intro t ht
  let K := t-(D+1)
  have room : 2*3^(odds d b+e)+2≤K := by
    have := Nat.le_max_left (2*3^(odds d b+e)+2) (endValue d b+4)
    dsimp [K,H] at *; omega
  have large : endValue d b≤K-4 := by
    have := Nat.le_max_right (2*3^(odds d b+e)+2) (endValue d b+4)
    dsimp [K,H] at *; omega
  have hp := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) large
  have hy := Nat.lt_two_pow_self (n:=endValue d b)
  obtain ⟨q,hq⟩ := every_large_clock d e b K room (by omega)
  have clock : d+odds d b+K+1=t := by dsimp [D,K] at *; omega
  dsimp only at hq
  rw [clock] at hq
  refine ⟨q,?_,hq⟩
  have zero_orbit (i : Nat) : orbit i 0=0 := by
    induction i with
    | zero => rfl
    | succ i ih => simpa [orbit,step] using ih
  by_cases z : b+2^d*(3^e*q)=0
  · have h := hq.1
    rw [z,zero_orbit] at h
    contradiction
  · omega

#print axioms cofinite_first_times
#print axioms every_large_clock
end CollatzExactClocks

-- Concrete witnesses, with first hitting time measured in ordinary steps.
example : CollatzPointwiseWindows.orbit 25 145635 = 1 ∧
    (List.range 25).all (fun i => CollatzPointwiseWindows.orbit i 145635 != 1) := by decide
example : CollatzPointwiseWindows.orbit 26 309475 = 1 ∧
    (List.range 26).all (fun i => CollatzPointwiseWindows.orbit i 309475 != 1) := by decide
example : CollatzPointwiseWindows.orbit 27 620771 = 1 ∧
    (List.range 27).all (fun i => CollatzPointwiseWindows.orbit i 620771 != 1) := by decide
