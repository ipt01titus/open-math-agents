import CollatzCountCrossing
import CollatzExcursionBarrier

namespace CollatzGuardedSwitch.CountCrossing
set_option maxHeartbeats 3000000

private theorem universal_row (y : Int) :
    2*(weights y).2≤9*(weights y).1 := by
  unfold weights; dsimp only; repeat' split
  all_goals decide

private theorem high_blocks (n : Int) (t : Nat)
    (hi : 9*2^(E t n)≤2*3^(P t n)) : ¬crossing n t := by
  intro hit
  unfold crossing at hit
  have lo := Nat.mul_lt_mul_of_pos_left hit (by decide : 0<2)
  have row := Nat.mul_le_mul_right (2^(E t n)) (universal_row (F t n))
  have top := Nat.mul_le_mul_left (weights (F t n)).1 hi
  grind only

theorem halving_reserve (n : Int) (t j : Nat)
    (room : 9*2^(E t n+j)≤2*3^(P t n)) {s : Nat} (le : s≤j) :
    ¬crossing n (t+s) := by
  have odds := odds_add t s n
  have total := halving_count t n
  have later := halving_count (t+s) n
  have even : E (t+s) n≤E t n+j := by omega
  have odd : P t n≤P (t+s) n := by omega
  exact high_blocks _ _ (Nat.le_trans
    (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide) even))
    (Nat.le_trans room (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) odd))))

private theorem climb_odds (k : Nat) (m : Int) :
    P (2*k) ((2:Int)^k*m-1)=k := by
  induction k generalizing m with
  | zero => simp [P]
  | succ k ih =>
    let w := (2:Int)^k*m
    have eq : (2:Int)^(k+1)*m-1=2*w-1 := by rw [Int.pow_succ]; dsimp [w]; grind only
    have f (v : Int) : F 2 (2*v-1)=3*v-1 := by simp [F,step]; omega
    have p (v : Int) : P 2 (2*v-1)=1 := by simp [P,step]; omega
    have arg : 3*w-1=2^k*(3*m)-1 := by dsimp [w]; grind only
    rw [show 2*(k+1)=2+2*k by omega,eq,odds_add,f,p,arg,ih]; omega

private theorem climb_trace (k i : Nat) (m : Int) (le : i≤k) :
    let n := (2:Int)^k*m-1
    F (2*i) n=3^i*(2^(k-i)*m)-1 ∧ P (2*i) n=i ∧ E (2*i) n=i := by
  dsimp only
  have pow := Int.pow_add (2:Int) i (k-i)
  rw [show i+(k-i)=k by omega] at pow
  have arg : (2:Int)^k*m-1=2^i*(2^(k-i)*m)-1 := by rw [pow]; grind only
  rw [arg]
  have p := climb_odds i ((2:Int)^(k-i)*m)
  have sum := halving_count (2*i) ((2:Int)^i*(2^(k-i)*m)-1)
  exact ⟨Excursion.climb _ _,p,by omega⟩

private theorem intermediate_high (i : Nat) (pos : 0<i) :
    9*2^i≤2*3^(i+1) := by
  cases i with
  | zero => omega
  | succ i =>
    have le := Nat.pow_le_pow_left (by decide : 2≤3) i
    simp only [Nat.pow_succ]; omega

private theorem first_odd_row (n : Int) (unit : n%3≠2) :
    (weights (3*n+1)).2≤3*(weights (3*n+1)).1 := by
  unfold weights
  dsimp only
  repeat' split
  all_goals omega

theorem rise_prefix (k : Nat) (m : Int) (unit : ((2:Int)^k*m-1)%3≠2)
    (t : Nat) (early : t<2*k) :
    ¬crossing ((2:Int)^k*m-1) t := by
  let n := (2:Int)^k*m-1
  let i := t/2
  have lt : i<k := by dsimp [i]; omega
  obtain ⟨ft,p,e⟩ := climb_trace k i m (by omega)
  change F (2*i) n=_ at ft
  change P (2*i) n=i at p
  change E (2*i) n=i at e
  have pow : (2:Int)^(k-i)=2^(k-i-1)*2 := by
    calc
      (2:Int)^(k-i)=2^((k-i-1)+1) := by rw [show (k-i-1)+1=k-i by omega]
      _ = _ := Int.pow_succ _ _
  have parity : (F (2*i) n)%2≠0 := by
    rw [ft,pow]
    have eq : (3:Int)^i*((2^(k-i-1)*2)*m)-1=2*(3^i*2^(k-i-1)*m)-1 := by grind only
    rw [eq]; omega
  change ¬crossing n t
  by_cases even : t=2*i
  · rw [even]; unfold crossing
    rw [p,e]; simp [weights,parity]
    exact Nat.pow_le_pow_left (by decide) _
  · have eq : t=2*i+1 := by dsimp [i] at *; omega
    have f : F t n=3*(F (2*i) n)+1 := by rw [eq,time_add]; simp [F,step,parity]
    have pn := odds_add (2*i) 1 n
    rw [←eq,p] at pn
    have pp : P t n=i+1 := by simpa [P,parity] using pn
    have sum := halving_count t n
    have ee : E t n=i := by omega
    by_cases zero : i=0
    · have value : F (2*i) n=n := by simp [zero,F]
      rw [value] at f
      unfold crossing
      rw [pp,ee,f,zero]
      have h := first_odd_row n unit
      simp only [Nat.zero_add,Nat.pow_one,Nat.pow_zero,Nat.mul_one]
      omega
    · apply high_blocks; rw [pp,ee]; exact intermediate_high i (by omega)

/-- For n=2^k*m-1 with n not 2 mod 3 the clock cannot ring in this interval.
    There is no assumption on the unknown trajectory following the climb. -/
theorem long_wait (k j : Nat) (m : Int) (unit : ((2:Int)^k*m-1)%3≠2)
    (buffer : 9*2^(k+j)≤2*3^k) (t : Nat) (limit : t≤2*k+j) :
    ¬crossing ((2:Int)^k*m-1) t := by
  by_cases early : t<2*k
  · exact rise_prefix _ _ unit _ early
  · obtain ⟨_,p,e⟩ := climb_trace k k m (by omega)
    have room := halving_reserve ((2:Int)^k*m-1) (2*k) j
    rw [p,e] at room
    have h := room buffer (show t-2*k≤j by omega)
    rwa [show 2*k+(t-2*k)=t by omega] at h

private theorem joined_counts (n : Int) (s t : Nat) :
    E (s+t) n=E s n+E t (F s n) := by
  have := odds_add s t n
  have := halving_count s n
  have := halving_count (s+t) n
  have := halving_count t (F s n)
  omega

/-- Two consecutive climbs separated by one odd move and three halvings.
    The integer inequalities include an arbitrary final reserve j. -/
theorem two_rise_wait (a b j : Nat) (u : Int) (divides : (2:Int)^(b+2)=1+3^a*u)
    (unit : (2^a*(2*u)-1)%3≠2)
    (initial : 9*2^(a+5)≤2*3^a)
    (reserve : 9*2^(a+b+3+j)≤2*3^(a+b+1))
    (t : Nat) (lim : t≤2*a+4+2*b+j) : ¬crossing (2^a*(2*u)-1) t := by
  let n := (2:Int)^a*(2*u)-1
  let bridge := 2*a+4
  have f₁ := Excursion.climb a (2*u)
  have p₁ := climb_odds a (2*u)
  change F (2*a) n=_ at f₁
  change P (2*a) n=a at p₁
  have e₁ : E (2*a) n=a := by have := halving_count (2*a) n; omega
  have before : F (2*a) n=8*(2:Int)^b-3 := by
    rw [f₁]; rw [Int.pow_add] at divides; grind only
  have fourF (v : Int) : F 4 (8*v-3)=3*v-1 := by simp [F,step]; omega
  have fourP (v : Int) : P 4 (8*v-3)=1 := by simp only [P,step]; grind
  have fb : F bridge n=(2:Int)^b*3-1 := by
    dsimp [bridge]; rw [time_add,before,fourF,Int.mul_comm 3]
  have pb : P bridge n=a+1 := by dsimp [bridge]; rw [odds_add,p₁,before,fourP]
  have eb : E bridge n=a+3 := by have := halving_count bridge n; dsimp [bridge] at *; omega
  have cp (i : Nat) (le : i≤b) :
      P (bridge+2*i) n=a+1+i ∧ E (bridge+2*i) n=a+3+i := by
    obtain ⟨_,p,e⟩ := climb_trace b i 3 le
    rw [odds_add,joined_counts,pb,eb,fb,p,e]; exact ⟨rfl,rfl⟩
  change ¬crossing n t
  by_cases left : t<2*a
  · exact rise_prefix a (2*u) unit t left
  by_cases inBridge : t≤bridge
  · have h := halving_reserve n (2*a) 5
    rw [p₁,e₁] at h
    have := h initial (show t-2*a≤5 by dsimp [bridge] at *; omega)
    rwa [show 2*a+(t-2*a)=t by omega] at this
  by_cases inClimb : t<bridge+2*b
  · let i := (t-bridge)/2
    have le : i≤b := by dsimp [i]; omega
    obtain ⟨p,e⟩ := cp i le
    have minor : 9*2^(a+4)≤2*3^(a+1) := by
      rw [show a+5=(a+4)+1 by omega,Nat.pow_succ 2 (a+4)] at initial
      rw [Nat.pow_succ 3 a]; omega
    have lifted := Nat.mul_le_mul_right (2^i) minor
    have growth := Nat.mul_le_mul_left (2*3^(a+1)) (Nat.pow_le_pow_left (by decide : 2≤3) i)
    have room : 9*2^(E (bridge+2*i) n+1)≤2*3^(P (bridge+2*i) n) := by
      rw [p,e,show a+3+i+1=(a+4)+i by omega,Nat.pow_add 2 (a+4) i,Nat.pow_add 3 (a+1) i]
      simpa only [Nat.mul_assoc] using Nat.le_trans lifted growth
    have h := halving_reserve n (bridge+2*i) 1 room (show t-(bridge+2*i)≤1 by dsimp [i]; omega)
    rwa [show bridge+2*i+(t-(bridge+2*i))=t by dsimp [i]; omega] at h
  · obtain ⟨p,e⟩ := cp b (by omega)
    have room : 9*2^(E (bridge+2*b) n+j)≤2*3^(P (bridge+2*b) n) := by
      rw [p,e,show a+3+b=a+b+3 by omega,show a+1+b=a+b+1 by omega]
      exact reserve
    have h := halving_reserve n (bridge+2*b) j room (show t-(bridge+2*b)≤j by dsimp [bridge]; omega)
    rwa [show bridge+2*b+(t-(bridge+2*b))=t by omega] at h

#print axioms two_rise_wait

#print axioms long_wait
end CollatzGuardedSwitch.CountCrossing
