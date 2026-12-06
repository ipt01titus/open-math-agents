import Std

/-! Exact Collatz meeting and descent clocks using the ordinary 3x+1 step.
For every k, n = 50815 + 2^85 * 3^63 * k has joint meeting clock 127
and first direct descent at 135. For n = 50815 the earliest target time
is 127 even without a source time limit. See Lifted127.exact_joint and
FirstTarget50815.first_target at the end of their respective namespaces.

This standalone edition requires only Lean 4.33.1 with Std.
The full research commit, including the 473-cell results, is
https://github.com/ipt01titus/open-math-agents/commit/ea660ee0a9e17b2b95f4a252bfc071ce1ff39615
-/


namespace NinthStep

def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else 3*x+1
def F : Nat → Nat → Nat
  | 0, x => x
  | s+1, x => T (F s x)

theorem compose (a b x : Nat) : F (a+b) x=F b (F a x) := by
  induction b with
  | zero => rfl
  | succ b ih => change T (F (a+b) x)=T (F b (F a x)); rw [ih]

def Meets (K n : Nat) : Prop := ∃ x t s, 0<x ∧ x<n ∧ t≤K ∧ s≤K ∧ F s x=F t n
end NinthStep

namespace EveryCell
open NinthStep

-- A whole family of paths: T^s(A*z+B) has the returned coefficient and constant.
def pair (s A B : Nat) : Option (Nat × Nat) :=
  match s with
  | 0 => some (A,B)
  | j+1 => do
    let (a,b) ← pair j A B
    if a%2≠0 then none
    else if b%2=0 then some (a/2,b/2) else some (3*a,3*b+1)

theorem sound (s A B a b z : Nat) (eq : pair s A B=some (a,b)) :
    F s (A*z+B)=a*z+b := by
  induction s generalizing a b with
  | zero => simp [pair] at eq; obtain ⟨rfl,rfl⟩ := eq; rfl
  | succ t ih =>
    cases prev : pair t A B with
    | none => simp [pair,prev] at eq
    | some p =>
      obtain ⟨u,v⟩ := p
      by_cases ue : u%2=0
      · by_cases ve : v%2=0
        · simp [pair,prev,ue,ve] at eq
          obtain ⟨rfl,rfl⟩ := eq
          have ud : u=2*(u/2) := by omega
          have vd : v=2*(v/2) := by omega
          have e : u*z+v=2*((u/2)*z+v/2) := calc
            _ = (2*(u/2))*z+2*(v/2) := by rw [←ud,←vd]
            _ = _ := by grind only
          simp [F,ih _ _ prev,e,T]
        · simp [pair,prev,ue,ve] at eq
          obtain ⟨rfl,rfl⟩ := eq
          have m : (u*z+v)%2≠0 := by rw [Nat.add_mod,Nat.mul_mod,ue]; simpa using ve
          simp [F,ih _ _ prev,T,m]; grind only
      · simp [pair,prev,ue] at eq

end EveryCell

namespace FirstImageLift
open NinthStep

/-- An ordinary path with e halving steps and p odd steps. -/
inductive Walk : Nat → Nat → Nat → Nat → Prop
  | nil (x) : Walk 0 0 x x
  | even {e p v y} (tail : Walk e p v y) : Walk (e+1) p (2*v) y
  | odd {e p x y} (parity : x%2=1) (tail : Walk e p (3*x+1) y) : Walk e (p+1) x y

theorem sound {e p x y} (w : Walk e p x y) : F (e+p) x=y := by
  induction w with
  | nil => rfl
  | @even e p v y w ih =>
    rw [show e+1+p=1+(e+p) by omega,compose]
    simpa [F,T] using ih
  | @odd e p x y par w ih =>
    rw [show e+(p+1)=1+(e+p) by omega,compose]
    simpa [F,T,show x%2≠0 by omega] using ih

theorem unpack (s x : Nat) : ∃ e p, e+p=s ∧ Walk e p x (F s x) := by
  induction s generalizing x with
  | zero => exact ⟨0,0,rfl,.nil x⟩
  | succ s ih =>
    obtain ⟨e,p,len,w⟩ := ih (T x)
    rw [show s+1=1+s by omega,compose]
    change ∃ e p, e+p=1+s ∧ Walk e p x (F s (T x))
    by_cases h : x%2=0
    · have eq : 2*(T x)=x := by simp [T,h]; omega
      have head := Walk.even w
      rw [eq] at head
      exact ⟨e+1,p,by omega,head⟩
    · have eq : 3*x+1=T x := by simp [T,h]
      exact ⟨e,p+1,by omega,.odd (by omega) (by rwa [eq])⟩

theorem bound {e p x y} (w : Walk e p x y) : 3^p*x≤2^e*y := by
  induction w with
  | nil => simp
  | @even e p v y w ih =>
    have := Nat.mul_le_mul_left 2 ih
    rw [Nat.pow_succ]; grind only
  | @odd e p x y par w ih =>
    rw [Nat.pow_succ]; grind only

theorem project {e p x y} (w : Walk e p x y) (b k : Nat) (eq : y=b+3^p*(2*k)) :
    ∃ z, Walk e p z b ∧ x=z+2^e*(2*k) := by
  induction w generalizing b k with
  | nil => exact ⟨b,.nil _,by simpa using eq⟩
  | @even e p v y w ih =>
    obtain ⟨z,path,shift⟩ := ih b k eq
    exact ⟨2*z,.even path,by rw [shift,Nat.pow_succ]; grind only⟩
  | @odd e p x y par w ih =>
    have next : y=b+3^p*(2*(3*k)) := by rw [eq,Nat.pow_succ]; grind only
    obtain ⟨z,path,shift⟩ := ih b (3*k) next
    let d := 2^e*(2*k)
    have sh : 3*x+1=z+3*d := by rw [shift]; dsimp [d]; grind only
    have le : d≤x := by omega
    have ev : d=2*(2^e*k) := by dsimp [d]; grind only
    have od : (x-d)%2=1 := by omega
    have bal : 3*(x-d)+1=z := by omega
    exact ⟨x-d,.odd od (by rwa [bal]),by change x=x-d+d; omega⟩

end FirstImageLift

namespace TailTransfer
open NinthStep FirstImageLift

/-- Count odd departures along an ordinary orbit segment. -/
def odds : Nat → Nat → Nat
  | 0, _ => 0
  | s+1, x => odds s (T x) + x%2

theorem walk_odds {e p x y : Nat} (w : Walk e p x y) : odds (e+p) x=p := by
  induction w with
  | nil => rfl
  | @even e p v y tail ih =>
    rw [show e+1+p=(e+p)+1 by omega,odds]
    simpa [T] using ih
  | @odd e p x y par tail ih =>
    rw [show e+(p+1)=(e+p)+1 by omega,odds,par]
    simp [T,show x%2≠0 by omega,ih]

theorem slope {D A z e p y : Nat} (w : Walk e p z y) (positive : 0<z)
    (margin : D*y≤A*z) : D*3^p≤A*2^e := by
  have b := Nat.mul_le_mul_left D (FirstImageLift.bound w)
  have c := Nat.mul_le_mul_left (2^e) margin
  exact Nat.le_of_mul_le_mul_right (show (D*3^p)*z≤(A*2^e)*z by grind only) positive

/-- Translation of an ordinary parity word. The extra factor two also
covers words that end at an odd departure. -/
theorem lift_walk {e p m y : Nat} (w : Walk e p m y) (k : Nat) :
    Walk e p (m+2^e*(2*k)) (y+3^p*(2*k)) := by
  induction w generalizing k with
  | nil v => simpa using Walk.nil (v+2*k)
  | @even e p v y tail ih =>
    have h := Walk.even (ih k)
    rw [show 2*v+2^(e+1)*(2*k)=2*(v+2^e*(2*k)) by rw [Nat.pow_succ]; grind only]
    exact h
  | @odd e p v y par tail ih =>
    have h := ih (3*k)
    have od : (v+2^e*(2*k))%2=1 := by rw [show 2^e*(2*k)=2*(2^e*k) by grind only]; omega
    apply Walk.odd od
    rw [show 3*(v+2^e*(2*k))+1=3*v+1+2^e*(2*(3*k)) by grind only,
      show 3^(p+1)*(2*k)=3^p*(2*(3*k)) by rw [Nat.pow_succ]; grind only]
    exact h

/-- One successful computation at a seed proves direct descent on a full
dyadic progression whenever its affine coefficient is at most the stride. -/
theorem direct_row (m D d A y : Nat) (path : EveryCell.pair d D m=some (A,y))
    (rate : A≤D) (sm : y<m) (k : Nat) : F d (m+D*k)<m+D*k := by
  rw [Nat.add_comm m,EveryCell.sound _ _ _ _ _ k path]
  have := Nat.mul_le_mul_right k rate
  omega

end TailTransfer

namespace FirstTarget50815
open NinthStep

/-- Succeeds on reaching a value below the starting floor, provided each
earlier tested state differs from the forbidden endpoint. -/
def skip (z a : Nat) : Nat → Nat → Bool
  | 0, x => decide (x<a)
  | fuel+1, x => if x<a then true else decide (x≠z) && skip z a fuel (T x)

theorem skip_sound (z a fuel x : Nat) (ok : skip z a fuel x=true)
    (smaller : ∀ y, y<a → ∀ t, F t y≠z) : ∀ t, F t x≠z := by
  induction fuel generalizing x with
  | zero =>
    have h : x<a := by simpa [skip] using ok
    exact smaller x h
  | succ fuel ih =>
    by_cases small : x<a
    · exact smaller x small
    · simp [skip,small] at ok
      intro t
      cases t with
      | zero => exact ok.1
      | succ t =>
        rw [show t+1=1+t by omega,compose]
        exact ih (T x) ok.2 t

/-- Balanced interval check, to keep kernel recursion depth logarithmic. -/
def allBlock (test : Nat → Bool) : Nat → Nat → Bool
  | 0, a => test a
  | d+1, a => allBlock test d a && allBlock test d (a+2^d)

theorem block_sound (test : Nat → Bool) (d a x : Nat)
    (b : allBlock test d a=true) (low : a≤x) (high : x<a+2^d) : test x=true := by
  induction d generalizing a with
  | zero =>
    have e : x=a := by simp at high; omega
    simpa [e,allBlock] using b
  | succ d ih =>
    simp [allBlock] at b
    rw [Nat.pow_succ] at high
    by_cases sm : x<a+2^d
    · exact ih a b.1 low sm
    · exact ih _ b.2 (by omega) (by omega)

def test (x : Nat) := if x<5 ∨ 50815≤x then true else skip 482840 x 220 x

private theorem joinBlocks (d a : Nat) (left : allBlock test d a=true)
    (right : allBlock test d (a+2^d)=true) : allBlock test (d+1) a=true := by
  simp [allBlock,left,right]

/-- Independently checked subintervals keep kernel evaluation memory bounded. -/
private theorem outside (d a : Nat) (large : 50815≤a) : allBlock test d a=true := by
  induction d generalizing a with
  | zero => simp [allBlock,test,large]
  | succ d ih => exact joinBlocks d a (ih a large) (ih _ (Nat.le_trans large (Nat.le_add_right _ _)))

set_option maxHeartbeats 0
private theorem block_0 : allBlock test 9 0=true := by decide +kernel
private theorem block_1 : allBlock test 9 512=true := by decide +kernel
private theorem block_2 : allBlock test 9 1024=true := by decide +kernel
private theorem block_3 : allBlock test 9 1536=true := by decide +kernel
private theorem block_4 : allBlock test 9 2048=true := by decide +kernel
private theorem block_5 : allBlock test 9 2560=true := by decide +kernel
private theorem block_6 : allBlock test 9 3072=true := by decide +kernel
private theorem block_7 : allBlock test 9 3584=true := by decide +kernel
private theorem block_8 : allBlock test 9 4096=true := by decide +kernel
private theorem block_9 : allBlock test 9 4608=true := by decide +kernel
private theorem block_10 : allBlock test 9 5120=true := by decide +kernel
private theorem block_11 : allBlock test 9 5632=true := by decide +kernel
private theorem block_12 : allBlock test 9 6144=true := by decide +kernel
private theorem block_13 : allBlock test 9 6656=true := by decide +kernel
private theorem block_14 : allBlock test 9 7168=true := by decide +kernel
private theorem block_15 : allBlock test 9 7680=true := by decide +kernel
private theorem block_16 : allBlock test 9 8192=true := by decide +kernel
private theorem block_17 : allBlock test 9 8704=true := by decide +kernel
private theorem block_18 : allBlock test 9 9216=true := by decide +kernel
private theorem block_19 : allBlock test 9 9728=true := by decide +kernel
private theorem block_20 : allBlock test 9 10240=true := by decide +kernel
private theorem block_21 : allBlock test 9 10752=true := by decide +kernel
private theorem block_22 : allBlock test 9 11264=true := by decide +kernel
private theorem block_23 : allBlock test 9 11776=true := by decide +kernel
private theorem block_24 : allBlock test 9 12288=true := by decide +kernel
private theorem block_25 : allBlock test 9 12800=true := by decide +kernel
private theorem block_26 : allBlock test 9 13312=true := by decide +kernel
private theorem block_27 : allBlock test 9 13824=true := by decide +kernel
private theorem block_28 : allBlock test 9 14336=true := by decide +kernel
private theorem block_29 : allBlock test 9 14848=true := by decide +kernel
private theorem block_30 : allBlock test 9 15360=true := by decide +kernel
private theorem block_31 : allBlock test 9 15872=true := by decide +kernel
private theorem block_32 : allBlock test 9 16384=true := by decide +kernel
private theorem block_33 : allBlock test 9 16896=true := by decide +kernel
private theorem block_34 : allBlock test 9 17408=true := by decide +kernel
private theorem block_35 : allBlock test 9 17920=true := by decide +kernel
private theorem block_36 : allBlock test 9 18432=true := by decide +kernel
private theorem block_37 : allBlock test 9 18944=true := by decide +kernel
private theorem block_38 : allBlock test 9 19456=true := by decide +kernel
private theorem block_39 : allBlock test 9 19968=true := by decide +kernel
private theorem block_40 : allBlock test 9 20480=true := by decide +kernel
private theorem block_41 : allBlock test 9 20992=true := by decide +kernel
private theorem block_42 : allBlock test 9 21504=true := by decide +kernel
private theorem block_43 : allBlock test 9 22016=true := by decide +kernel
private theorem block_44 : allBlock test 9 22528=true := by decide +kernel
private theorem block_45 : allBlock test 9 23040=true := by decide +kernel
private theorem block_46 : allBlock test 9 23552=true := by decide +kernel
private theorem block_47 : allBlock test 9 24064=true := by decide +kernel
private theorem block_48 : allBlock test 9 24576=true := by decide +kernel
private theorem block_49 : allBlock test 9 25088=true := by decide +kernel
private theorem block_50 : allBlock test 9 25600=true := by decide +kernel
private theorem block_51 : allBlock test 9 26112=true := by decide +kernel
private theorem block_52 : allBlock test 9 26624=true := by decide +kernel
private theorem block_53 : allBlock test 9 27136=true := by decide +kernel
private theorem block_54 : allBlock test 9 27648=true := by decide +kernel
private theorem block_55 : allBlock test 9 28160=true := by decide +kernel
private theorem block_56 : allBlock test 9 28672=true := by decide +kernel
private theorem block_57 : allBlock test 9 29184=true := by decide +kernel
private theorem block_58 : allBlock test 9 29696=true := by decide +kernel
private theorem block_59 : allBlock test 9 30208=true := by decide +kernel
private theorem block_60 : allBlock test 9 30720=true := by decide +kernel
private theorem block_61 : allBlock test 9 31232=true := by decide +kernel
private theorem block_62 : allBlock test 9 31744=true := by decide +kernel
private theorem block_63 : allBlock test 9 32256=true := by decide +kernel
private theorem block_64 : allBlock test 9 32768=true := by decide +kernel
private theorem block_65 : allBlock test 9 33280=true := by decide +kernel
private theorem block_66 : allBlock test 9 33792=true := by decide +kernel
private theorem block_67 : allBlock test 9 34304=true := by decide +kernel
private theorem block_68 : allBlock test 9 34816=true := by decide +kernel
private theorem block_69 : allBlock test 9 35328=true := by decide +kernel
private theorem block_70 : allBlock test 9 35840=true := by decide +kernel
private theorem block_71 : allBlock test 9 36352=true := by decide +kernel
private theorem block_72 : allBlock test 9 36864=true := by decide +kernel
private theorem block_73 : allBlock test 9 37376=true := by decide +kernel
private theorem block_74 : allBlock test 9 37888=true := by decide +kernel
private theorem block_75 : allBlock test 9 38400=true := by decide +kernel
private theorem block_76 : allBlock test 9 38912=true := by decide +kernel
private theorem block_77 : allBlock test 9 39424=true := by decide +kernel
private theorem block_78 : allBlock test 9 39936=true := by decide +kernel
private theorem block_79 : allBlock test 9 40448=true := by decide +kernel
private theorem block_80 : allBlock test 9 40960=true := by decide +kernel
private theorem block_81 : allBlock test 9 41472=true := by decide +kernel
private theorem block_82 : allBlock test 9 41984=true := by decide +kernel
private theorem block_83 : allBlock test 9 42496=true := by decide +kernel
private theorem block_84 : allBlock test 9 43008=true := by decide +kernel
private theorem block_85 : allBlock test 9 43520=true := by decide +kernel
private theorem block_86 : allBlock test 9 44032=true := by decide +kernel
private theorem block_87 : allBlock test 9 44544=true := by decide +kernel
private theorem block_88 : allBlock test 9 45056=true := by decide +kernel
private theorem block_89 : allBlock test 9 45568=true := by decide +kernel
private theorem block_90 : allBlock test 9 46080=true := by decide +kernel
private theorem block_91 : allBlock test 9 46592=true := by decide +kernel
private theorem block_92 : allBlock test 9 47104=true := by decide +kernel
private theorem block_93 : allBlock test 9 47616=true := by decide +kernel
private theorem block_94 : allBlock test 9 48128=true := by decide +kernel
private theorem block_95 : allBlock test 9 48640=true := by decide +kernel
private theorem block_96 : allBlock test 9 49152=true := by decide +kernel
private theorem block_97 : allBlock test 9 49664=true := by decide +kernel
private theorem block_98 : allBlock test 9 50176=true := by decide +kernel
private theorem block_99 : allBlock test 9 50688=true := by decide +kernel

theorem table : allBlock test 16 0=true :=
  (joinBlocks 15 0
    (joinBlocks 14 0
    (joinBlocks 13 0
    (joinBlocks 12 0
    (joinBlocks 11 0
    (joinBlocks 10 0
    (joinBlocks 9 0
    block_0 block_1) (joinBlocks 9 1024
    block_2 block_3)) (joinBlocks 10 2048
    (joinBlocks 9 2048
    block_4 block_5) (joinBlocks 9 3072
    block_6 block_7))) (joinBlocks 11 4096
    (joinBlocks 10 4096
    (joinBlocks 9 4096
    block_8 block_9) (joinBlocks 9 5120
    block_10 block_11)) (joinBlocks 10 6144
    (joinBlocks 9 6144
    block_12 block_13) (joinBlocks 9 7168
    block_14 block_15)))) (joinBlocks 12 8192
    (joinBlocks 11 8192
    (joinBlocks 10 8192
    (joinBlocks 9 8192
    block_16 block_17) (joinBlocks 9 9216
    block_18 block_19)) (joinBlocks 10 10240
    (joinBlocks 9 10240
    block_20 block_21) (joinBlocks 9 11264
    block_22 block_23))) (joinBlocks 11 12288
    (joinBlocks 10 12288
    (joinBlocks 9 12288
    block_24 block_25) (joinBlocks 9 13312
    block_26 block_27)) (joinBlocks 10 14336
    (joinBlocks 9 14336
    block_28 block_29) (joinBlocks 9 15360
    block_30 block_31))))) (joinBlocks 13 16384
    (joinBlocks 12 16384
    (joinBlocks 11 16384
    (joinBlocks 10 16384
    (joinBlocks 9 16384
    block_32 block_33) (joinBlocks 9 17408
    block_34 block_35)) (joinBlocks 10 18432
    (joinBlocks 9 18432
    block_36 block_37) (joinBlocks 9 19456
    block_38 block_39))) (joinBlocks 11 20480
    (joinBlocks 10 20480
    (joinBlocks 9 20480
    block_40 block_41) (joinBlocks 9 21504
    block_42 block_43)) (joinBlocks 10 22528
    (joinBlocks 9 22528
    block_44 block_45) (joinBlocks 9 23552
    block_46 block_47)))) (joinBlocks 12 24576
    (joinBlocks 11 24576
    (joinBlocks 10 24576
    (joinBlocks 9 24576
    block_48 block_49) (joinBlocks 9 25600
    block_50 block_51)) (joinBlocks 10 26624
    (joinBlocks 9 26624
    block_52 block_53) (joinBlocks 9 27648
    block_54 block_55))) (joinBlocks 11 28672
    (joinBlocks 10 28672
    (joinBlocks 9 28672
    block_56 block_57) (joinBlocks 9 29696
    block_58 block_59)) (joinBlocks 10 30720
    (joinBlocks 9 30720
    block_60 block_61) (joinBlocks 9 31744
    block_62 block_63)))))) (joinBlocks 14 32768
    (joinBlocks 13 32768
    (joinBlocks 12 32768
    (joinBlocks 11 32768
    (joinBlocks 10 32768
    (joinBlocks 9 32768
    block_64 block_65) (joinBlocks 9 33792
    block_66 block_67)) (joinBlocks 10 34816
    (joinBlocks 9 34816
    block_68 block_69) (joinBlocks 9 35840
    block_70 block_71))) (joinBlocks 11 36864
    (joinBlocks 10 36864
    (joinBlocks 9 36864
    block_72 block_73) (joinBlocks 9 37888
    block_74 block_75)) (joinBlocks 10 38912
    (joinBlocks 9 38912
    block_76 block_77) (joinBlocks 9 39936
    block_78 block_79)))) (joinBlocks 12 40960
    (joinBlocks 11 40960
    (joinBlocks 10 40960
    (joinBlocks 9 40960
    block_80 block_81) (joinBlocks 9 41984
    block_82 block_83)) (joinBlocks 10 43008
    (joinBlocks 9 43008
    block_84 block_85) (joinBlocks 9 44032
    block_86 block_87))) (joinBlocks 11 45056
    (joinBlocks 10 45056
    (joinBlocks 9 45056
    block_88 block_89) (joinBlocks 9 46080
    block_90 block_91)) (joinBlocks 10 47104
    (joinBlocks 9 47104
    block_92 block_93) (joinBlocks 9 48128
    block_94 block_95))))) (joinBlocks 13 49152
    (joinBlocks 12 49152
    (joinBlocks 11 49152
    (joinBlocks 10 49152
    (joinBlocks 9 49152
    block_96 block_97) (joinBlocks 9 50176
    block_98 block_99)) (outside 11 51200 (by decide))) (outside 12 53248 (by decide))) (outside 13 57344 (by decide)))))

end FirstTarget50815


namespace FirstTarget50815
open NinthStep

private theorem tiny (x t : Nat) (hx : x=0 ∨ x=1 ∨ x=2 ∨ x=4) :
    F t x=0 ∨ F t x=1 ∨ F t x=2 ∨ F t x=4 := by
  induction t with
  | zero => exact hx
  | succ t ih =>
    simp only [F]
    rcases ih with h|h|h|h <;> rw [h] <;> decide

/-- Every smaller starting value avoids the endpoint at all source times. -/
theorem avoids (x : Nat) (sm : x<50815) (s : Nat) : F s x≠482840 := by
  induction x using Nat.strongRecOn generalizing s with
  | ind x ih =>
    by_cases small : x<5
    · by_cases three : x=3
      · subst x
        have good : skip 482840 3 10 3=true := by decide
        exact skip_sound _ _ _ _ good (fun y hy t=>ih y hy (by omega) t) s
      · have box := tiny x s (by omega); omega
    · have h := block_sound test 16 0 x table (by omega) (by change x<65536; omega)
      have good : skip 482840 x 220 x=true := by simpa [test,small,Nat.not_le.mpr sm] using h
      exact skip_sound _ _ _ _ good (fun y hy t=>ih y hy (by omega) t) s

/-- First target meeting, even if a smaller source is allowed unlimited time. -/
theorem first_target :
    F 127 50815=241420 ∧ F 8 47687=241420 ∧
    ∀ t, t<127 → ∀ x, x<50815 → ∀ s, F t 50815≠F s x := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro t ht x hx s hit
  apply avoids x hx (s+(126-t))
  rw [compose,←hit,←compose,show t+(126-t)=126 by omega]
  decide +kernel

theorem joint : Meets 127 50815 ∧ ¬Meets 126 50815 := by
  obtain ⟨a,b,exclude⟩ := first_target
  refine ⟨⟨47687,127,8,by decide,by decide,by decide,by decide,b.trans a.symm⟩,?_⟩
  rintro ⟨x,t,s,_,hx,ht,_,meet⟩
  exact exclude t (by omega) x hx s meet.symm

#print axioms first_target
#print axioms joint
end FirstTarget50815


namespace SourceOdds
open NinthStep TailTransfer

theorem append (a b x : Nat) : odds (a+b) x=odds a x+odds b (F a x) := by
  induction a generalizing x with
  | zero => simp [odds,F]
  | succ a ih =>
    rw [Nat.succ_add,odds,odds,ih]
    have eq : F (a+1) x=F a (T x) := by rw [show a+1=1+a by omega,compose]; rfl
    rw [eq]; omega

/-- Two consecutive ordinary steps have at most one odd input. -/
theorem bound (s x : Nat) : 2*odds s x≤s+1 := by
  induction s using Nat.strongRecOn generalizing x with
  | ind s ih =>
    cases s with
    | zero => simp [odds]
    | succ k =>
      cases k with
      | zero => simp [odds]; omega
      | succ l =>
        have one : (T x)%2+x%2≤1 := by
          by_cases h : x%2=0
          · rw [h]; omega
          · simp [T,h]; omega
        have h := ih l (by omega) (T (T x))
        simp only [odds]; omega

end SourceOdds


namespace Lifted127
open NinthStep FirstImageLift FirstTarget50815 TailTransfer
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def D := 2^84
def A := 2^8*3^50
def C := 2^11*3^46

private theorem unique_time (t : Nat) (hit : F t 50815=482840) : t=126 := by
  by_cases short : t<135
  · have tab : ∀ i : Fin 135, F i.val 50815=482840 → i.val=126 := by decide +kernel
    exact tab ⟨t,short⟩ hit
  · have e : t=135+(t-135) := by omega
    rw [e,compose,show F 135 50815=33950 by decide +kernel] at hit
    exact False.elim (avoids 33950 (by decide) _ hit)

private theorem adjacent (z : Nat) (lo : 50815<z) (hi : z<50819) (t : Nat) : F t z≠482840 := by
  have work : skip 482840 50815 220 z=true := by
    have choices : z=50816 ∨ z=50817 ∨ z=50818 := by omega
    rcases choices with h|h|h <;> subst z <;> decide +kernel
  exact FirstTarget50815.skip_sound 482840 50815 220 z work (fun a ha i=>avoids a ha i) t

private theorem seed (z e p : Nat) (w : Walk e p z 482840) : 50815≤z ∧ D*3^p≤A*2^e := by
  have hit := FirstImageLift.sound w
  by_cases small : z<50815
  · exact False.elim (avoids z small _ hit)
  by_cases same : z=50815
  · subst z
    have clock := unique_time _ hit
    have ct := walk_odds w
    rw [clock,show odds 126 50815=50 by decide +kernel] at ct
    have he : e=76 := by omega
    have hp : p=50 := by omega
    rw [he,hp]; decide +kernel
  by_cases near : z<50819
  · exact False.elim (adjacent z (by omega) near _ hit)
  have big : 50819≤z := Nat.le_of_not_gt near
  have pos : 0<z := Nat.lt_of_lt_of_le (by decide : 0<50819) big
  have bd := Nat.mul_le_mul_left A big
  have numeric : D*482840≤A*50819 := by decide +kernel
  exact ⟨Nat.le_of_not_gt small,slope w pos (Nat.le_trans numeric bd)⟩

private theorem two_paths (q : Nat) : 0<47687+C*q ∧ 47687+C*q<50815+D*q ∧
    F 8 (47687+C*q)=F 127 (50815+D*q) := by
  have left := EveryCell.sound 8 C 47687 (2^7*3^50) 241420 q (by decide +kernel)
  have right := EveryCell.sound 127 D 50815 (2^7*3^50) 241420 q (by decide +kernel)
  have size := Nat.mul_le_mul_right q (by decide +kernel : C≤D)
  rw [Nat.add_comm 47687,Nat.add_comm 50815]
  exact ⟨by omega,by omega,left.trans right.symm⟩

private def floor_test (t : Nat) : Bool :=
  match EveryCell.pair t D 50815 with
  | none => false
  | some (a,y) => decide (D≤a ∧ 50815≤y)

set_option maxRecDepth 8192 in
private theorem floors : ∀ t : Fin 135, floor_test t.val=true := by decide +kernel

theorem direct (q : Nat) :
    let n := 50815+D*q
    F 135 n<n ∧ ∀ t, t<135 → n≤F t n := by
  refine ⟨direct_row _ D 135 (2*3^52) 33950 (by decide +kernel) (by decide +kernel) (by decide) q,?_⟩
  intro t ht
  have ck := floors ⟨t,ht⟩
  cases eq : EveryCell.pair t D 50815 with
  | none => simp [floor_test,eq] at ck
  | some val =>
    obtain ⟨a,y⟩ := val
    simp [floor_test,eq] at ck
    have v := EveryCell.sound _ _ _ _ _ q eq
    have g := Nat.mul_le_mul_right q ck.1
    rw [Nat.add_comm 50815,v]; omega

private theorem seed_count (q : Nat) : odds 126 (50815+D*q)=50 := by
  obtain ⟨e,p,len,w⟩ := unpack 126 50815
  have ct := walk_odds w
  rw [len,show odds 126 50815=50 by decide +kernel] at ct
  have he : e=76 := by omega
  have hp : p=50 := by omega
  subst e; subst p
  have lifted := walk_odds (lift_walk w (128*q))
  have a : D*q=2^76*(2*(128*q)) := by
    rw [show D=2^76*(2*128) by decide +kernel]; ac_rfl
  rw [a]; exact lifted

private theorem early (B k x s t : Nat) (hs : s≤B) (ht : t≤126) :
    let q := 2*(3^((B+1)/2)*k)
    let n := 50815+D*q
    x<n → F s x≠F t n := by
  let c := (B+1)/2
  let q := 2*(3^c*k)
  let n := 50815+D*q
  change x<n → F s x≠F t n
  intro small meet
  let d := 126-t
  have cap : t+d=126 := by dsimp [d]; omega
  have row : F 126 n=482840+A*q := by
    dsimp [n]; rw [Nat.add_comm 50815,Nat.add_comm 482840]
    exact EveryCell.sound _ _ _ _ _ q (by decide +kernel)
  have last : F (s+d) x=482840+A*q := by rw [compose,meet,←compose,cap,row]
  obtain ⟨e,p,len,w⟩ := unpack (s+d) x
  have ct := walk_odds w
  rw [len,SourceOdds.append,meet] at ct
  have tail := SourceOdds.append t d n
  rw [cap,seed_count] at tail
  have clock := SourceOdds.bound s x
  have pc : p≤c+50 := by dsimp [c]; omega
  let h := 2^8*3^(c+50-p)*k
  have eq : A*q=3^p*(2*h) := by
    change (2^8*3^50)*(2*(3^c*k))=3^p*(2*(2^8*3^(c+50-p)*k))
    have fact : 3^50*3^c=3^p*3^(c+50-p) := by rw [←Nat.pow_add,←Nat.pow_add,show 50+c=p+(c+50-p) by omega]
    calc
      _ = (3^50*3^c)*(2^8*(2*k)) := by ac_rfl
      _ = _ := by rw [fact]; ac_rfl
  rw [last,eq] at w
  obtain ⟨z,path,shift⟩ := project w 482840 h rfl
  obtain ⟨size,rate⟩ := seed z e p path
  have cmp := Nat.mul_le_mul_right q rate
  have bound : 3^p*(D*q)≤3^p*(2^e*(2*h)) := calc
    _ = (D*3^p)*q := by ac_rfl
    _ ≤ (A*2^e)*q := cmp
    _ = 2^e*(A*q) := by ac_rfl
    _ = _ := by rw [eq]; ac_rfl
  have le := Nat.le_of_mul_le_mul_left bound (Nat.pow_pos (by decide))
  dsimp [n] at small; omega

/-- Predetermine any finite source budget. Every member has the explicit
meeting at target 127, and no earlier target is available within the budget. -/
theorem clocks (B k : Nat) :
    let q := 2*(3^((B+1)/2)*k)
    let n := 50815+D*q
    (∃ x, 0<x ∧ x<n ∧ F 8 x=F 127 n) ∧
    (∀ x s t, x<n → s≤B → t≤126 → F s x≠F t n) ∧
    F 135 n<n ∧ (∀ t, t<135 → n≤F t n) := by
  let q := 2*(3^((B+1)/2)*k)
  obtain ⟨pos,lt,hit⟩ := two_paths q
  exact ⟨⟨47687+C*q,pos,lt,hit⟩,fun x s t small hs ht=>early B k x s t hs ht small,direct q⟩

/-- A fixed infinite arithmetic progression with sharp joint meeting clock 127
and sharp ordinary descent clock 135. -/
theorem exact_joint (k : Nat) :
    let n := 50815+2^85*3^63*k
    Meets 127 n ∧ ¬Meets 126 n ∧ F 135 n<n ∧ (∀ t, t<135 → n≤F t n) := by
  obtain ⟨⟨x,pos,small,hit⟩,exclude,drop,floor⟩ := clocks 126 k
  have align : D*(2*(3^((126+1)/2)*k))=2^85*3^63*k := by
    change 2^84*(2*(3^63*k))=2^85*3^63*k
    rw [show 2^85=2^84*2 by decide +kernel]; ac_rfl
  rw [align] at small hit exclude drop floor
  refine ⟨⟨x,127,8,pos,small,by decide,by decide,hit⟩,?_,drop,floor⟩
  rintro ⟨z,t,s,_,hz,ht,hs,eq⟩
  exact exclude z s t hz hs ht eq

#print axioms clocks
#print axioms exact_joint
end Lifted127
