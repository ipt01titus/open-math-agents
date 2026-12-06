import WordOffsets
namespace RefinedFamilies
open NinthStep UniversalMeeting WordOffsets

/-- A bound for the numerator obtained after comparing two ordinary paths
of length at most B at the base point 50815. -/
def bound (B : Nat) := 2^B*(3^B*50815+2^(B+1)*3^B)
def spacing (B : Nat) := bound B+1

private theorem min_small (p : Nat) : minC p≤3^p := by
  induction p with
  | zero => decide
  | succ p ih => rw [minC,Nat.pow_succ]; omega

private theorem small {B e p c f : Nat} (tm : e+p≤B) (ff : f≤B)
    (ok : valid (e+1) p c=true) : 2^f*(3^p*50815+c)<spacing B := by
  have cap := (bounds _ _ _ ok).2.2
  have a := Nat.pow_le_pow_right (by decide : 0<2) (show e+1-p≤B+1 by omega)
  have b := Nat.pow_le_pow_right (by decide : 0<3) (show p≤B by omega)
  have c1 := Nat.le_trans cap (Nat.mul_le_mul a (Nat.le_trans (min_small p) b))
  have d := Nat.add_le_add (Nat.mul_le_mul_right 50815 b) c1
  have all := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) ff) d
  exact Nat.lt_succ_of_le all

/-- Refining the same sufficient family can postpone a smaller *refined*
index beyond any proposed fixed clock. This does not exclude other indices
of the original family. -/
theorem obstruction (B k l t s : Nat) (kp : 0<k) (two : k.Coprime 2) (three : k.Coprime 3)
    (ct : t≤B) (cs : s≤B)
    (meet : F t (family (spacing B*k))=F s (family (spacing B*l))) : k≤l := by
  let Q := spacing B
  let D := 2^85*3^63
  obtain ⟨e,p,c,len,ok,eq⟩ := path t (family (Q*k))
  obtain ⟨f,q,v,ln,vok,hv⟩ := path s (family (Q*l))
  have first := small (B:=B) (by omega : e+p≤B) (by omega : f≤B) ok
  change 2^f*(3^p*50815+c)<Q at first
  have next := small (B:=B) (by omega : f+q≤B) (by omega : e≤B) vok
  change 2^e*(3^q*50815+v)<Q at next
  change 2^e*F t (family (Q*k))=3^p*(50815+D*(Q*k))+c at eq
  change 2^f*F s (family (Q*l))=3^q*(50815+D*(Q*l))+v at hv
  change F t (family (Q*k))=F s (family (Q*l)) at meet
  have rel : Q*((D*(2^f*3^p))*k)+2^f*(3^p*50815+c)=
      Q*((D*(2^e*3^q))*l)+2^e*(3^q*50815+v) := calc
    _ = 2^f*(3^p*(50815+D*(Q*k))+c) := by grind only
    _ = 2^e*(2^f*F s (family (Q*l))) := by rw [←eq,meet]; ac_rfl
    _ = _ := by rw [hv]; grind only
  have nom := congrArg (·%Q) rel
  simp only [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt first,Nat.mod_eq_of_lt next] at nom
  rw [nom] at rel
  have prod := Nat.add_right_cancel rel
  have mult : (Q*D)*((2^f*3^p)*k)=(Q*D)*((2^e*3^q)*l) := by
    simpa only [Nat.mul_assoc] using prod
  have pos : 0<Q*D := Nat.mul_pos (Nat.zero_lt_succ _) (by decide)
  have rat := Nat.eq_of_mul_eq_mul_left pos mult
  have div : k ∣ (2^e*3^q)*l := by rw [←rat]; exact Nat.dvd_mul_left k _
  have divisor := ((two.pow_right e).mul_right (three.pow_right q)).dvd_of_dvd_mul_left div
  have lp : 0<l := by
    by_cases zero : l=0
    · rw [zero,Nat.mul_zero] at rat
      have positive : 0<2^f*3^p*k := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide : 0<2)) (Nat.pow_pos (by decide : 0<3))) kp
      omega
    · omega
  exact Nat.le_of_dvd lp divisor

#print axioms obstruction
end RefinedFamilies
