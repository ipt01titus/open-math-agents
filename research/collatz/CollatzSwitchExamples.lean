import CollatzTwoOddSwitch
namespace CollatzGuardedSwitch
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem forbid_one (n y x : Int) (pos : 0<x) (lt : x<n) (ge : n≤y)
    (a : y%6 ≠ 4 ∨ 3*n ≤ y-1) (b : y%3 ≠ 2 ∨ 3*n ≤ 2*y-1)
    (t : Nat) (hit : F t x=y) : 1 < P t x := by
  apply Classical.byContradiction
  intro q
  have cap : P t x ≤ 2 := by omega
  have tc := clock_two t x pos (by omega) cap
  have casesT : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 := by omega
  rcases casesT with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [F,P,step] at hit q <;> grind

private def slope (i : Nat) : Int := (3:Int)^(P i 694267)*2^(32-E i 694267)

private theorem family_lift (i : Nat) (hi : E i 694267 ≤ 32) (k : Int) :
    F i (694267+25769803776*k) = F i 694267 + 6*(slope i*k) := by
  have add : E i 694267 + (32-E i 694267)=32 := by omega
  have den := Int.pow_add (2:Int) (E i 694267) (32-E i 694267)
  rw [add] at den
  have a : (2:Int)^32=4294967296 := by decide
  rw [a] at den
  have sh := (shift i 694267 (3*(2:Int)^(32-E i 694267)*k)).1
  have arg : 2*(2:Int)^(E i 694267)*(3*(2:Int)^(32-E i 694267)*k)=25769803776*k := by
    calc
      _ = 6*((2:Int)^(E i 694267)*(2:Int)^(32-E i 694267))*k := by grind only
      _ = _ := by rw [←den]; grind only
  rw [arg] at sh
  rw [sh]; unfold slope; grind only

/-- Before step 52, zero or one odd operation never suffices, even at unbounded source time. -/
theorem one_odd_obstruction (k x : Int) (hk : 0≤k) (hx : 0<x)
    (lt : x<694267+25769803776*k) (i t : Nat) (hi : i<52)
    (hit : F t x=F i (694267+25769803776*k)) : 1<P t x := by
  have table : ∀ j : Fin 52, E j.val 694267≤32 ∧
      (694267≤F j.val 694267 ∧ 25769803776≤6*slope j.val) ∧
      (F j.val 694267%6≠4 ∨ (3*694267≤F j.val 694267-1 ∧ 3*25769803776≤6*slope j.val)) ∧
      (F j.val 694267%3≠2 ∨ (3*694267≤2*F j.val 694267-1 ∧ 3*25769803776≤12*slope j.val)) := by decide
  obtain ⟨le,⟨const,sg⟩,a,b⟩ := table ⟨i,hi⟩
  have lift := family_lift i le k
  rw [lift] at hit
  have mul6 : 6*slope i*k = 6*(slope i*k) := Int.mul_assoc _ _ _
  have mul12 : 12*slope i*k = 12*(slope i*k) := Int.mul_assoc _ _ _
  dsimp only at le const sg a b
  let y := F i 694267 + 6*(slope i*k)
  have ge : 694267+25769803776*k ≤ y := by
    have g := Int.mul_le_mul_of_nonneg_right sg hk
    rw [mul6] at g
    unfold y; omega
  have ha : y%6 ≠ 4 ∨ 3*(694267+25769803776*k) ≤ y-1 := by
    rcases a with r|⟨offset,sl⟩
    · left; unfold y; omega
    · right
      have g := Int.mul_le_mul_of_nonneg_right sl hk
      rw [mul6] at g
      unfold y; omega
  have hb : y%3 ≠ 2 ∨ 3*(694267+25769803776*k) ≤ 2*y-1 := by
    rcases b with r|⟨offset,sl⟩
    · left; unfold y; omega
    · right
      have g := Int.mul_le_mul_of_nonneg_right sl hk
      rw [mul12] at g
      unfold y; omega
  exact forbid_one (694267+25769803776*k) y x hx lt ge ha hb t hit

/-- A strictly smaller source with two odd operations meets at step 50, before first descent. -/
theorem two_odd_family (k : Int) (hk : 0≤k) :
    let n := 694267+25769803776*k
    let x := 501003+18596183472*k
    0<x ∧ x<n ∧ F 3 x=F 50 n ∧ P 3 x=2 ∧
      (∀ j : Fin 52, n≤F j.val n) ∧ F 52 n=563629+20920706406*k ∧ F 52 n<n := by
  dsimp only
  have target := family_lift 50 (by decide) k
  have last := family_lift 52 (by decide) k
  have th : F 50 694267=2254516 ∧ slope 50=13947137604 ∧
      F 52 694267=563629 ∧ slope 52=3486784401 := by decide
  rw [th.1,th.2.1] at target
  rw [th.2.2.1,th.2.2.2] at last
  have src : F 3 (501003+18596183472*k)=2254516+83682825624*k ∧
      P 3 (501003+18596183472*k)=2 := by simp only [F,P,step]; grind
  refine ⟨by omega,by omega,by omega,src.2,?_,by omega,by omega⟩
  intro j
  have tab : ∀ v : Fin 52, E v.val 694267≤32 ∧ 694267≤F v.val 694267 ∧
      25769803776≤6*slope v.val := by decide
  obtain ⟨le,c,s⟩ := tab j
  rw [family_lift j.val le k]
  have g := Int.mul_le_mul_of_nonneg_right s hk
  have mul := Int.mul_assoc 6 (slope j.val) k
  omega

/-- The earlier summit comparisons use the shortcut convention. -/
private def shortcut (x : Int) : Int := if x%2=0 then x/2 else (3*x+1)/2

private def S : Nat → Int → Int
  | 0, x => x
  | t+1, x => S t (shortcut x)

private theorem shortcut_add (i j : Nat) (x : Int) : S (i+j) x=S j (S i x) := by
  induction i generalizing x with
  | zero => simp [S]
  | succ i ih => simpa [S,Nat.succ_add] using ih (shortcut x)

private theorem opposite_phase (t : Nat) (a b : Int)
    (h : (a=1 ∧ b=2) ∨ (a=2 ∧ b=1)) : S t a ≠ S t b := by
  induction t generalizing a b with
  | zero => change a≠b; omega
  | succ t ih =>
    apply ih
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

theorem canonical_failure_at_694267 (v : Int) (hv : v=659012 ∨ v=219670) (t : Nat) :
    S t 1977038 ≠ S t v := by
  intro hit
  have continued := congrArg (S 83) hit
  rw [←shortcut_add,←shortcut_add,Nat.add_comm t 83,shortcut_add,shortcut_add] at continued
  have phase : S 83 1977038=1 ∧ S 83 v=2 := by rcases hv with rfl|rfl <;> decide
  exact opposite_phase t _ _ (Or.inl phase) continued

#print axioms canonical_failure_at_694267
#print axioms one_odd_obstruction
#print axioms two_odd_family
end CollatzGuardedSwitch
