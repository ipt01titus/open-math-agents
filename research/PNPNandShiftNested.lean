import PNPNandShiftPayload
import PNPNandShiftErrors

/-!
# Nested markers survive every single zero restriction

Research with @ipt01titus. The table with two independent switches has
high subcube complexity even after setting an arbitrary single bit to zero.
-/

namespace ResetScan.Shift.Nested
open Finset Synthesis Erasure SparseMask Learn
noncomputable section

variable {I : Type} [Fintype I] [AddCommGroup I] {R r t N : ℕ}
variable (e : Ports I R r) (f : Ports I r t)

def down (x : Bits R) : Bits r := fun j => x (pin e j)

def put (x : Bits r) : Bits R := fun k => (e.symm k).elim (fun _ => false)
  (Sum.elim (fun _ => false) (Sum.elim (fun _ => false) (fun u => u.elim false x)))

def clear (x : Bits R) : Bits R := fun k =>
  if ∃ j, pin e j = k then false else x k

def tower (z : Block t) : Block R := (liftTable e).fill ((liftTable f).fill z)

def zeroSide (w : Fin R) (X : Block R) : Block R := fun x => cond (x w) false (X x)

lemma restrictRank {m : Type} [Fintype m] {X : Block R} {Y : Block r}
    (p : Bits r → Bits R) (eq : ∀ x, X (p x) = Y x)
    (h : Cubes m X) (c : Bits r) (C : Bits R)
    (mixes : ∀ x y, p (mix c x y) = mix C (p x) (p y)) :
    Factors m c Y := by
  obtain ⟨A,B,H⟩ := cubesFactor h C
  exact ⟨fun x => A (p x), fun y => B (p y), fun x y => by rw [← eq, mixes, H]⟩

omit [AddCommGroup I] in
lemma cut : balanced e (fun k => Sum.elim (fun _ => true) (fun _ => false) (e.symm k)) := by
  simp [balanced,mass,left,right]

omit [Fintype I] [AddCommGroup I] in
lemma put_at (x : Bits r) : down e (put e x) = x := by
  funext j
  simp [down,put,pin]

omit [Fintype I] [AddCommGroup I] in
lemma clear_at (x : Bits R) : down e (clear e x) = blank r := by
  funext j
  simp [down,clear,blank]

lemma clear_main (x : Bits R) : mark e (clear e x) = mark e x := by
  unfold mark
  congr 1
  funext p
  simp [ok,clear,pin,left,right,flag]

theorem survives (w : Fin R) (z : Block t) {m : Type} [Fintype m]
    (h : Cubes m (zeroSide w (tower e f z))) : bound I ≤ Fintype.card m := by
  classical
  by_cases hw : ∃ j, pin e j = w
  · let c : Bits R := fun k => Sum.elim (fun _ => true) (fun _ => false) (e.symm k)
    apply lower e (fun _ => (liftTable f).fill z (blank r)) (cut e)
    apply restrictRank (clear e) _ h c c
    · intro x y
      funext k
      by_cases hp : ∃ j, pin e j = k <;> simp [clear, mix, hp]
    · intro x
      have hs : clear e x (sw e) = x (sw e) := by simp [clear,sw,pin]
      have wz : clear e x w = false := if_pos hw
      change cond (clear e x w) false
        (cond (clear e x (sw e)) (mark e (clear e x)) ((liftTable f).fill z (down e (clear e x)))) = _
      rw [wz,cond_false,hs,clear_main,clear_at]
      rfl
  · let b : Bits r := fun k => Sum.elim (fun _ => true) (fun _ => false) (f.symm k)
    apply lower f z (cut f)
    apply restrictRank (put e) _ h b (put e b)
    · intro x y
      funext k
      simp only [put,mix]
      rcases e.symm k with i | i | i | (_|j) <;> rfl
    · intro x
      have wz : put e x w = false := by
        unfold put
        rcases hq : e.symm w with i | i | i | (_|j)
        · rfl
        · rfl
        · rfl
        · rfl
        · exact False.elim (hw ⟨j,by simp [pin,← hq]⟩)
      have hs : put e x (sw e) = false := by simp [put,sw]
      change cond (put e x w) false
        (cond (put e x (sw e)) (mark e (put e x)) ((liftTable f).fill z (down e (put e x)))) = _
      rw [wz,cond_false,hs,cond_false,put_at]

theorem allOverflow (w : Fin R) (z : Block t) (o : SparseMask.Order (Fin R) N)
    (ord : Ordered (rank o)) {budget : ℕ} (small : budget < bound I) :
    capped o budget (off w (tower e f z)) = none := by
  have eq : off w (tower e f z) = asTable (zeroSide w (tower e f z)) := by
    funext S
    by_cases hw : w ∈ S <;> simp [off,asTable,atSet,zeroSide,hw,bitF]
    rfl
  rw [eq]
  by_contra hn
  obtain ⟨U,Q,h,hQ⟩ := (recognize o ord _ budget).mp (Option.isSome_iff_ne_none.mpr hn)
  have size : bound I ≤ Q.card := by simpa using survives e f w z (maskedCubes h)
  exact (not_le_of_gt small) (size.trans hQ)

omit [Fintype I] [AddCommGroup I] in
lemma independent (j : Fin r) : pin e j ≠ sw e := by simp [pin,sw]

/-- Every input has a fixed one at the top and zeros at weight at most four. -/
def Dark (z : Block t) : Prop :=
  z (fun _ => true) = true ∧
  ∀ S : Addr R, S.card ≤ 4 → z (down f (down e (bits S))) = false

def body : Addr R := (univ.erase (sw e)).erase (pin e (sw f))

omit [Fintype I] [AddCommGroup I] in
lemma body_iff (i : Fin R) : i ∈ body e f ↔ i ≠ pin e (sw f) ∧ i ≠ sw e := by
  simp [body]

lemma onBody (z : Block t) {S : Addr R} (hs : S ⊆ body e f) :
    atSet (tower e f z) S = z (down f (down e (bits S))) := by
  have a : bits S (sw e) = false := by
    have ne : sw e ∉ S := fun h => ((body_iff e f _).mp (hs h)).2 rfl
    simp [bits,ne]
  have b : down e (bits S) (sw f) = false := by
    have ne : pin e (sw f) ∉ S := fun h => ((body_iff e f _).mp (hs h)).1 rfl
    simp [down,bits,ne]
  change cond (bits S (sw e)) _ (cond (down e (bits S) (sw f)) _ _) = _
  rw [a,cond_false,b,cond_false]
  rfl

lemma full {z : Block t} (dark : Dark e f z) : atSet (tower e f z) (body e f) = true := by
  rw [onBody e f z (Subset.refl _)]
  have eq : down f (down e (bits (body e f))) = fun _ => true := by
    funext j
    simp [down,bits,body_iff,pin,sw]
  rw [eq,dark.1]

lemma outside (x y : Block t) {S : Addr R} (hs : ¬ S ⊆ body e f) :
    atSet (tower e f x) S = atSet (tower e f y) S := by
  by_cases a : sw e ∈ S
  · simp [atSet,tower,Sub.fill,liftTable,show bits S (sw e) = true by simp [bits,a]]
  have b : pin e (sw f) ∈ S := by
    by_contra hb
    exact hs (fun i hi => (body_iff e f i).mpr
      ⟨fun h => hb (h ▸ hi),fun h => a (h ▸ hi)⟩)
  simp [atSet,tower,Sub.fill,liftTable,show bits S (pin e (sw f)) = true by simp [bits,b]]

lemma four (w a b d : Fin R) : ( {w,a,b,d} : Addr R).card ≤ 4 := by
  apply (card_insert_le _ _).trans
  apply Nat.succ_le_succ
  apply (card_insert_le _ _).trans
  apply Nat.succ_le_succ
  apply (card_insert_le _ _).trans
  simp

variable (o : SparseMask.Order (Fin R) N) (w : Fin R) {x y : Block t}

lemma sameCache (hx : Dark e f x) (hy : Dark e f y) (k : ℕ) :
    cache o w (tower e f x) k = cache o w (tower e f y) k := by
  funext a b d
  let S : Addr R := {w,a,b,d}
  have eq : atSet (tower e f x) S = atSet (tower e f y) S := by
    by_cases sub : S ⊆ body e f
    · rw [onBody e f x sub, onBody e f y sub, hx.2 _ (four w a b d), hy.2 _ (four w a b d)]
    · exact outside e f x y sub
  dsimp only [S] at eq
  simp only [cache,eq]

lemma fails (ord : Ordered (rank o)) (hx : Dark e f x) (hw : w ∈ body e f) :
    ¬ Pass o w (tower e f x) := by
  intro pass
  have cov := (exactTest o w ord _ _ hw).mp ((pass _ hw).mpr (full e f hx))
  obtain ⟨d,hd,h⟩ := cov w hw w hw
  have sub : ({w,w,w,d} : Addr R) ⊆ body e f := by
    simp [insert_subset_iff, singleton_subset_iff,hw,hd]
  rw [onBody e f x sub, hx.2 _ (four w w w d)] at h
  contradiction

theorem sameAll (ord : Ordered (rank o)) (hx : Dark e f x) (hy : Dark e f y)
    {budget : ℕ} (small : budget < bound I) :
    allSwitches o budget (tower e f x) = allSwitches o budget (tower e f y) := by
  funext v
  have pass : Pass o v (tower e f x) = Pass o v (tower e f y) := by
    by_cases hv : v ∈ body e f
    · exact propext (iff_of_false (fails e f o v ord hx hv) (fails e f o v ord hy hv))
    unfold Pass
    apply propext
    apply forall_congr'
    intro S
    apply forall_congr'
    intro h
    rw [sameCache e f o v hx hy, outside e f x y (fun sub => hv (sub h))]
  simp only [allSwitches, summary, sameCache e f o v hx hy, pass, allOverflow e f v _ o ord small]

end
end ResetScan.Shift.Nested

