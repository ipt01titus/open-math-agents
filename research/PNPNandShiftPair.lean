import PNPNandShiftGuard

/-!
# Trying pairs of switches

Research with @ipt01titus. The side information in Nested.errors is
insufficient, but the following richer summary can isolate the witnesses.
It has no input specifying the order of the switches, the layout, the
matchings or the group coefficients.
-/

namespace ResetScan.Shift.Nested
open Finset Synthesis Erasure SparseMask Learn
noncomputable section

variable {I : Type} [Fintype I] [AddCommGroup I] {R r t l N : ℕ}
variable (e : Ports I R r) (f : Ports I r t)

def pick (w v : Fin R) (S : Addr R) := if w ∈ S then w else v

def Active (w v : Fin R) (S : Addr R) : Prop := w ∈ S ∨ v ∈ S

/-- Each validation can be made when S arrives. By Learn.exactTest the
cache after that update already suffices for Cover. -/
def Valid (w v : Fin R) (X : Block R) : Prop :=
  ∀ S, Active w v S → (Cover (pick w v S) (atSet X) S ↔ atSet X S = true)

def rest (w v : Fin R) (X : Block R) : SparseMask.Table (Fin R) := by
  classical
  exact fun S => if Active w v S then 0 else bitF (atSet X S)

def report (o : SparseMask.Order (Fin R) N) (budget : ℕ) (X : Block R) :=
  fun w v : Fin R => (cache o w X N, Valid w v X, capped o budget (rest w v X))

theorem recoverPair (o : SparseMask.Order (Fin R) N) (ord : Ordered (rank o))
    (budget : ℕ) (X Y : Block R) (w v : Fin R)
    (ok : Valid w v X) (size : (scan o (rest w v X) N).2.card ≤ budget)
    (same : report o budget Y = report o budget X) : Y = X := by
  have pair := congrFun (congrFun same w) v
  have okY : Valid w v Y := (show Valid w v Y = Valid w v X from
    congrArg (fun t => t.2.1) pair).symm ▸ ok
  have tail := isolate o ord (own_model o ord (rest w v X)) size (rest w v Y)
    (congrArg (fun t => t.2.2) pair)
  have bySet (S : Addr R) : atSet Y S = atSet X S := by
    by_cases active : Active w v S
    · let i := pick w v S
      have eq : cache o i Y N = cache o i X N := congrArg Prod.fst (congrFun (congrFun same i) v)
      have done (W : Block R) : test (cache o i W N) S ↔ Cover i (atSet W) S := by
        have small (T : Addr R) : rank o T < N := (o T).isLt
        simp [test,cache,Cover,small]
      apply Bool.eq_iff_iff.mpr
      exact (okY S active).symm.trans ((done Y).symm.trans
        ((show test (cache o i Y N) S ↔ test (cache o i X N) S by rw [eq]).trans
          ((done X).trans (ok S active))))
    · have eq := congrFun tail S
      simp only [rest, if_neg active] at eq
      revert eq
      cases atSet Y S <;> cases atSet X S <;> decide
  funext x
  have rep : bits (univ.filter (fun i => x i = true)) = x := by
    funext j
    simp [bits]
  simpa only [atSet,rep] using bySet (univ.filter (fun i => x i = true))

lemma projectCover (j : Fin R → Fin r) (v : Fin R) (X : Block R) (Y : Block r)
    (S : Addr R) (hv : v ∈ S)
    (h : ∀ T : Addr R, T ⊆ S → v ∈ T → atSet X T = atSet Y (T.image j)) :
    Cover v (atSet X) S ↔ Cover (j v) (atSet Y) (S.image j) := by
  have point (a b d : Fin R) (ha : a ∈ S) (hb : b ∈ S) (hd : d ∈ S) :
      atSet X {v,a,b,d} = atSet Y {j v,j a,j b,j d} := by
    rw [h _ (by simp [insert_subset_iff,singleton_subset_iff,hv,ha,hb,hd]) (by simp)]
    simp
  constructor
  · intro cov a ha b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hb
    obtain ⟨d,hd,pos⟩ := cov i hi k hk
    exact ⟨j d,mem_image_of_mem j hd,(point i k d hi hk hd).symm.trans pos⟩
  · intro cov i hi k hk
    obtain ⟨d,hd,pos⟩ := cov _ (mem_image_of_mem j hi) _ (mem_image_of_mem j hk)
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hd
    exact ⟨a,ha,(point i k a hi hk ha).trans pos⟩

theorem towerValid (z : Block t) : Valid (sw e) (pin e (sw f)) (tower e f z) := by
  intro S hs
  unfold pick
  split
  · next hw => exact cover_iff e _ S hw
  · next hw =>
    let v := pin e (sw f)
    let j (k : Fin R) := if h : ∃ i, pin e i = k then h.choose else sw f
    have read (i : Fin r) : j (pin e i) = i := by
      have hi : ∃ a, pin e a = pin e i := ⟨i,rfl⟩
      unfold j
      rw [dif_pos hi]
      exact pinInj e hi.choose_spec
    have hv : v ∈ S := hs.resolve_left hw
    have proj (T : Addr R) (sub : T ⊆ S) (hit : v ∈ T) :
        atSet (tower e f z) T = atSet ((liftTable f).fill z) (T.image j) := by
      have eq : down e (bits T) = bits (T.image j) := by
        funext i
        simp only [down,bits,decide_eq_decide]
        constructor
        · exact fun h => mem_image.mpr ⟨_,h,read i⟩
        · intro h
          obtain ⟨k,hk,rfl⟩ := mem_image.mp h
          unfold j
          split
          · next a => rwa [a.choose_spec]
          · exact hit
      have no : sw e ∉ T := fun h => hw (sub h)
      change cond (bits T (sw e)) _ ((liftTable f).fill z (down e (bits T))) = _
      rw [show bits T (sw e) = false by simp [bits,no],cond_false,eq]
      rfl
    have jv : j v = sw f := read _
    rw [projectCover j v _ _ S hv proj, proj S (Subset.refl _) hv, jv]
    exact cover_iff f z _ (mem_image.mpr ⟨v,hv,jv⟩)

variable (p : Locks t l) {g a b u : ℕ}

theorem pairIsolates (o : SparseMask.Order (Fin R) N) (ord : Ordered (rank o))
    (layout : Layout l g a b u) (coeff : Fin g → Bits a × Bits b → Bool)
    {budget : ℕ} (room : (g+1) * 2^(a+b+8) ≤ budget) (Y : Block R)
    (same : report o budget Y =
      report o budget ((embedded e f p).fill (grouped (splitBits layout) coeff))) :
    Y = (embedded e f p).fill (grouped (splitBits layout) coeff) := by
  classical
  let z := grouped (splitBits layout) coeff
  let X := (embedded e f p).fill z
  let w := sw e
  let v := pin e (sw f)
  let J := pin e ∘ pin f
  let C := insert w (insert v (insert (J (tag p)) (univ.image (J ∘ lock p))))
  have csize : C.card ≤ 8 := by
    unfold C
    apply (card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (card_insert_le _ _).trans
    apply Nat.succ_le_succ
    exact card_image_le.trans (by simp)
  let loc (j : Fin g) (i : Fin a ⊕ Fin b) := J (key p (layout (.inl (j,i))))
  let D : Fin (g+1) → Addr R := Fin.cons C (fun j => C ∪ univ.image (loc j))
  let arg (S : Addr R) (j : Fin g) : Bits a × Bits b :=
    (fun i => bits S (loc j (.inl i)),fun i => bits S (loc j (.inr i)))
  let on (S : Addr R) := bits S (J (tag p))
  let allow (S : Addr R) := ¬ Active w v S ∧ need p (bits S ∘ J) = true
  let summand (j : Fin (g+1)) (S : Addr R) : ZMod 2 :=
    if allow S then
      Fin.cons (α := fun _ : Fin (g+1) => ZMod 2) (bitF (on S)) (fun k => if on S then 0 else bitF (coeff k (arg S k))) j
    else 0
  apply recoverPair o ord budget X Y w v (towerValid e f ((guard p).fill z)) _ same
  apply le_trans _ room
  apply smallSupport o ord _ D _ _ summand
  · intro S
    by_cases active : Active w v S
    · have off : ¬ allow S := fun h => h.1 active
      simp [rest,active,summand,off]
    have sub : S ⊆ body e f := by
      intro i hi
      apply (body_iff e f i).mpr
      exact ⟨fun h => active (Or.inr (by unfold v; rwa [← h])),
        fun h => active (Or.inl (by unfold w; rwa [← h]))⟩
    have eq : atSet X S =
        (need p (bits S ∘ J) && cond (on S) true (lookupXor coeff (arg S))) :=
      onBody e f ((guard p).fill z) sub
    simp only [rest,if_neg active,eq]
    by_cases ready : need p (bits S ∘ J) = true
    · have ok : allow S := ⟨active,ready⟩
      rw [Fin.sum_univ_succ]
      cases tagval : on S
      · simpa [ready,summand,ok,tagval,lookupXor,bitF] using
          xorSum (fun j => coeff j (arg S j))
      · simp [ready,summand,ok,tagval]
    · have off : ¬ allow S := fun h => ready h.2
      simp [ready,summand,off,bitF]
  · intro j i hi T
    have outsideC : i ∉ C := by
      intro h
      apply hi
      cases j using Fin.cases <;> simp [D,h]
    have nw : w ≠ i := fun h => outsideC (h ▸ mem_insert_self _ _)
    have nv : v ≠ i := fun h => outsideC (h ▸ mem_insert_of_mem (mem_insert_self _ _))
    have nt : J (tag p) ≠ i := fun h =>
      outsideC (h ▸ mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
    have nlock (k : Fin 5) : J (lock p k) ≠ i := fun h =>
      outsideC (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
        (mem_image.mpr ⟨k,mem_univ _,h⟩))))
    have sameOn : on (insert i T) = on T := by simp [on,bits,nt]
    have sameNeed : need p (bits (insert i T) ∘ J) = need p (bits T ∘ J) := by
      apply Bool.eq_iff_iff.mpr
      simp [need,bits,nlock]
    have sameAllow : allow (insert i T) ↔ allow T := by
      simp [allow,Active,sameNeed,nw,nv]
    cases j using Fin.cases with
    | zero => simp [summand,sameAllow,sameOn]
    | succ k =>
      have miss (a : Fin a ⊕ Fin b) : loc k a ≠ i := by
        intro h
        apply hi
        simp only [D,Fin.cons_succ]
        exact mem_union_right _ (mem_image.mpr ⟨a,mem_univ _,h⟩)
      have sameArg : arg (insert i T) k = arg T k := by simp [arg,bits,miss]
      simp [summand,sameAllow,sameOn,sameArg]
  · intro j
    cases j using Fin.cases with
    | zero => simpa [D] using (show C.card ≤ a+b+8 by omega)
    | succ k =>
      simp only [D,Fin.cons_succ]
      apply (card_union_le _ _).trans
      have aux : (univ.image (loc k)).card ≤ a+b := card_image_le.trans (by simp)
      omega

end
end ResetScan.Shift.Nested

