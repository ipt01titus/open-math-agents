import PNPNandShiftNested

/-!
# An injective embedding on which the entire hidden-switch summary is constant

Research with @ipt01titus. Five required pins keep every variable entry
out of the caches. One bypass bit forces a common positive witness.
-/

namespace ResetScan.Shift.Nested
open Finset Synthesis Erasure SparseMask Learn NandCube NandCube.MaskProof

noncomputable section

variable {I : Type} [Fintype I] [AddCommGroup I] {R r t l N : ℕ}
variable (e : Ports I R r) (f : Ports I r t)

abbrev Locks (t l : ℕ) := (Fin 5 ⊕ Option (Fin l)) ≃ Fin t
variable (p : Locks t l)

def lock (j : Fin 5) := p (.inl j)
def tag := p (.inr none)
def key (i : Fin l) := p (.inr (some i))

def need (x : Bits t) := (List.ofFn (lock p)).all x

def guard : Sub (Bits t) (Bits l) where
  coord x := fun i => x (key p i)
  value x b := need p x && cond (x (tag p)) true b

def embedded : Sub (Bits R) (Bits l) where
  coord x := (guard p).coord (down f (down e x))
  value x b := (liftTable e).value x ((liftTable f).value (down e x)
    ((guard p).value (down f (down e x)) b))

lemma asTower (u : Block l) :
    (embedded e f p).fill u = tower e f ((guard p).fill u) := rfl

lemma guardInj : Function.Injective (guard p).fill := by
  intro u v eq
  funext y
  let x : Bits t := fun k => Sum.elim (fun _ => true) (fun s => s.elim false y) (p.symm k)
  simpa [Sub.fill,guard,need,List.all_eq_true,List.mem_ofFn,lock,tag,key,x] using congrFun eq x

theorem embeddedInj : Function.Injective (embedded e f p).fill := by
  intro u v h
  exact guardInj p (inject f (inject e h))

omit [Fintype I] [AddCommGroup I] in
lemma pinInj : Function.Injective (pin e) := by
  intro a b eq
  simpa [pin] using eq

omit [Fintype I] [AddCommGroup I] in
lemma darkGuard (u : Block l) : Dark e f ((guard p).fill u) := by
  constructor
  · simp [Sub.fill,guard,need]
  intro S hs
  have hn : need p (down f (down e (bits S))) = false := by
    by_contra! h
    have yes : need p (down f (down e (bits S))) = true := by simpa using h
    let j (k : Fin 5) := pin e (pin f (lock p k))
    have hj : Function.Injective j :=
      (pinInj e).comp ((pinInj f).comp (fun a b h' => by simpa [lock] using h'))
    have sub : univ.image j ⊆ S := by
      intro i hi
      obtain ⟨k,_,rfl⟩ := mem_image.mp hi
      have hh := List.all_eq_true.mp yes (lock p k) (List.mem_ofFn.mpr ⟨k,rfl⟩)
      simpa [j,down,bits] using hh
    have sz := (card_le_card sub).trans hs
    rw [card_image_of_injective _ hj,card_univ,Fintype.card_fin] at sz
    omega
  simp [Sub.fill,guard,hn]

theorem blind (o : SparseMask.Order (Fin R) N) (ord : Ordered (rank o))
    {budget : ℕ} (small : budget < bound I) (x y : Block l) :
    allSwitches o budget ((embedded e f p).fill x) =
      allSwitches o budget ((embedded e f p).fill y) :=
  sameAll e f o ord (darkGuard e f p x) (darkGuard e f p y) small

/- The extra seven gates per flag and pair also work on reindexed wires. -/
omit [Fintype I] in
lemma projected (j : Fin r → Fin R) (G : Gates) (ps : List (I × I)) :
    Build G (fun x : Bits R => ps.all (ok f (x ∘ j))) (7 * ps.length) := by
  induction ps with
  | nil => exact ⟨[],le_rfl,1,fun _ x => readTrue _ x⟩
  | cons a ps ih =>
    obtain ⟨u,hu,rest⟩ := ih
    obtain ⟨v,hv,diff⟩ := (port (G ++ u) (j (left f a.2))).parity
      (port (G ++ u) (j (right f (a.2+a.1))))
    obtain ⟨w,hw,pass⟩ := (port (G ++ u ++ v) (j (flag f a.1))).gate diff
    obtain ⟨t,ht,neg⟩ := pass.gate ((rest.later v).later w)
    obtain ⟨l,hl,res⟩ := neg.gate neg
    refine ⟨u ++ v ++ w ++ t ++ l, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons]
      omega
    · simpa only [List.append_assoc, List.all_cons, ok, Function.comp_apply,
        Bool.and_self, Bool.not_not] using res

lemma attach (j : Fin r → Fin R) {G : Gates} {z : Block t}
    (avail : Ready G (fun x : Bits R => z (down f (x ∘ j)))) :
    Build G (fun x : Bits R => (liftTable f).fill z (x ∘ j)) (extra I) := by
  obtain ⟨u,hu,test⟩ := projected f j G (Finset.univ : Finset (I × I)).toList
  obtain ⟨v,hv,res⟩ := (port (G ++ u) (j (sw f))).mux (avail.later u) test
  refine ⟨u ++ v, ?_, ?_⟩
  · simp only [Finset.length_toList, Finset.card_univ, Fintype.card_prod] at hu
    simp only [List.length_append,extra]
    omega
  · rw [← List.append_assoc]
    exact res

lemma andPins {G : Gates} {F : Block R} (avail : Ready G F) (is : List (Fin R)) :
    Build G (fun x : Bits R => is.all x && F x) (2 * is.length) := by
  induction is with
  | nil =>
    refine ⟨[], le_rfl, ?_⟩
    simpa using avail
  | cons i is ih =>
    obtain ⟨u,hu,rest⟩ := ih
    obtain ⟨v,hv,neg⟩ := (port (G ++ u) i).gate rest
    obtain ⟨w,hw,res⟩ := neg.gate neg
    refine ⟨u ++ v ++ w, ?_, ?_⟩
    · simp only [List.length_append,List.length_cons]
      omega
    · simpa only [List.append_assoc,List.all_cons,Bool.and_assoc,Bool.and_self,Bool.not_not] using res

lemma secure (j : Fin t → Fin R) {G : Gates} {z : Block l}
    (avail : Ready G (fun x : Bits R => z (fun i => x (j (key p i))))) :
    Build G (fun x : Bits R => (guard p).fill z (x ∘ j)) 14 := by
  have top : Ready G (fun _ : Bits R => true) := ⟨1,fun _ x => readTrue _ x⟩
  obtain ⟨u,hu,orGate⟩ := (port G (j (tag p))).mux avail top
  obtain ⟨v,hv,res⟩ := andPins orGate ((List.ofFn (lock p)).map j)
  refine ⟨u ++ v, ?_, ?_⟩
  · simp only [List.length_map,List.length_ofFn] at hv
    rw [List.length_append]
    omega
  · rw [← List.append_assoc]
    simpa only [List.all_map, Sub.fill,guard,need,Function.comp_apply] using res

variable {g a b B s u n : ℕ}

def added (I : Type) [Fintype I] := 2 * extra I + 14

theorem cheapTable (layout : Layout l g a b u) (space : 2^a ≤ B*s)
    (room : R+2+(gates g a b B s + added I) < 2^(4*(R+1)))
    (cap : 8*(gates g a b B s + added I) ≤ n^3)
    (coeff : Fin g → Bits a × Bits b → Bool) :
    Easy n ((embedded e f p).fill (grouped (splitBits layout) coeff)) := by
  let loc := pin e ∘ pin f
  let ix : Fin g → Fin a → Fin R := fun j i => loc (key p (layout (.inl (j,.inl i))))
  let iy : Fin g → Fin b → Fin R := fun j i => loc (key p (layout (.inl (j,.inr i))))
  let z := grouped (splitBits layout) coeff
  obtain ⟨G,hG,avail⟩ := assemble ix iy space coeff []
  rw [List.nil_append] at avail
  obtain ⟨v,hv,a1⟩ := secure p loc (z := z) avail
  obtain ⟨w,hw,a2⟩ := attach f (pin e) (z := (guard p).fill z) a1
  obtain ⟨j,hj,a3⟩ := attach e id (z := (liftTable f).fill ((guard p).fill z)) a2
  apply toEasy (c := g*(cost a b B s + 4) + added I) _ (by unfold gates at room; omega)
    (by unfold gates at cap; omega)
  refine ⟨G ++ v ++ w ++ j, ?_, ?_⟩
  · simp only [List.length_append,added]
    omega
  · rw [List.nil_append]
    exact a3

/-- All switch scans, all sub-threshold budgets, all linear extensions. -/
def SameInfo (I : Type) [Fintype I] (X Y : Block R) : Prop :=
  ∀ (N : ℕ) (o : SparseMask.Order (Fin R) N), Ordered (rank o) →
    ∀ budget < bound I, allSwitches o budget X = allSwitches o budget Y

def Resistant (I : Type) [Fintype I] (X : Block R) : Prop :=
  ∀ (v : Fin R) (k : ℕ), Cubes (Fin k) (zeroSide v X) → bound I ≤ k

theorem resistant (x : Block l) : Resistant I ((embedded e f p).fill x) := by
  intro v k h
  simpa using survives e f v ((guard p).fill x) h

open FreeScan OrderedScan

/-- On each class with the same side information a different menu and
tree are permitted. There is no condition on non-resistant blocks. -/
theorem errors {α : Type} {m P L d T h w K : ℕ}
    (hn : 1000000 ≤ n) (hr : R+R ≤ n) (start : α) (step : α → Bool → α) (out : α → Bool)
    (simulate : ∀ X : Block R, Resistant I X →
      ∃ (menu : Fin m → Obs (Bits R)) (proxy : Block R → α),
        Tree menu P L d T proxy ∧ (∀ j, Allowed (embedded e f p).fill (menu j)) ∧
        ∀ Y, Resistant I Y → SameInfo I X Y → proxy Y = blockState start step R Y)
    (size : g*(a+b)+u = l) (space : 2^a ≤ B*s)
    (room : R+2+(gates g a b B s + added I) < 2^(4*(R+1)))
    (cap : 8*(gates g a b B s + added I) ≤ n^3)
    (hg : 0 < g) (density : 2^l ≤ 2^w * h)
    (rate : K + (2^a*2^b)*w ≤ 1 + g*(2^a*2^b - 1))
    (few : m < 2^K) (cheap : 2 ^ (P*(h+1)) * (charge L ^ d * 2 ^ T) < 2 ^ (2 ^ l)) :
    ∃ W : Finset (List Bool), 2^((n/11)^2) ≤ W.card ∧
      ∀ v ∈ W, v.length = 2^n ∧ ¬(out (v.foldl step start) = true ↔ Fits n ((n+1)^4) v) := by
  obtain ⟨menu,proxy,tree,allow,agree⟩ := simulate _ (resistant e f p (blankWord l))
  obtain ⟨small,proto⟩ := restrict (embedded e f p) allow tree
  have actual : (fun x => proxy ((embedded e f p).fill x)) =
      (fun x => blockState start step R ((embedded e f p).fill x)) := by
    funext x
    exact agree _ (resistant e f p x) (fun _ o ord _ lt => blind e f p o ord lt _ _)
  rw [actual] at proto
  let layout : Layout l g a b u := Fintype.equivOfCardEq (by simp [size])
  obtain ⟨c,lowCost⟩ := rarePath (grouped (splitBits layout)) small P h (2^K)
    (groupedRarity (splitBits layout) hg density (by simpa [Bits] using rate)) few
  obtain ⟨Y,ne,same⟩ := proto.controlled.partner _ lowCost (by simpa [Bits] using cheap)
  obtain ⟨x,hx,vx,smallG⟩ := cheapTable e f p layout space room cap c
  obtain ⟨y,hy,vy⟩ := tbl ((embedded e f p).fill Y)
  apply collisionErrors hn hr start step out hx hy _ smallG
  · rw [atBlock start step x hx _ vx, atBlock start step y hy _ vy]
    exact same.symm
  · intro hxy
    apply ne
    apply embeddedInj e f p
    funext i
    rw [← vy i, ← hxy, vx]

end
end ResetScan.Shift.Nested

