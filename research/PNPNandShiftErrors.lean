import PNPNandShift

/-!
# NAND synthesis and scanner errors for the shifted-equality embedding

Research with @ipt01titus. The contrast between address complexity and
streaming over the entire truth table is essential to these statements.
-/

namespace ResetScan.Shift
open Synthesis NandCube NandCube.MaskProof Erasure OrderedScan FreeScan

variable {I : Type} [Fintype I] [AddCommGroup I] {R r n g a b u B s : ℕ}
variable (e : Ports I R r)

lemma port (G : Gates) (i : Fin R) : Ready G (fun x : Bits R => x i) :=
  ⟨i.val + 2, fun _ x => readVar _ x _⟩

omit [Fintype I] in
lemma allChecks (G : Gates) (ps : List (I × I)) :
    Build G (fun x => ps.all (ok e x)) (7 * ps.length) := by
  induction ps with
  | nil => exact ⟨[],le_rfl,1,fun _ x => readTrue _ x⟩
  | cons p ps ih =>
    obtain ⟨u,hu,rest⟩ := ih
    obtain ⟨v,hv,diff⟩ := (port (G ++ u) (left e p.2)).parity
      (port (G ++ u) (right e (p.2+p.1)))
    obtain ⟨w,hw,pass⟩ := (port (G ++ u ++ v) (flag e p.1)).gate diff
    obtain ⟨t,ht,neg⟩ := pass.gate ((rest.later v).later w)
    obtain ⟨l,hl,res⟩ := neg.gate neg
    refine ⟨u ++ v ++ w ++ t ++ l, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons]
      omega
    · simpa only [List.append_assoc, List.all_cons, ok, Bool.and_self, Bool.not_not] using res

def extra (I : Type) [Fintype I] := 7 * (Fintype.card I * Fintype.card I) + 4

theorem easy (layout : Layout r g a b u) (space : 2^a ≤ B*s)
    (room : R+2+(gates g a b B s + extra I) < 2^(4*(R+1)))
    (cap : 8*(gates g a b B s + extra I) ≤ n^3)
    (coeff : Fin g → Bits a × Bits b → Bool) :
    Easy n ((liftTable e).fill (grouped (splitBits layout) coeff)) := by
  let ix : Fin g → Fin a → Fin R := fun j i => pin e (layout (.inl (j,.inl i)))
  let iy : Fin g → Fin b → Fin R := fun j i => pin e (layout (.inl (j,.inr i)))
  let f := grouped (splitBits layout) coeff
  obtain ⟨G,hG,avail⟩ := assemble ix iy space coeff []
  change Ready ([] ++ G) (fun x => f (fun i => x (pin e i))) at avail
  rw [List.nil_append] at avail
  obtain ⟨v,hv,test⟩ := allChecks e G (Finset.univ : Finset (I × I)).toList
  change Ready (G ++ v) (mark e) at test
  obtain ⟨w,hw,nw⟩ := (port (G ++ v) (sw e)).mux (avail.later v) test
  apply toEasy (c := g*(cost a b B s + 4) + extra I) _ (by unfold gates at room; omega)
    (by unfold gates at cap; omega)
  refine ⟨G ++ v ++ w, ?_, ?_⟩
  · simp only [Finset.length_toList, Finset.card_univ, Fintype.card_prod] at hv
    simp only [List.length_append, extra]
    omega
  · rw [List.nil_append]
    exact nw

/-- A scanner is unconstrained on all blocks with a cheap decomposition
across even one balanced data cut. -/
def Hard (X : Block R) : Prop :=
  ∀ c, balanced e c → ∀ m : ℕ, Factors (Fin m) c X → bound I ≤ m

theorem hard (z : Block r) : Hard e ((liftTable e).fill z) := by
  classical
  intro c hc m h
  simpa using lower e z hc h

theorem errors {α : Type} {m p L d t h w K : ℕ} {menu : Fin m → Obs (Bits R)}
    (hn : 1000000 ≤ n) (hr : R+R ≤ n) (start : α) (step : α → Bool → α) (out : α → Bool)
    {proxy : Block R → α} (tree : Tree menu p L d t proxy)
    (agree : ∀ X, Hard e X → proxy X = blockState start step R X)
    (allow : ∀ j, Allowed (liftTable e).fill (menu j))
    (size : g*(a+b)+u = r) (space : 2^a ≤ B*s)
    (room : R+2+(gates g a b B s + extra I) < 2^(4*(R+1)))
    (cap : 8*(gates g a b B s + extra I) ≤ n^3)
    (hg : 0 < g) (density : 2^r ≤ 2^w * h)
    (rate : K + (2^a*2^b)*w ≤ 1 + g*(2^a*2^b - 1))
    (few : m < 2^K) (cheap : 2 ^ (p*(h+1)) * (charge L ^ d * 2 ^ t) < 2 ^ (2 ^ r)) :
    ∃ W : Finset (List Bool), 2^((n/11)^2) ≤ W.card ∧
      ∀ v ∈ W, v.length = 2^n ∧ ¬(out (v.foldl step start) = true ↔ Fits n ((n+1)^4) v) := by
  obtain ⟨small,proto⟩ := restrict (liftTable e) allow tree
  have actual : (fun x => proxy ((liftTable e).fill x)) =
      (fun x => blockState start step R ((liftTable e).fill x)) :=
    funext fun x => agree _ (hard e x)
  rw [actual] at proto
  let layout : Layout r g a b u := Fintype.equivOfCardEq (by simp [size])
  obtain ⟨c,lowCost⟩ := rarePath (grouped (splitBits layout)) small p h (2^K)
    (groupedRarity (splitBits layout) hg density (by simpa [Bits] using rate)) few
  obtain ⟨Y,ne,same⟩ := proto.controlled.partner _ lowCost (by simpa [Bits] using cheap)
  obtain ⟨x,hx,vx,smallG⟩ := easy e layout space room cap c
  obtain ⟨y,hy,vy⟩ := tbl ((liftTable e).fill Y)
  apply collisionErrors hn hr start step out hx hy _ smallG
  · rw [atBlock start step x hx _ vx, atBlock start step y hy _ vy]
    exact same.symm
  · intro hxy
    apply ne
    apply inject e
    funext i
    rw [← vy i, ← hxy, vx]

end ResetScan.Shift

