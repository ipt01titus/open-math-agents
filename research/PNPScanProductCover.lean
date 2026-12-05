import Mathlib
/-! Exact affine cover of the graph of all Boolean products on the edges of a graph.
A minimal set of coordinates separating the points of any affine patch is independent. -/
namespace ScanProductCover
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]
abbrev Word (I : Type) := I → Bool
def mix (a b c : Bool) := xor (xor a b) c
def blend (a b c : Word I) : Word I := fun i => mix (a i) (b i) (c i)
def Patch (G : SimpleGraph I) (A : Finset (Word I)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, blend a b c ∈ A ∧ ∀ i j, G.Adj i j →
    (blend a b c i && blend a b c j) = mix (a i && a j) (b i && b j) (c i && c j)

def Separates (A : Finset (Word I)) (s : Finset I) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, (∀ j ∈ s, x j=y j) → x=y

theorem bool_obstruction : ∀ a b t x y u v : Bool,
    a ≠ b → u ≠ v →
    (mix a b x && mix t t u) = mix (a && t) (b && t) (x && u) →
    (mix a b y && mix t t v) = mix (a && t) (b && t) (y && v) → False := by decide

def Independent (G : SimpleGraph I) (s : Finset I) := ∀ i ∈ s, ∀ j ∈ s, ¬ G.Adj i j

theorem patch_independent (G : SimpleGraph I) (A : Finset (Word I)) (flat : Patch G A) :
    ∃ s : Finset I, Independent G s ∧ Separates A s := by
  classical
  have someSize : ∃ k : ℕ, ∃ s : Finset I, Separates A s ∧ s.card=k :=
    ⟨_,univ,fun x _ y _ h => funext (fun i => h i (mem_univ i)),rfl⟩
  obtain ⟨s,hs,size⟩ := Nat.find_spec someSize
  have essential (i : I) (hi : i ∈ s) :
      ∃ a ∈ A, ∃ b ∈ A, a i ≠ b i ∧ ∀ j ∈ s, j≠i → a j=b j := by
    have removed : ¬ Separates A (s.erase i) := by
      intro h
      have le := Nat.find_min' someSize ⟨s.erase i,h,rfl⟩
      have lt := card_erase_lt_of_mem hi
      omega
    unfold Separates at removed
    push Not at removed
    obtain ⟨x,hx,y,hy,agree,ne⟩ := removed
    refine ⟨x,hx,y,hy,?_,fun j hj hji => agree j (mem_erase.mpr ⟨hji,hj⟩)⟩
    intro same
    apply ne (hs x hx y hy ?_)
    intro j hj
    by_cases h : j=i
    · simpa [h] using same
    · exact agree _ (mem_erase.mpr ⟨h,hj⟩)
  refine ⟨s,?_,hs⟩
  intro i hi j hj edge
  obtain ⟨a,ha,b,hb,ab,rest⟩ := essential i hi
  obtain ⟨x,hx,y,hy,xy,_⟩ := essential j hj
  have jEq := rest j hj edge.ne.symm
  have A1 := (flat a ha b hb x hx).2 i j edge
  have A2 := (flat a ha b hb y hy).2 i j edge
  simp only [blend,← jEq] at A1 A2
  exact bool_obstruction _ _ _ _ _ _ _ ab xy A1 A2

theorem patch_size (G : SimpleGraph I) (alpha : ℕ) (upper : ∀ s, Independent G s → s.card ≤ alpha)
    (A : Finset (Word I)) (flat : Patch G A) : A.card ≤ 2^alpha := by
  obtain ⟨s,ind,sep⟩ := patch_independent G A flat
  let f : A → (s → Bool) := fun x j => x.val j.val
  have inj : Function.Injective f := by
    intro x y he
    exact Subtype.ext (sep x x.property y y.property (fun j hj => congrFun he ⟨j,hj⟩))
  have card := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_coe,Fintype.card_fun,Fintype.card_bool] at card
  exact card.trans (Nat.pow_le_pow_right (by decide) (upper s ind))

theorem cover_lower (G : SimpleGraph I) (alpha tau : ℕ) (balance : Fintype.card I=alpha+tau)
    (upper : ∀ s, Independent G s → s.card ≤ alpha)
    {t : ℕ} (family : Fin t → Finset (Word I)) (flat : ∀ j, Patch G (family j))
    (cover : ∀ w : Word I, ∃ j, w ∈ family j) : 2^tau ≤ t := by
  classical
  have allWords : univ.biUnion family = univ := by ext w; simp [cover w]
  have h := Finset.card_biUnion_le (s:=univ) (t:=family)
  rw [allWords] at h
  have h2 := Finset.sum_le_sum (s:=univ) (fun j _ => patch_size G alpha upper (family j) (flat j))
  have both := h.trans h2
  simp [Word,balance,pow_add] at both
  exact Nat.le_of_mul_le_mul_left (by simpa [Nat.mul_comm] using both : 2^alpha*2^tau ≤ 2^alpha*t) (by positivity)

def slice (s : Finset I) (v : s → Bool) : Finset (Word I) :=
  univ.filter (fun x => ∀ j : s, x j.val = v j)

theorem slice_patch (G : SimpleGraph I) (s : Finset I) (covers : ∀ i j, G.Adj i j → i∈s ∨ j∈s)
    (v : s → Bool) : Patch G (slice s v) := by
  intro a ha b hb c hc
  have ha' := (mem_filter.mp ha).2
  have hb' := (mem_filter.mp hb).2
  have hc' := (mem_filter.mp hc).2
  have uniform : ∀ a b c z : Bool, (z && mix a b c)=mix (z && a) (z && b) (z && c) := by decide
  have rep : ∀ z : Bool, mix z z z=z := by decide
  refine ⟨mem_filter.mpr ⟨mem_univ _,fun j => ?_⟩,?_⟩
  · simp only [blend,ha' j,hb' j,hc' j,rep]
  · intro i j e
    rcases covers i j e with hi|hj
    · let u : s := ⟨i,hi⟩
      have va : a i = v u := ha' u
      have vb : b i = v u := hb' u
      have vc : c i = v u := hc' u
      simpa only [blend,va,vb,vc,rep] using uniform (a j) (b j) (c j) (v u)
    · let u : s := ⟨j,hj⟩
      have va : a j = v u := ha' u
      have vb : b j = v u := hb' u
      have vc : c j = v u := hc' u
      simpa only [blend,va,vb,vc,rep,Bool.and_comm] using uniform (a i) (b i) (c i) (v u)

theorem slices_cover (s : Finset I) (x : Word I) : x ∈ slice s (fun j => x j.val) :=
  mem_filter.mpr ⟨mem_univ _,fun _ => rfl⟩


omit [Fintype I] [DecidableEq I] in
theorem projected_patch {P : Type} (G : SimpleGraph I) (A : Finset (Word I))
    (K : Set P) (op : P → P → P → P) (x : P → Word I) (z : P → I → I → Bool)
    (closed : ∀ a ∈ K, ∀ b ∈ K, ∀ c ∈ K, op a b c ∈ K)
    (projX : ∀ a b c, x (op a b c) = blend (x a) (x b) (x c))
    (projZ : ∀ a b c i j, z (op a b c) i j = mix (z a i j) (z b i j) (z c i j))
    (graph : ∀ a ∈ K, ∀ i j, G.Adj i j → z a i j = (x a i && x a j))
    (image : ∀ w, w ∈ A ↔ ∃ a ∈ K, x a = w) : Patch G A := by
  intro u hu v hv w hw
  obtain ⟨a,ha,rfl⟩ := (image _).mp hu
  obtain ⟨b,hb,rfl⟩ := (image _).mp hv
  obtain ⟨c,hc,rfl⟩ := (image _).mp hw
  have hd := closed a ha b hb c hc
  refine ⟨(image _).mpr ⟨_,hd,projX a b c⟩,?_⟩
  intro i j e
  rw [← projX,← graph _ hd _ _ e,projZ,graph _ ha _ _ e,graph _ hb _ _ e,graph _ hc _ _ e]

theorem cover_upper (G : SimpleGraph I) (s : Finset I)
    (covers : ∀ i j, G.Adj i j → i ∈ s ∨ j ∈ s) :
    ∃ family : Fin (2^s.card) → Finset (Word I),
      (∀ j, Patch G (family j)) ∧ ∀ w : Word I, ∃ j, w ∈ family j := by
  classical
  have card : Fintype.card (s → Bool) = 2^s.card := by simp
  let e := Fintype.equivFinOfCardEq card
  refine ⟨fun j => slice s (e.symm j),fun j => slice_patch G s covers _,?_⟩
  intro w
  refine ⟨e (fun j => w j.val),?_⟩
  simp only [Equiv.symm_apply_apply]
  exact slices_cover s w


abbrev V (n : ℕ) := Fin n → ZMod 2

/-- On one consistent yes path, all parity answers together specify a fiber of L.
The complete edge-product tuple determines its vertex tuple injectively. -/
theorem parity_path_depth (G : SimpleGraph I) (alpha tau e d : ℕ)
    (balance : Fintype.card I = alpha + tau) (upper : ∀ s, Independent G s → s.card ≤ alpha)
    (A : Finset (Word I)) (flat : Patch G A)
    (L : V (Fintype.card I + e) →ₗ[ZMod 2] V d) (v : V (Fintype.card I + e))
    (inj : {y // L y = L v} ↪ A) : e + tau ≤ d := by
  classical
  let f : LinearMap.ker L → {y // L y = L v} :=
    fun k => ⟨k.val + v, by simp [map_add,LinearMap.mem_ker.mp k.property]⟩
  have hf : Function.Injective f := by
    intro k j h
    exact Subtype.ext (add_right_cancel (congrArg Subtype.val h))
  have card := Fintype.card_le_of_injective (fun k => inj (f k)) (inj.injective.comp hf)
  have size := patch_size G alpha upper A flat
  rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker L),ZMod.card,Fintype.card_coe] at card
  have kerLe : Module.finrank (ZMod 2) (LinearMap.ker L) ≤ alpha := by
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (card.trans size)
  have rangeLe := Submodule.finrank_le (LinearMap.range L)
  have dims := L.finrank_range_add_finrank_ker
  have rd : Module.finrank (ZMod 2) (LinearMap.range L) ≤ d := by simpa [V] using rangeLe
  have cap : Fintype.card I + e ≤ d + alpha := by
    calc
      _ = Module.finrank (ZMod 2) (LinearMap.range L) + Module.finrank (ZMod 2) (LinearMap.ker L) := by
        simpa [V] using dims.symm
      _ ≤ _ := Nat.add_le_add rd kerLe
  omega

#print axioms parity_path_depth

#print axioms projected_patch
#print axioms cover_upper

#print axioms cover_lower
#print axioms slice_patch
end ScanProductCover
