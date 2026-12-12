import Mathlib

/-!
# From a collision to errors on many complete NAND tables

Credit to @ipt01titus. The encoded NAND evaluator follows @NotoriousPyro's
definition in the Left to Solve ordered recognition problem.
The proof is independent of the problem catalogue and imports Mathlib only.

The main finite statements are NandCube.manySuffixes, NandCube.collisionErrors
and NandFiber.cheapPathErrors. NandFiber.multiplicityOn and NandFiber.errorBoundOn
give the separate estimates on arbitrary faces of the input cube.
There is no claim of a general time lower bound or of separating P from NP.
-/

/-! ## The encoded evaluator and gate lists -/

namespace NandCube

def num (a : List Bool) : ℕ := a.foldl (fun j b => 2*j + cond b 1 0) 0

def bit (t a : List Bool) : Bool := (t[num a]?).getD false

def vec {n : ℕ} (a : List Bool) (i : Fin n) : Bool := (a[i.val]?).getD false

def raw (bits addr : List Bool) : Bool :=
  let w := 4 * (addr.length + 1)
  let read := fun start : ℕ => num ((bits.drop start).take w)
  let wires := (List.range (bits.length / (2*w))).foldl (fun (wires : List Bool) g =>
    let a := (wires[read (2*w*g)]?).getD false
    let b := (wires[read (2*w*g+w)]?).getD false
    wires ++ [!(a && b)]) (false :: true :: addr)
  if bits.length % (2*w) = 0 then wires.getLastD false else false

abbrev Gates := List (ℕ × ℕ)

def addGate (w : List Bool) (g : ℕ × ℕ) : List Bool :=
  w ++ [!((w[g.1]?).getD false && (w[g.2]?).getD false)]

def outG {n : ℕ} (gs : Gates) (a : Fin n → Bool) : Bool :=
  (gs.foldl addGate (false :: true :: List.ofFn a)).getLastD false

def mask {n : ℕ} (groups : List (List (Fin n))) (a : Fin n → Bool) : Bool :=
  groups.all (fun s => s.any a)

end NandCube

namespace NandCube

def support {h : ℕ} (a : Fin h → Bool) : Finset (Fin h) :=
  Finset.univ.filter (fun i => a i = true)

def std (h : ℕ) : Finset (Fin h) :=
  Finset.univ.filter (fun i : Fin h => h ≤ i.val+5)

end NandCube

namespace NandCube

def Fits (n b : ℕ) (t : List Bool) : Prop :=
  ∃ c : List Bool, c.length ≤ b ∧ ∀ a : List Bool, a.length = n → raw c a = bit t a

def Small {n : ℕ} (F : (Fin n → Bool) → Bool) : Prop :=
  ∃ gs : Gates, 8*gs.length ≤ (n+1)^3 ∧ ∀ a : Fin n → Bool, outG gs a = F a

end NandCube

/-! ## Bounds for gate and index encodings -/

namespace NandCube

/-- Five disjoint groups provide more editable blocks than twice the code budget. -/
lemma packCount {h r : ℕ} (hn : 1000000 ≤ h+r) (hr : r ≤ h) :
    2*(h+r+1)^4+1 ≤ (h/5)^5 := by
  let s := h/5
  have hs : 3*11^4 ≤ s := by
    norm_num
    dsimp [s]
    omega
  have hp : 0 < s := by omega
  have hb : h+r+1 ≤ 11*s := by dsimp [s]; omega
  calc
    _ ≤ 2*(11*s)^4+1 := Nat.add_le_add_right
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hb 4)) 1
    _ ≤ 3*(11*s)^4 := by
      have ht : 0 < (11*s)^4 := by positivity
      omega
    _ = (3*11^4)*s^4 := by ring
    _ ≤ s*s^4 := Nat.mul_le_mul_right _ hs
    _ = (h/5)^5 := by dsimp [s]; ring

/-- The enlarged circuit still fits the fixed-width wire references. -/
lemma ptrRoom {n k : ℕ} (hn : 1000000 ≤ n) (hk : 8*k ≤ (n+1)^3) :
    n+2+k < 2^(4*(n+1)) := by
  have hp : 3 ≤ n+1 := by omega
  have hl : n+1 ≤ (n+1)^3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < n+1) (by decide : 1 ≤ 3)
  calc
    n+2+k < 3*(n+1)^3 := by omega
    _ ≤ (n+1)*(n+1)^3 := Nat.mul_le_mul_right _ hp
    _ = (n+1)^4 := by ring
    _ ≤ (2^(n+1))^4 := Nat.pow_le_pow_left (Nat.le_of_lt (n+1).lt_two_pow_self) 4
    _ = 2^(4*(n+1)) := by rw [← pow_mul, Nat.mul_comm (n+1) 4]

/-- The gap between the gate budgets pays for the control mask and copying. -/
lemma maskRoom {n k : ℕ} (hn : 1000000 ≤ n) (hk : 8*k ≤ n^3) :
    8*(max (k+1) 2 + 10*(5+n)) ≤ (n+1)^3 := by
  have hm : max (k+1) 2 ≤ k+2 := by omega
  have hn' : 100 ≤ n := by omega
  have hsq := Nat.mul_le_mul_right n hn'
  calc
    _ ≤ n^3 + 80*n + 416 := by omega
    _ ≤ (n+1)^3 := by nlinarith only [hn', hsq]

end NandCube

/-! ## Decoding and encoding fixed-width pointers -/

namespace NandCube

def readPair (c : List Bool) (w g : ℕ) : ℕ × ℕ :=
  (num ((c.drop (2*w*g)).take w), num ((c.drop (2*w*g+w)).take w))

lemma raw_eq_parse {n : ℕ} (a : Fin n → Bool) (c : List Bool) :
    raw c (List.ofFn a) =
      let w := 4 * (n+1)
      if c.length % (2*w) = 0 then
        outG ((List.range (c.length / (2*w))).map (readPair c w)) a
      else false := by
  simp only [raw, List.length_ofFn, outG, List.foldl_map, readPair, addGate]

lemma decodeGTight {n : ℕ} (c : List Bool) :
    ∃ gs : Gates, gs.length ≤ max (c.length / (8*(n+1))) 1 ∧
      ∀ a : Fin n → Bool, outG gs a = raw c (List.ofFn a) := by
  let w := 4 * (n+1)
  have he : 8*(n+1) = 2*w := by unfold w; ring
  rw [he]
  by_cases h : c.length % (2*w) = 0
  · refine ⟨(List.range (c.length / (2*w))).map (readPair c w), ?_, ?_⟩
    · simpa only [List.length_map, List.length_range] using
        (le_max_left (c.length / (2*w)) 1)
    · intro a
      rw [raw_eq_parse]
      exact (if_pos h).symm
  · refine ⟨[(1,1)], le_max_right _ _, ?_⟩
    intro a
    rw [raw_eq_parse]
    simp [show c.length % (2*(4*(n+1))) ≠ 0 from h, outG, addGate, List.getLastD]

lemma decodeG {n : ℕ} (c : List Bool) :
    ∃ gs : Gates, gs.length ≤ c.length / (8*(n+1)) + 1 ∧
      ∀ a : Fin n → Bool, outG gs a = raw c (List.ofFn a) := by
  obtain ⟨gs, hs, ho⟩ := decodeGTight (n := n) c
  exact ⟨gs, hs.trans (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)), ho⟩

lemma packPointer (w i : ℕ) (h : i < 2^w) :
    ∃ t : List Bool, t.length = w ∧ num t = i := by
  induction w generalizing i with
  | zero =>
    simp only [pow_zero] at h
    exact ⟨[], rfl, by rw [show i = 0 by omega]; rfl⟩
  | succ w ih =>
    rw [pow_succ] at h
    obtain ⟨t, ht, hv⟩ := ih (i/2) (by omega)
    refine ⟨t ++ [decide (i%2 = 1)], by simp [ht], ?_⟩
    unfold num at hv ⊢
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hv]
    by_cases hbit : i%2 = 1
    · simp [hbit]; omega
    · simp [hbit]; omega

lemma readPair_head (w : ℕ) (u v c : List Bool) (hu : u.length = w) (hv : v.length = w) :
    readPair (u ++ v ++ c) w 0 = (num u,num v) := by
  have ht (l l' : List Bool) (h : l.length = w) : (l ++ l').take w = l :=
    h ▸ List.take_left
  have hd (l l' : List Bool) (h : l.length = w) : (l ++ l').drop w = l' :=
    by rw [← h, List.drop_left]
  simp only [readPair, List.append_assoc, mul_zero, List.drop_zero, zero_add, ht _ _ hu,
    hd _ _ hu, ht _ _ hv]

lemma readPair_tail (w : ℕ) (u c : List Bool) (hu : u.length = 2*w) :
    (readPair (u ++ c) w) ∘ Nat.succ = readPair c w := by
  funext i
  have hd (j : ℕ) : (u ++ c).drop (2*w + j) = c.drop j := by
    rw [← List.drop_drop, ← hu, List.drop_left]
  simp only [Function.comp_apply, readPair, Nat.mul_succ, Nat.add_comm (2*w*i) (2*w),
    Nat.add_assoc, hd]

def capPair (w : ℕ) (g : ℕ × ℕ) : ℕ × ℕ :=
  (min g.1 (2^w - 1), min g.2 (2^w - 1))

lemma packGates (w : ℕ) (gs : Gates) :
    ∃ c : List Bool, c.length = 2*w*gs.length ∧
      (List.range gs.length).map (readPair c w) = gs.map (capPair w) := by
  induction gs with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons g gs ih =>
    obtain ⟨c, hc, hp⟩ := ih
    have pos : 0 < (2:ℕ)^w := by positivity
    obtain ⟨u, hu, eu⟩ := packPointer w (min g.1 (2^w-1)) (by omega)
    obtain ⟨v, hv, ev⟩ := packPointer w (min g.2 (2^w-1)) (by omega)
    have hlen : (u ++ v).length = 2*w := by simp [hu, hv, two_mul]
    refine ⟨u ++ v ++ c, ?_, ?_⟩
    · rw [List.length_append, hlen, hc, List.length_cons, Nat.mul_succ, Nat.add_comm]
    · rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
        readPair_tail w (u ++ v) c hlen, hp, readPair_head w u v c hu hv, eu, ev]
      rfl

lemma capPair_fold (w : ℕ) (gs : Gates) (l : List Bool)
    (h : l.length + gs.length < 2^w) :
    (gs.map (capPair w)).foldl addGate l = gs.foldl addGate l := by
  induction gs generalizing l with
  | nil => rfl
  | cons g gs ih =>
    rw [List.length_cons] at h
    have he (i : ℕ) : l[min i (2^w-1)]? = l[i]? := by
      by_cases hi : i ≤ 2^w-1
      · rw [min_eq_left hi]
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    have heq : addGate l (capPair w g) = addGate l g := by
      simp only [addGate, capPair, he]
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, heq]
    apply ih
    simp only [addGate, List.length_append, List.length_cons, List.length_nil]
    omega

lemma encodeG {n : ℕ} (gs : Gates) (hb : n+2+gs.length < 2^(4*(n+1))) :
    ∃ c : List Bool, c.length = 8*(n+1)*gs.length ∧
      ∀ a : Fin n → Bool, raw c (List.ofFn a) = outG gs a := by
  let w := 4 * (n+1)
  have he : 8*(n+1) = 2*w := by unfold w; ring
  obtain ⟨c,hc,hp⟩ := packGates w gs
  refine ⟨c, he.symm ▸ hc, ?_⟩
  intro a
  rw [raw_eq_parse]
  have hw : 0 < 2*w := by unfold w; positivity
  have hb' : (false :: true :: List.ofFn a).length + gs.length < 2^w := by
    simpa only [List.length_cons, List.length_ofFn] using hb
  change (if c.length % (2*w) = 0 then
    outG ((List.range (c.length / (2*w))).map (readPair c w)) a else false) = outG gs a
  rw [hc, Nat.mul_mod_right, if_pos rfl, Nat.mul_div_cancel_left _ hw, hp]
  unfold outG
  rw [capPair_fold w gs _ hb']

end NandCube

namespace NandCube

namespace Rewire

def start {n : ℕ} (a : Fin n → Bool) : List Bool :=
  false :: true :: List.ofFn a

/-- The gate region shifts by the change of arity, including invalid references. -/
def wire {r n : ℕ} (f : Fin r → Fin n) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | i + 2 => if h : i < r then (f ⟨i,h⟩).val + 2 else ((i-r)+n) + 2

def gate {r n : ℕ} (f : Fin r → Fin n) (g : ℕ × ℕ) : ℕ × ℕ :=
  (wire f g.1, wire f g.2)

lemma lookup {r n : ℕ} (f : Fin r → Fin n) (a : Fin n → Bool)
    (s : List Bool) (p : ℕ) :
    (start a ++ s)[wire f p]? = (start (a ∘ f) ++ s)[p]? := by
  match p with
  | 0 => rfl
  | 1 => rfl
  | i + 2 =>
    by_cases h : i < r
    · rw [wire, dif_pos h]
      change (List.ofFn a ++ s)[(f ⟨i,h⟩).val]? = (List.ofFn (a ∘ f) ++ s)[i]?
      rw [List.getElem?_append_left (by simp), List.getElem?_append_left (by simpa)]
      simp [h]
    · rw [wire, dif_neg h]
      change (List.ofFn a ++ s)[i-r+n]? = (List.ofFn (a ∘ f) ++ s)[i]?
      rw [List.getElem?_append_right (by simp), List.getElem?_append_right (by simp; omega)]
      simp

lemma simulate {r n : ℕ} (f : Fin r → Fin n) (a : Fin n → Bool)
    (gs : Gates) (s : List Bool) :
    ∃ u : List Bool, u.length = s.length + gs.length ∧
      (gs.map (gate f)).foldl addGate (start a ++ s) = start a ++ u ∧
      gs.foldl addGate (start (a ∘ f) ++ s) = start (a ∘ f) ++ u := by
  induction gs generalizing s with
  | nil => exact ⟨s, rfl, rfl, rfl⟩
  | cons g gs ih =>
    let w := start (a ∘ f) ++ s
    let b := !((w[g.1]?).getD false && (w[g.2]?).getD false)
    have hnew : addGate (start a ++ s) (gate f g) = start a ++ (s ++ [b]) := by
      simp only [addGate, gate, lookup, List.append_assoc]
      rfl
    have hold : addGate (start (a ∘ f) ++ s) g = start (a ∘ f) ++ (s ++ [b]) := by
      rw [addGate, List.append_assoc]
    obtain ⟨u, h, h1, h2⟩ := ih (s ++ [b])
    simp only [List.map_cons, List.foldl_cons, hnew, hold]
    refine ⟨u, ?_, h1, h2⟩
    simp at h ⊢
    omega

lemma copyWire (w : List Bool) (p : ℕ) :
    ([(p,p),(w.length,w.length)].foldl addGate w).getLastD false = (w[p]?).getD false := by
  have hh (b : Bool) : (w ++ [b])[w.length]? = some b := by
    rw [List.getElem?_append_right (le_refl _)]
    simp
  simp only [List.foldl_cons, List.foldl_nil, addGate, List.getLastD_eq_getLast?,
    List.getLast?_concat, hh, Option.getD_some, Bool.and_self, Bool.not_not]

end Rewire

open Rewire

/-- Any substitution by input coordinates preserves gate count, except that
the implicit output of an empty circuit can require a double negation. -/
lemma renameG {r n : ℕ} (gs : Gates) (f : Fin r → Fin n) :
    ∃ gs' : Gates, gs'.length ≤ max gs.length 2 ∧
      ∀ a : Fin n → Bool, outG gs' a = outG gs (a ∘ f) := by
  by_cases he : gs = []
  · subst gs
    let p := wire f (r+1)
    refine ⟨[(p,p),(n+2,n+2)], by simp, ?_⟩
    intro a
    have len : (start a).length = n+2 := by simp [start]
    have h : (start a)[p]? = (start (a ∘ f))[r+1]? := by
      simpa only [List.append_nil] using lookup f a [] (r+1)
    change ([(p,p),(n+2,n+2)].foldl addGate (start a)).getLastD false =
      (start (a ∘ f)).getLastD false
    rw [← len, copyWire, h, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
    simp [start]
  · refine ⟨gs.map (gate f), by simp, ?_⟩
    intro a
    obtain ⟨u, hu, h1, h2⟩ := simulate f a gs []
    have hne : u ≠ [] := by
      intro h
      subst u
      simp at hu
      exact he (List.length_eq_zero_iff.mp hu.symm)
    rw [List.append_nil] at h1 h2
    change ((gs.map (gate f)).foldl addGate (start a)).getLastD false =
      (gs.foldl addGate (start (a ∘ f))).getLastD false
    rw [h1, h2]
    simp only [List.getLastD_eq_getLast?, List.getLast?_append, List.getLast?_eq_some_getLast hne]
    rfl

end NandCube

namespace NandCube
namespace MaskProof

def pos (n : ℕ) (g : Gates) := n + 1 + g.length

def wire {n : ℕ} (g : Gates) (a : Fin n → Bool) (i : ℕ) :=
  ((g.foldl addGate (false :: true :: List.ofFn a))[i]?).getD false

lemma grow (t : Gates) (w : List Bool) :
    ∃ ys : List Bool, t.foldl addGate w = w ++ ys ∧ ys.length = t.length := by
  induction t generalizing w with
  | nil => exact ⟨[], by simp⟩
  | cons p t ih =>
    obtain ⟨ys, eq, hy⟩ := ih (addGate w p)
    exact ⟨(!((w[p.1]?).getD false && (w[p.2]?).getD false)) :: ys, by
      rw [List.foldl_cons, eq]
      simp [addGate, hy]⟩

lemma readLast {n : ℕ} (g : Gates) (a : Fin n → Bool) :
    wire g a (pos n g) = outG g a := by
  obtain ⟨ys, eq, hy⟩ := grow g (false :: true :: List.ofFn a)
  unfold wire pos outG
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, eq]
  have h : (false :: true :: List.ofFn a ++ ys).length - 1 = n + 1 + g.length := by
    simp only [List.length_append, List.length_cons, List.length_ofFn, hy]
    omega
  rw [h]

lemma keep {n : ℕ} (g t : Gates) (a : Fin n → Bool) :
    wire (g ++ t) a (pos n g) = outG g a := by
  rw [← readLast]
  let w := g.foldl addGate (false :: true :: List.ofFn a)
  obtain ⟨ys, eq, hy⟩ := grow g (false :: true :: List.ofFn a)
  have h : pos n g < w.length := by
    unfold w pos
    rw [eq]
    simp only [List.length_append, List.length_cons, List.length_ofFn, hy]
    omega
  obtain ⟨zs, he, _⟩ := grow t w
  unfold wire
  rw [List.foldl_append, he, List.getElem?_append_left h]

lemma readVar {n : ℕ} (g : Gates) (a : Fin n → Bool) (i : Fin n) :
    wire g a (i.val+2) = a i := by
  obtain ⟨ys, eq, _⟩ := grow g (false :: true :: List.ofFn a)
  have h : i.val + 2 < (false :: true :: List.ofFn a).length := by simp
  unfold wire
  rw [eq, List.getElem?_append_left h]
  simp [i.isLt]

lemma readTrue {n : ℕ} (g : Gates) (a : Fin n → Bool) : wire g a 1 = true := by
  obtain ⟨ys, eq, _⟩ := grow g (false :: true :: List.ofFn a)
  unfold wire
  rw [eq]
  simp

lemma nand {n : ℕ} (g : Gates) (a : Fin n → Bool) (i j : ℕ) :
    outG (g ++ [(i,j)]) a = !(wire g a i && wire g a j) := by
  unfold outG
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil, addGate, List.getLastD_concat]
  rfl

lemma inv {n : ℕ} (g : Gates) (a : Fin n → Bool) (i : ℕ) :
    outG (g ++ [(i,i)]) a = !wire g a i := by
  rw [nand, Bool.and_self]

lemma andWith {n : ℕ} (g t : Gates) :
    ∃ g' : Gates, g'.length = g.length + t.length + 2 ∧
    ∀ a : Fin n → Bool, outG g' a = (outG g a && outG (g ++ t) a) := by
  let g₁ := (g ++ t) ++ [(pos n g, pos n (g ++ t))]
  refine ⟨g₁ ++ [(pos n g₁, pos n g₁)], ?_, ?_⟩
  · simp [g₁, Nat.add_assoc]
  intro a
  rw [inv, readLast]
  unfold g₁
  rw [nand, keep, readLast, Bool.not_not]

lemma disj {n : ℕ} (g : Gates) (s : List (Fin n)) :
    ∃ t : Gates, t.length = 3 * s.length + 1 ∧
    ∀ a : Fin n → Bool, outG (g ++ t) a = s.any a := by
  induction s with
  | nil =>
    refine ⟨[(1,1)], by simp, ?_⟩
    intro a
    rw [inv, readTrue]
    rfl
  | cons i s ih =>
    obtain ⟨t, ht, he⟩ := ih
    let u := [(pos n (g ++ t), pos n (g ++ t))]
    let v := [(i.val + 2, i.val + 2)]
    let p := (pos n ((g ++ t) ++ u ++ v), pos n ((g ++ t) ++ u))
    refine ⟨t ++ u ++ v ++ [p], ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_nil, ht, u, v]
      omega
    intro a
    rw [← List.append_assoc, ← List.append_assoc, ← List.append_assoc]
    unfold p
    rw [nand, readLast, keep]
    unfold v
    rw [inv, readVar]
    unfold u
    rw [inv, readLast, he, List.any_cons]
    cases a i <;> cases s.any a <;> rfl

end MaskProof

lemma maskG {n : ℕ} (gs : Gates) (groups : List (List (Fin n))) :
    ∃ gs' : Gates, gs'.length ≤ gs.length + 10 * (groups.length + (groups.map List.length).sum) ∧
      ∀ a : Fin n → Bool, outG gs' a = (outG gs a && mask groups a) := by
  induction groups with
  | nil => exact ⟨gs, by simp [mask]⟩
  | cons s ss ih =>
    obtain ⟨g, hg, he⟩ := ih
    obtain ⟨t, ht, hd⟩ := MaskProof.disj g s
    obtain ⟨g', hg', ha⟩ := MaskProof.andWith (n := n) g t
    refine ⟨g', ?_, ?_⟩
    · simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega
    intro a
    rw [ha, he, hd]
    unfold mask
    rw [List.all_cons, Bool.and_assoc, Bool.and_comm (ss.all _)]

end NandCube

namespace NandCube

/-- Move a short circuit to the low inputs and gate its output by the five high groups. -/
lemma liftG {h r : ℕ} {x : List Bool} (hn : 1000000 ≤ h+r)
    (hx : Fits r ((r+1)*(h+r)^3) x) (g : List (List (Fin h)))
    (hg : g.length = 5) (hs : (g.map List.length).sum ≤ h) :
    Small (fun a : Fin (h+r) → Bool =>
      bit x (List.ofFn (a ∘ Fin.natAdd h)) && mask g (a ∘ Fin.castAdd r)) := by
  obtain ⟨c, hc, he⟩ := hx
  let k := c.length / (8*(r+1))
  have hk : 8*k ≤ (h+r)^3 := by
    apply Nat.le_of_mul_le_mul_left (c := r+1) _ (Nat.succ_pos r)
    rw [← Nat.mul_assoc, Nat.mul_comm (r+1) 8]
    exact (Nat.mul_div_le _ _).trans hc
  obtain ⟨gs, hgs, hgEval⟩ := decodeG (n := r) c
  obtain ⟨gs₁, h₁, he₁⟩ := renameG gs (Fin.natAdd h : Fin r → Fin (h+r))
  let g' := g.map (List.map (Fin.castAdd r))
  have hs' : (g'.map List.length).sum ≤ h := by
    simpa [g', List.map_map, Function.comp_def] using hs
  have hg' : g'.length = 5 := by simp [g', hg]
  obtain ⟨gs₂, h₂, he₂⟩ := maskG gs₁ g'
  refine ⟨gs₂, ?_, ?_⟩
  · have bound := maskRoom hn hk
    change gs.length ≤ k+1 at hgs
    omega
  intro a
  rw [he₂, he₁, hgEval, he (List.ofFn (a ∘ Fin.natAdd h)) List.length_ofFn]
  simp [mask, g', Function.comp_def]

end NandCube

namespace NandCube

lemma room {n : ℕ} (hn : 1000000 ≤ n) : 16 ≤ (n+1)^3 :=
  le_trans (show 16 ≤ (3:ℕ)^3 by decide) (Nat.pow_le_pow_left (by omega) _)

lemma fits_small {n : ℕ} (hn : 1000000 ≤ n) (t : List Bool)
    (F : (Fin n → Bool) → Bool) (ht : ∀ a, bit t (List.ofFn a) = F a) :
    Fits n ((n+1)^4) t ↔ Small F := by
  constructor
  · rintro ⟨c,hc,eval⟩
    obtain ⟨gs,hg,calcG⟩ := decodeGTight (n := n) c
    have div : 8*(c.length / (8*(n+1))) ≤ (n+1)^3 := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < n+1 by omega)
      calc
        _ = c.length / (8*(n+1)) * (8*(n+1)) := by ring
        _ ≤ c.length := Nat.div_mul_le_self _ _
        _ ≤ (n+1)^3*(n+1) := by simpa only [pow_succ (n+1) 3] using hc
    refine ⟨gs, by have := room hn; omega, ?_⟩
    intro a
    rw [calcG, eval _ (List.length_ofFn), ht]
  · rintro ⟨gs,hg,calcG⟩
    obtain ⟨c,hc,eval⟩ := encodeG (n := n) gs (ptrRoom hn hg)
    refine ⟨c, ?_, ?_⟩
    · rw [hc, show 8*(n+1)*gs.length = 8*gs.length*(n+1) by ring, pow_succ]
      exact Nat.mul_le_mul_right _ hg
    · intro l hl
      obtain ⟨a, rfl⟩ : ∃ a : Fin n → Bool, l = List.ofFn a := by
        subst n
        exact ⟨l.get, (List.ofFn_get _).symm⟩
      rw [eval, calcG, ht]

lemma renameSmall {n : ℕ} (hn : 1000000 ≤ n) {F : (Fin n → Bool) → Bool}
    (hf : Small F) (e : Fin n → Fin n) : Small (fun a => F (a ∘ e)) := by
  obtain ⟨gs,hg,eval⟩ := hf
  obtain ⟨t,ht,eq⟩ := renameG gs e
  refine ⟨t, by have := room hn; omega, fun a => ?_⟩
  rw [eq, eval]

def shuf {h r : ℕ} (σ : Equiv.Perm (Fin h)) : Fin (h+r) → Fin (h+r) :=
  Fin.append (fun i => Fin.castAdd r (σ i)) (Fin.natAdd h)

lemma shufAppend {h r : ℕ} (σ : Equiv.Perm (Fin h)) (a : Fin h → Bool) (b : Fin r → Bool) :
    Fin.append a b ∘ shuf (r := r) σ = Fin.append (a ∘ σ) b := by
  funext i
  cases i using Fin.addCases with
  | left i => simp [shuf]
  | right i => simp [shuf]

lemma smallShuf {h r : ℕ} (hn : 1000000 ≤ h+r)
    (F : (Fin (h+r) → Bool) → Bool) (σ : Equiv.Perm (Fin h)) :
    Small F ↔ Small (fun a => F (a ∘ shuf (r := r) σ)) := by
  refine ⟨fun hf => renameSmall hn hf _, fun hf => ?_⟩
  have inv (a : Fin (h+r) → Bool) : (a ∘ shuf (r := r) σ.symm) ∘ shuf (r := r) σ = a := by
    funext i
    cases i using Fin.addCases with
    | left i => simp [shuf]
    | right i => simp [shuf]
  simpa only [inv] using renameSmall hn hf (shuf (r := r) σ.symm)

end NandCube

/-! ## Independent active blocks -/

namespace NandCube

/-- Pack an independent choice from each of five disjoint groups.
A proper subset of a selected support misses at least one group. -/
lemma selectors {h m : ℕ} (_hh : 5 ≤ h) (hm : m ≤ (h/5)^5) :
    ∃ (g : List (List (Fin h))) (s : Fin m → Finset (Fin h)),
      g.length = 5 ∧ (g.map List.length).sum ≤ h ∧ Function.Injective s ∧
      (∀ i, (s i).card = 5) ∧ (∀ i (a : Fin h → Bool), support a ⊆ s i →
        (mask g a = true ↔ support a = s i)) := by
  have ha : Fintype.card (Fin 5 × Fin (h/5)) ≤ Fintype.card (Fin h) := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using Nat.mul_div_le h 5
  have hb : Fintype.card (Fin m) ≤ Fintype.card (Fin 5 → Fin (h/5)) := by
    simpa only [Fintype.card_fun, Fintype.card_fin] using hm
  obtain ⟨pos⟩ := Function.Embedding.nonempty_of_card_le ha
  obtain ⟨choice⟩ := Function.Embedding.nonempty_of_card_le hb
  let row := fun j : Fin 5 => List.ofFn (fun k : Fin (h/5) => pos (j,k))
  let g := List.ofFn row
  let pick := fun (i : Fin m) (j : Fin 5) => pos (j, choice i j)
  let s := fun i : Fin m => Finset.univ.image (pick i)
  have pick_mem (i : Fin m) (j : Fin 5) : pick i j ∈ s i :=
    Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  have only_pick (i : Fin m) (j : Fin 5) (k : Fin (h/5))
      (hmk : pos (j,k) ∈ s i) : choice i j = k := by
    obtain ⟨l, _, hl⟩ := Finset.mem_image.mp hmk
    obtain ⟨rfl, e⟩ := Prod.mk.inj (pos.injective hl)
    exact e
  refine ⟨g, s, List.length_ofFn, ?_, ?_, ?_, ?_⟩
  · simpa only [g, row, List.map_ofFn, Function.comp_def, List.length_ofFn,
      List.ofFn_const, List.sum_replicate_nat] using Nat.mul_div_le h 5
  · intro i j heq
    apply choice.injective
    funext l
    apply only_pick
    rw [heq]
    exact pick_mem j l
  · intro i
    have pinj : Function.Injective (pick i) := by
      intro j k e
      exact (Prod.mk.inj (pos.injective e)).1
    rw [show s i = Finset.univ.image (pick i) from rfl,
      Finset.card_image_of_injective _ pinj, Finset.card_univ, Fintype.card_fin]
  · intro i a hsub
    change g.all (fun l => l.any a) = true ↔ support a = s i
    rw [List.all_eq_true]
    constructor
    · intro hall
      apply Finset.Subset.antisymm hsub
      intro p hp
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨q, hq, haq⟩ := List.any_eq_true.mp (hall (row j)
        (List.mem_ofFn.mpr ⟨j, rfl⟩))
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hq
      have hk : pos (j,k) ∈ support a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, haq⟩
      change pos (j, choice i j) ∈ support a
      rw [only_pick i j k (hsub hk)]
      exact hk
    · intro heq l hl
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
      have hp : pick i j ∈ support a := heq.symm ▸ pick_mem i j
      exact List.any_eq_true.mpr ⟨pick i j, List.mem_ofFn.mpr ⟨choice i j, rfl⟩,
        (Finset.mem_filter.mp hp).2⟩

end NandCube

namespace NandCube

lemma evalSupport {h : ℕ} (s : Finset (Fin h)) : ∃ a : Fin h → Bool, support a = s := by
  refine ⟨fun i => decide (i ∈ s), ?_⟩
  ext i
  simp [support]

lemma cardStdControls {h : ℕ} (hh : 5 ≤ h) : (std h).card = 5 := by
  let e : Fin 5 ↪ Fin h :=
    ⟨fun j => ⟨h - 5 + j.val, by omega⟩, by
      intro i j he
      have hv : h - 5 + i.val = h - 5 + j.val := congrArg Fin.val he
      exact Fin.ext (Nat.add_left_cancel hv)⟩
  have he : std h = Finset.univ.map e := by
    ext i
    simp only [std, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hi
      refine ⟨⟨i.val + 5 - h, by omega⟩, Fin.ext ?_⟩
      change h - 5 + (i.val + 5 - h) = i.val
      omega
    · rintro ⟨j, rfl⟩
      change h ≤ h - 5 + j.val + 5
      omega
  rw [he, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Pulling a high-bit assignment back along the permutation moves
the standard set of five controls onto the selected positions. -/
lemma permSupport {h : ℕ} (hh : 5 ≤ h) (s : Finset (Fin h)) (hs : s.card = 5) :
    ∃ σ : Equiv.Perm (Fin h), ∀ a : Fin h → Bool,
      (support (a ∘ σ) = s ↔ support a = std h) ∧
      (support a ⊆ std h → support (a ∘ σ) ⊆ s) := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq s (std h)
    (hs.trans (cardStdControls hh).symm)
  refine ⟨σ, fun a => ?_⟩
  have hm : (support (a ∘ σ)).map σ.toEmbedding = support a := by
    ext i
    rw [Finset.mem_map_equiv]
    simp [support]
  rw [← hσ, ← hm, Finset.map_inj, Finset.map_subset_map]
  exact ⟨Iff.rfl, id⟩

end NandCube

namespace NandCube

lemma addrSnoc (l : List Bool) (b : Bool) :
    num (l ++ [b]) = 2 * num l + cond b 1 0 := by
  simp [num]

lemma numAdd (l k : List Bool) : num (l ++ k) = num l * 2^k.length + num k := by
  induction k using List.reverseRecOn with
  | nil => simp [num]
  | append_singleton k b ih =>
    rw [← List.append_assoc, addrSnoc, addrSnoc, ih]
    simp only [List.length_append, List.length_cons, List.length_nil, pow_succ]
    ring

lemma numLt (l : List Bool) : num l < 2^l.length := by
  induction l using List.reverseRecOn with
  | nil => decide
  | append_singleton l b ih =>
    rw [addrSnoc]
    simp only [List.length_append, List.length_cons, List.length_nil, pow_succ]
    cases b <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega

lemma addrHead {n : ℕ} (a : Fin (n+1) → Bool) :
    num (List.ofFn a) =
      (cond (a 0) 1 0) * 2^n + num (List.ofFn (fun i : Fin n => a i.succ)) := by
  rw [List.ofFn_succ]
  have h := numAdd [a 0] (List.ofFn (fun i : Fin n => a i.succ))
  rw [List.length_ofFn] at h
  have hc : num [a 0] = cond (a 0) 1 0 := by simp [num]
  rw [hc] at h
  exact h

lemma addrLt {n : ℕ} (a : Fin n → Bool) : num (List.ofFn a) < 2^n := by
  simpa only [List.length_ofFn] using numLt (List.ofFn a)

lemma addrInj {n : ℕ} : Function.Injective (fun a : Fin n → Bool => num (List.ofFn a)) := by
  induction n with
  | zero =>
    intro a b _
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    intro a b he
    change num (List.ofFn a) = num (List.ofFn b) at he
    rw [addrHead, addrHead b] at he
    have ha := addrLt (fun i : Fin n => a i.succ)
    have hb := addrLt (fun i : Fin n => b i.succ)
    have h0 : a 0 = b 0 := by
      cases hi : a 0 <;> cases hj : b 0 <;> simp [hi, hj] at he ⊢ <;> omega
    rw [h0] at he
    have ht : (fun i : Fin n => a i.succ) = (fun i : Fin n => b i.succ) :=
      ih (Nat.add_left_cancel he)
    funext i
    cases i using Fin.cases with
    | zero => exact h0
    | succ i => exact congrFun ht i

def addrKey {n : ℕ} (a : Fin n → Bool) : Fin (2^n) := ⟨_, addrLt a⟩

lemma addrBij (n : ℕ) : Function.Bijective (@addrKey n) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun a b h => addrInj (congrArg Fin.val h), ?_⟩
  simp

lemma tbl {n : ℕ} (F : (Fin n → Bool) → Bool) :
    ∃ t : List Bool, t.length = 2^n ∧ ∀ a : Fin n → Bool, bit t (List.ofFn a) = F a := by
  let e := Equiv.ofBijective (@addrKey n) (addrBij n)
  refine ⟨List.ofFn (fun i => F (e.symm i)), List.length_ofFn, ?_⟩
  intro a
  unfold bit
  rw [List.getElem?_ofFn, dif_pos (addrLt a)]
  change F (e.symm (e a)) = F a
  rw [Equiv.symm_apply_apply]

lemma diffTbl {r : ℕ} {x y : List Bool} (hx : x.length = 2^r) (hy : y.length = 2^r)
    (hne : x ≠ y) : ∃ a : Fin r → Bool, bit x (List.ofFn a) ≠ bit y (List.ofFn a) := by
  by_contra! h
  apply hne
  apply List.ext_getElem (hx.trans hy.symm)
  intro i hi hj
  obtain ⟨a, ha⟩ := (addrBij r).surjective ⟨i, by omega⟩
  have e : num (List.ofFn a) = i := congrArg Fin.val ha
  have hh := h a
  unfold bit at hh
  rw [e, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] at hh
  exact hh

lemma stdNum {h : ℕ} (hh : 5 ≤ h) (a : Fin h → Bool) :
    (support a = std h ↔ num (List.ofFn a) = 31) ∧
    (num (List.ofFn a) < 32 → support a ⊆ std h) := by
  induction h, hh using Nat.le_induction with
  | base =>
    have hu : ∀ i : Fin 5, i ∈ std 5 := by
      intro i
      simp [std]
    have hn : num (List.ofFn (fun _ : Fin 5 => true)) = 31 := by decide
    refine ⟨⟨?_, ?_⟩, fun _ i _ => hu i⟩
    · intro he
      have ha : a = fun _ => true := by
        funext i
        have hi := hu i
        rw [← he] at hi
        simpa [support] using hi
      rw [ha, hn]
    · intro he
      have ha : a = fun _ => true := addrInj (he.trans hn.symm)
      ext i
      rw [ha]
      exact iff_of_true (by simp [support]) (hu i)
  | succ n hn ih =>
    let t : Fin n → Bool := fun i => a i.succ
    have ms (i : Fin n) : i.succ ∈ std (n+1) ↔ i ∈ std n := by
      simp only [std, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]
      omega
    have mt (i : Fin n) : i.succ ∈ support a ↔ i ∈ support t := by simp [support, t]
    have h0 : (0 : Fin (n+1)) ∉ std (n+1) := by
      simp only [std, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero]
      omega
    have hp : 32 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (show (2 : ℕ) > 0 by decide) hn
    have hz : num (List.ofFn a) < 32 → a 0 = false ∧
        num (List.ofFn a) = num (List.ofFn t) := by
      rw [addrHead]
      cases ha : a 0 <;> simp [t]
      omega
    obtain ⟨iffn, subn⟩ := ih t
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro he
      have ha : a 0 = false := by
        rw [← he] at h0
        simpa [support] using h0
      have ht : support t = std n := by
        ext i
        rw [← mt, he, ms]
      rw [addrHead, ha]
      simpa only [Bool.cond_false, zero_mul, zero_add] using iffn.mp ht
    · intro he
      obtain ⟨ha, heq⟩ := hz (by omega)
      have ht := iffn.mpr (heq.symm.trans he)
      ext i
      cases i using Fin.cases with
      | zero => simp [h0, support, ha]
      | succ i => rw [mt, ms, ht]
    · intro he i hi
      obtain ⟨ha, heq⟩ := hz he
      cases i using Fin.cases with
      | zero => simp [support, ha] at hi
      | succ i =>
        rw [ms]
        exact subn (by omega) ((mt i).mp hi)

end NandCube

namespace NandCube

lemma padPair {h r : ℕ} (hh : 5 ≤ h) {x y : List Bool} (hx : x.length = 2^r)
    (hy : y.length = 2^r) (F G : (Fin (h+r) → Bool) → Bool)
    (hc : ∀ a : Fin h → Bool, ∀ b : Fin r → Bool,
      (support a = std h → F (Fin.append a b) = bit x (List.ofFn b) ∧
        G (Fin.append a b) = bit y (List.ofFn b)) ∧
      (support a ≠ std h → F (Fin.append a b) = G (Fin.append a b) ∧
        (support a ⊆ std h → F (Fin.append a b) = false))) :
    let p := List.replicate (31 * 2^r) false
    ∃ t : List Bool, (p ++ x ++ t).length = 2^(h+r) ∧
      (∀ u : Fin (h+r) → Bool, bit (p ++ x ++ t) (List.ofFn u) = F u) ∧
      (∀ u : Fin (h+r) → Bool, bit (p ++ y ++ t) (List.ofFn u) = G u) := by
  intro p
  obtain ⟨w, hw, hwf⟩ := tbl F
  let t := w.drop (32 * 2^r)
  have pl : p.length = 31 * 2^r := List.length_replicate
  have zl {z : List Bool} (hz : z.length = 2^r) : (p ++ z).length = 32 * 2^r := by
    rw [List.length_append, pl, hz]
    omega
  have cap : 32 * 2^r ≤ 2^(h+r) := by
    rw [pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (show (2 : ℕ) > 0 by decide) hh)
  refine ⟨t, ?_, ?_⟩
  · rw [List.length_append, zl hx]
    unfold t
    rw [List.length_drop, hw, Nat.add_sub_of_le cap]
  · suffices ∀ u : Fin (h+r) → Bool, bit (p ++ x ++ t) (List.ofFn u) = F u ∧
        bit (p ++ y ++ t) (List.ofFn u) = G u from ⟨fun u => (this u).1, fun u => (this u).2⟩
    intro u
    let a : Fin h → Bool := fun i => u (Fin.castAdd r i)
    let b : Fin r → Bool := fun i => u (Fin.natAdd h i)
    have hu : Fin.append a b = u := Fin.append_castAdd_natAdd
    have hc' := hc a b
    rw [hu] at hc'
    have key : num (List.ofFn u) = num (List.ofFn a) * 2^r + num (List.ofFn b) := by
      rw [List.ofFn_add, numAdd, List.length_ofFn]
      rfl
    have hb := addrLt b
    obtain ⟨hs, hsub⟩ := stdNum hh a
    rcases lt_trichotomy (num (List.ofFn a)) 31 with lo | mid | hi
    · obtain ⟨eq, hfalse⟩ := hc'.2 (fun he => lo.ne (hs.mp he))
      have hf := hfalse (hsub (by omega))
      have hmul := Nat.mul_le_mul_right (2^r) (show num (List.ofFn a) ≤ 30 by omega)
      have lb : num (List.ofFn u) < 31 * 2^r := by omega
      have readPad (z : List Bool) : bit (p ++ z ++ t) (List.ofFn u) = false := by
        have hzl : num (List.ofFn u) < (p ++ z).length := by rw [List.length_append]; omega
        have hp : num (List.ofFn u) < p.length := by omega
        unfold bit
        rw [List.getElem?_append_left hzl, List.getElem?_append_left hp]
        unfold p
        rw [List.getElem?_replicate, if_pos lb]
        rfl
      rw [readPad, readPad, ← eq, hf]
      exact ⟨rfl, rfl⟩
    · obtain ⟨fx, gy⟩ := hc'.1 (hs.mpr mid)
      rw [mid] at key
      have readBlock (z : List Bool) (hz : z.length = 2^r) :
          bit (p ++ z ++ t) (List.ofFn u) = bit z (List.ofFn b) := by
        have hzl : num (List.ofFn u) < (p ++ z).length := by rw [zl hz]; omega
        have hp : p.length ≤ num (List.ofFn u) := by omega
        unfold bit
        rw [List.getElem?_append_left hzl, List.getElem?_append_right hp, key, pl,
          Nat.add_sub_cancel_left]
      exact ⟨(readBlock x hx).trans fx.symm, (readBlock y hy).trans gy.symm⟩
    · have eq := (hc'.2 (fun he => hi.ne (hs.mp he).symm)).1
      have hmul := Nat.mul_le_mul_right (2^r) (show 32 ≤ num (List.ofFn a) by omega)
      have lb : 32 * 2^r ≤ num (List.ofFn u) := by omega
      have readTail (z : List Bool) (hz : z.length = 2^r) :
          bit (p ++ z ++ t) (List.ofFn u) = F u := by
        have hzl : (p ++ z).length ≤ num (List.ofFn u) := by rw [zl hz]; exact lb
        rw [← hwf u]
        unfold bit t
        rw [List.getElem?_append_right hzl, List.getElem?_drop, zl hz, Nat.add_sub_of_le lb]
      exact ⟨readTail x hx, (readTail y hy).trans eq⟩

end NandCube

namespace NandCube

def edited {h r m : ℕ} (g : List (List (Fin h))) (s : Fin m → Finset (Fin h))
    (x y : List Bool) (A : Finset (Fin m)) (u : Fin (h+r) → Bool) : Bool :=
  if support (u ∘ Fin.castAdd r) ∈ A.image s
  then bit y (List.ofFn (u ∘ Fin.natAdd h))
  else bit x (List.ofFn (u ∘ Fin.natAdd h)) && mask g (u ∘ Fin.castAdd r)

lemma editVal {h r m : ℕ} {g : List (List (Fin h))} {s : Fin m → Finset (Fin h)}
    {x y : List Bool} (A : Finset (Fin m)) (a : Fin h → Bool) (b : Fin r → Bool) :
    edited g s x y A (Fin.append a b) =
      if support a ∈ A.image s then bit y (List.ofFn b)
      else bit x (List.ofFn b) && mask g a := by
  have ha : Fin.append a b ∘ Fin.castAdd r = a := by funext i; exact Fin.append_left _ _ _
  have hb : Fin.append a b ∘ Fin.natAdd h = b := by funext i; exact Fin.append_right _ _ _
  unfold edited
  rw [ha,hb]

lemma editSel {h r m : ℕ} {g : List (List (Fin h))} {s : Fin m → Finset (Fin h)}
    {x y : List Bool} (hinj : Function.Injective s)
    (hon : ∀ i (a : Fin h → Bool), support a ⊆ s i → (mask g a = true ↔ support a = s i))
    (A : Finset (Fin m)) (i : Fin m) (a : Fin h → Bool) (b : Fin r → Bool)
    (ha : support a = s i) :
    edited g s x y A (Fin.append a b) =
      if i ∈ A then bit y (List.ofFn b) else bit x (List.ofFn b) := by
  rw [editVal, (hon i a ha.subset).mpr ha, ha]
  simp [Finset.mem_image, hinj.eq_iff]

lemma editInject {h r m : ℕ} {g : List (List (Fin h))} {s : Fin m → Finset (Fin h)}
    {x y : List Bool} (hinj : Function.Injective s)
    (hon : ∀ i (a : Fin h → Bool), support a ⊆ s i → (mask g a = true ↔ support a = s i))
    (hx : x.length = 2^r) (hy : y.length = 2^r) (hne : x ≠ y) :
    Function.Injective (edited (r := r) g s x y) := by
  intro A B he
  obtain ⟨b,hb⟩ := diffTbl hx hy hne
  ext i
  obtain ⟨a,ha⟩ := evalSupport (s i)
  have e := congrFun he (Fin.append a b)
  rw [editSel hinj hon A i a b ha,editSel hinj hon B i a b ha] at e
  by_cases ai : i ∈ A <;> by_cases bi : i ∈ B <;> simp [ai, bi, hb, Ne.symm hb] at e ⊢

lemma editAway {h r m : ℕ} {g : List (List (Fin h))} {s : Fin m → Finset (Fin h)}
    {x y : List Bool} (hs : ∀ i, (s i).card = 5)
    (hon : ∀ i (a : Fin h → Bool), support a ⊆ s i → (mask g a = true ↔ support a = s i))
    (A : Finset (Fin m)) (i : Fin m) (a : Fin h → Bool) (b : Fin r → Bool)
    (ha : support a ≠ s i) :
    edited g s x y A (Fin.append a b) = edited g s x y (insert i A) (Fin.append a b) ∧
    (support a ⊆ s i → edited g s x y A (Fin.append a b) = false) := by
  rw [editVal, editVal, Finset.image_insert]
  simp only [Finset.mem_insert, ha, false_or, true_and]
  intro sub
  have no : support a ∉ A.image s := by
    intro mem
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp mem
    exact ha (Finset.eq_of_subset_of_card_le sub (by rw [← hj,hs,hs]))
  have off : mask g a ≠ true := fun he => ha ((hon i a sub).mp he)
  simp [no, Bool.eq_false_iff.mpr off]

end NandCube

namespace NandCube

lemma editEdge {h r m : ℕ} {g : List (List (Fin h))} {s : Fin m → Finset (Fin h)}
    {x y : List Bool} (hn : 1000000 ≤ h+r) (hh : 5 ≤ h)
    (hx : x.length = 2^r) (hy : y.length = 2^r) (hinj : Function.Injective s)
    (hs : ∀ i, (s i).card = 5)
    (hon : ∀ i (a : Fin h → Bool), support a ⊆ s i → (mask g a = true ↔ support a = s i))
    (A : Finset (Fin m)) (i : Fin m) (hi : i ∉ A) :
    let p := List.replicate (31 * 2^r) false
    let ok := Fits (h+r) ((h+r+1)^4)
    let e := edited (r := r) g s x y
    ∃ t : List Bool, (p ++ x ++ t).length = 2^(h+r) ∧
      (Small (e A) ↔ ok (p ++ x ++ t)) ∧ (Small (e (insert i A)) ↔ ok (p ++ y ++ t)) := by
  intro p ok e
  obtain ⟨σ, mapS⟩ := permSupport hh (s i) (hs i)
  let F := fun (B : Finset (Fin m)) (u : Fin (h+r) → Bool) => e B (u ∘ shuf (r := r) σ)
  obtain ⟨t, length, left, right⟩ := padPair hh hx hy (F A) (F (insert i A)) (by
    intro a b
    dsimp only [F, e]
    rw [shufAppend]
    constructor
    · intro he
      have ha := (mapS a).1.mpr he
      rw [editSel hinj hon A i _ _ ha, editSel hinj hon (insert i A) i _ _ ha]
      simp [hi]
    · intro ne
      have ha := fun q => ne ((mapS a).1.mp q)
      obtain ⟨same, off⟩ := editAway (x := x) (y := y) hs hon A i _ b ha
      exact ⟨same, fun sub => off ((mapS a).2 sub)⟩)
  refine ⟨t, length, ?_, ?_⟩
  · exact (smallShuf hn (e A) σ).trans (fits_small hn _ _ left).symm
  · exact (smallShuf hn (e (insert i A)) σ).trans (fits_small hn _ _ right).symm

lemma constructCube {h r : ℕ} (hn : 1000000 ≤ h+r) (hr : r ≤ h)
    (x y : List Bool) (hx : x.length = 2^r) (hy : y.length = 2^r) (hne : x ≠ y)
    (easy : Fits r ((r+1)*(h+r)^3) x) :
    let b := (h+r+1)^4
    let ok := Fits (h+r) b
    let p := List.replicate (31 * 2^r) false
    ∃ cube : Finset (Fin (2*b+1)) → List Bool,
      (∀ A B, A ≠ B → ∃ a : List Bool, a.length = h+r ∧ bit (cube A) a ≠ bit (cube B) a) ∧
      ok (cube ∅) ∧
      ∀ A i, i ∉ A → ∃ t : List Bool, (p ++ x ++ t).length = 2^(h+r) ∧
        (ok (cube A) ↔ ok (p ++ x ++ t)) ∧
        (ok (cube (insert i A)) ↔ ok (p ++ y ++ t)) := by
  intro b ok p
  have hh : 5 ≤ h := by omega
  obtain ⟨g,s,hg,total,inj,card,onSel⟩ := selectors hh (packCount hn hr)
  let e := edited (r := r) g s x y
  choose cube _ realizes using (fun A => tbl (e A))
  have okEq (A) : ok (cube A) ↔ Small (e A) := fits_small hn _ _ (realizes A)
  refine ⟨cube, ?_, (okEq ∅).mpr ?_, ?_⟩
  · intro A B ne
    by_contra same
    apply ne
    apply editInject inj onSel hx hy hne
    funext a
    exact (realizes A a).symm.trans ((not_ne_iff.mp
      (fun h => same ⟨List.ofFn a, List.length_ofFn, h⟩)).trans (realizes B a))
  · have hempty : e ∅ = (fun a : Fin (h+r) → Bool =>
        bit x (List.ofFn (a ∘ Fin.natAdd h)) && mask g (a ∘ Fin.castAdd r)) := by
      funext a
      simp [e, edited]
    rw [hempty]
    exact liftG hn easy g hg total
  · intro A i hi
    obtain ⟨t,len,left,right⟩ := editEdge hn hh hx hy inj card onSel A i hi
    exact ⟨t,len,(okEq A).trans left,(okEq _).trans right⟩

end NandCube

/-! ## Isolation in an exact ordered recognizer -/

namespace NandCube

/-- Padded option-valued words distinguish codes of different lengths. -/
lemma no_code_cube (b : ℕ) (c : Finset (Fin (2*b+1)) → List Bool)
    (bound : ∀ A, (c A).length ≤ b) (inj : Function.Injective c) : False := by
  let key := fun (A : Finset (Fin (2*b+1))) (j : Fin b) => (c A)[j.val]?
  have unique : Function.Injective key := by
    intro A B h
    apply inj
    apply List.ext_getElem?
    intro j
    by_cases hj : j < b
    · exact congrFun h ⟨j,hj⟩
    · rw [List.getElem?_eq_none (le_trans (bound A) (Nat.le_of_not_gt hj)),
          List.getElem?_eq_none (le_trans (bound B) (Nat.le_of_not_gt hj))]
  have hc := Fintype.card_le_of_injective key unique
  simp only [Fintype.card_finset, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_option, Fintype.card_bool] at hc
  change (2:ℕ)^(2*b+1) ≤ 3^b at hc
  have sm : (3:ℕ)^b ≤ (2^2)^b := Nat.pow_le_pow_left (by decide) b
  rw [pow_succ, pow_mul] at hc
  have hp : 0 < ((2:ℕ)^2)^b := by positivity
  omega

/-- Closure under a single edit suffices for arbitrary subsets. -/
lemma propagate {m : ℕ} (cube : Finset (Fin m) → List Bool) (ok : List Bool → Prop)
    (base : ok (cube ∅))
    (edge : ∀ A i, i ∉ A → (ok (cube A) ↔ ok (cube (insert i A)))) :
    ∀ A, ok (cube A) := by
  intro A
  induction A using Finset.induction_on with
  | empty => exact base
  | @insert i A hi ih => exact (edge A i hi).mp ih

def CorrectAt {α : Type} (n : ℕ) (start : α) (step : α → Bool → α) (out : α → Bool) : Prop :=
  ∀ t : List Bool, t.length = 2^n → (out (t.foldl step start) = true ↔ Fits n ((n+1)^4) t)

def stateAfter {α : Type} (start : α) (step : α → Bool → α) (r : ℕ) (x : List Bool) : α :=
  (List.replicate (31 * 2^r) false ++ x).foldl step start

/-- At just one width, no time, space, uniformity or computability assumptions are needed. -/
theorem isolation {α : Type} {n r : ℕ} (hn : 1000000 ≤ n) (hr : r+r ≤ n)
    (start : α) (step : α → Bool → α) (out : α → Bool)
    (correct : CorrectAt n start step out)
    {x y : List Bool} (hx : x.length = 2^r) (hy : y.length = 2^r)
    (easy : Fits r ((r+1)*n^3) x)
    (eq : stateAfter start step r x = stateAfter start step r y) : x = y := by
  by_contra ne
  obtain ⟨h,rfl⟩ : ∃ h : ℕ, n = h+r := ⟨n-r,by omega⟩
  obtain ⟨cube, distinct, base, edges⟩ :=
    constructCube hn (by omega) x y hx hy ne easy
  let p := List.replicate (31 * 2^r) false
  let b := (h+r+1)^4
  have allFit : ∀ A, Fits (h+r) b (cube A) := by
    refine propagate cube _ base ?_
    intro A i hi
    obtain ⟨t,len,left,right⟩ := edges A i hi
    change (p ++ x ++ t).length = 2^(h+r) at len
    have len' : (p ++ y ++ t).length = 2^(h+r) := by
      simp only [List.length_append, hx] at len
      simpa only [List.length_append, hy] using len
    have e : (p ++ x ++ t).foldl step start = (p ++ y ++ t).foldl step start := by
      conv_lhs => rw [List.foldl_append]
      conv_rhs => rw [List.foldl_append]
      exact congrArg (fun s => t.foldl step s) eq
    refine left.trans ((correct _ len).symm.trans ?_)
    rw [e, correct _ len']
    exact right.symm
  unfold Fits at allFit
  choose c small realizes using allFit
  refine no_code_cube b c small ?_
  intro A B he
  by_contra diff
  obtain ⟨a, ha, different⟩ := distinct A B diff
  apply different
  have e := realizes A a ha
  rw [he] at e
  exact e.symm.trans (realizes B a ha)

end NandCube

/-! ## Boolean partners via the Chevalley-Warning theorem -/

namespace NandFiber

open MvPolynomial

/-- Each nonempty fibre of the polynomial state map has at least p points
when the sum of the coordinate degrees is below the number of variables. -/
lemma partner {p m : ℕ} [Fact p.Prime] (qs : List (MvPolynomial (Fin m) (ZMod p)))
    (x : Fin m → ZMod p) (h : (qs.map MvPolynomial.totalDegree).sum < m) :
    ∃ y : Fin m → ZMod p, y ≠ x ∧ ∀ q ∈ qs, MvPolynomial.eval y q = MvPolynomial.eval x q := by
  let f := fun i : Fin qs.length => qs[i.val] - C (eval x qs[i.val])
  have deg : (∑ i, (f i).totalDegree) < Fintype.card (Fin m) := by
    calc
      _ ≤ ∑ i : Fin qs.length, qs[i.val].totalDegree :=
        Finset.sum_le_sum fun i _ => totalDegree_sub_C_le _ _
      _ = (qs.map totalDegree).sum := by rw [← List.sum_ofFn, List.ofFn_getElem_eq_map]
      _ < _ := by rwa [Fintype.card_fin]
  let sx : {z : Fin m → ZMod p // ∀ i, eval z (f i) = 0} := ⟨x, by simp [f]⟩
  have pos := Fintype.card_pos_iff.mpr (Nonempty.intro sx)
  have dvd : p ∣ Fintype.card {z : Fin m → ZMod p // ∀ i, eval z (f i) = 0} := by
    convert! char_dvd_card_solutions_of_fintype_sum_lt p deg using 2
  obtain ⟨sy, ne⟩ := Fintype.exists_ne_of_one_lt_card
    ((Fact.out : p.Prime).one_lt.trans_le (Nat.le_of_dvd pos dvd)) sx
  refine ⟨sy.val, fun e => ne (Subtype.ext e), List.forall_mem_iff_get.mpr ?_⟩
  intro i
  simpa only [f, map_sub, eval_C, sub_eq_zero, List.get_eq_getElem] using sy.property i

lemma degBound {p m d k : ℕ} [Fact p.Prime] (f : Fin k → MvPolynomial (Fin m) (ZMod p))
    (hf : ∀ i, (f i).totalDegree ≤ d) (q : MvPolynomial (Fin k) (ZMod p)) :
    (bind₁ f q).totalDegree ≤ q.totalDegree * d := by
  conv_lhs => rw [q.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro t ht
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (Nat.mul_le_mul_right d (le_totalDegree ht))
  rw [Finsupp.sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hf i))

lemma evalBound {p m k : ℕ} [Fact p.Prime] (f : Fin k → MvPolynomial (Fin m) (ZMod p))
    (z : Fin m → ZMod p) (q : MvPolynomial (Fin k) (ZMod p)) :
    eval z (bind₁ f q) = eval (fun i => eval z (f i)) q :=
  eval₂Hom_bind₁ (RingHom.id _) z f q

/-- Boolean fibres. A nonzero field input flips the corresponding bit,
so only the zero vector maps to the starting point. -/
lemma boolPartner {p m : ℕ} [Fact p.Prime] (qs : List (MvPolynomial (Fin m) (ZMod p)))
    (x : Fin m → Bool) (h : (qs.map MvPolynomial.totalDegree).sum * (p - 1) < m) :
    ∃ y : Fin m → Bool, y ≠ x ∧ ∀ q ∈ qs,
      MvPolynomial.eval (fun i => cond (y i) (1 : ZMod p) 0) q =
      MvPolynomial.eval (fun i => cond (x i) (1 : ZMod p) 0) q := by
  let f : Fin m → MvPolynomial (Fin m) (ZMod p) := fun i =>
    cond (x i) (1 - X i ^ (p - 1)) (X i ^ (p - 1))
  have hf (i : Fin m) : (f i).totalDegree ≤ p - 1 := by
    dsimp only [f]
    cases x i
    · exact (totalDegree_X_pow ..).le
    · exact (totalDegree_sub 1 (X i ^ (p - 1) : MvPolynomial (Fin m) (ZMod p))).trans
        (by simp [totalDegree_X_pow])
  have hd (l : List (MvPolynomial (Fin m) (ZMod p))) :
      ((l.map (bind₁ f)).map totalDegree).sum ≤ (l.map totalDegree).sum * (p - 1) := by
    induction l with
    | nil => simp
    | cons q l ih =>
      simp only [List.map_cons, List.sum_cons, Nat.add_mul]
      exact Nat.add_le_add (degBound f hf q) ih
  obtain ⟨z, hz, eqs⟩ := partner (qs.map (bind₁ f)) 0 ((hd qs).trans_lt h)
  let y := fun i => if z i = 0 then x i else !(x i)
  have he (i : Fin m) : eval z (f i) = cond (y i) (1 : ZMod p) 0 := by
    by_cases hi : z i = 0 <;> cases hx : x i <;>
      simp only [f, y, hx, cond_true, cond_false, map_sub, map_pow, map_one,
        eval_X, ZMod.pow_card_sub_one] <;> simp [hi]
  have ho (i : Fin m) : eval (0 : Fin m → ZMod p) (f i) = cond (x i) (1 : ZMod p) 0 := by
    cases hx : x i <;>
      simp only [f, hx, cond_true, cond_false, map_sub, map_pow, map_one, eval_X,
        ZMod.pow_card_sub_one] <;> simp
  refine ⟨y, ?_, ?_⟩
  · intro hxy
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
    change z i ≠ 0 at hi
    have := congrFun hxy i
    simp [y, hi] at this
  · intro q hq
    have eq := eqs (bind₁ f q) (List.mem_map_of_mem hq)
    rw [evalBound, evalBound] at eq
    simpa only [he, ho] using eq

end NandFiber

namespace NandFiber

/-- A Boolean decision tree on the free input coordinates. -/
inductive Feature (m : ℕ) where
  | leaf (b : Bool)
  | fork (i : Fin m) (l r : Feature m)

def Feature.run {m : ℕ} (T : Feature m) (a : Fin m → Bool) : Bool :=
  match T with
  | .leaf b => b
  | .fork i l r => cond (a i) (r.run a) (l.run a)

def Feature.depth {m : ℕ} (T : Feature m) : ℕ :=
  match T with
  | .leaf _ => 0
  | .fork _ l r => max l.depth r.depth + 1

open MvPolynomial

/-- A decision tree admits an exact polynomial of degree at most its depth. -/
lemma treeRep {p m : ℕ} [Fact p.Prime] (T : Feature m) :
    ∃ f : MvPolynomial (Fin m) (ZMod p), f.totalDegree ≤ T.depth ∧
      ∀ x : Fin m → Bool, MvPolynomial.eval (fun i => cond (x i) (1 : ZMod p) 0) f =
        cond (T.run x) (1 : ZMod p) 0 := by
  induction T with
  | leaf b =>
    refine ⟨C (cond b (1 : ZMod p) 0), ?_, ?_⟩
    · simp [Feature.depth]
    intro x
    simp [Feature.run]
  | fork i l r ihl ihr =>
    obtain ⟨f, hf, he⟩ := ihl
    obtain ⟨g, hg, he'⟩ := ihr
    refine ⟨f + X i * (g - f), ?_, ?_⟩
    · have ha := totalDegree_add f (X i * (g - f))
      have hm := totalDegree_mul (X i) (g - f)
      rw [totalDegree_X] at hm
      have hs := totalDegree_sub g f
      rw [Feature.depth]
      omega
    intro x
    rw [map_add, map_mul, eval_X, map_sub, he x, he' x, Feature.run]
    cases x i <;> simp

end NandFiber

/-! ## Adaptive polynomial queries over decision trees -/

namespace NandFiber

open MvPolynomial

/-- After each answer the entire remaining computation may change. -/
inductive Protocol (p k : ℕ) (α : Type) where
  | stop (value : α)
  | ask (q : MvPolynomial (Fin k) (ZMod p)) (next : ZMod p → Protocol p k α)

namespace Protocol

variable {p k : ℕ} {α : Type}

noncomputable def run (T : Protocol p k α) (x : Fin k → ZMod p) : α :=
  match T with
  | stop value => value
  | ask q next => (next (eval x q)).run x

noncomputable def path (T : Protocol p k α) (x : Fin k → ZMod p) : List (MvPolynomial (Fin k) (ZMod p)) :=
  match T with
  | stop _ => []
  | ask q next => q :: (next (eval x q)).path x

noncomputable def cost (T : Protocol p k α) (x : Fin k → ZMod p) : ℕ :=
  ((T.path x).map totalDegree).sum

lemma agree (T : Protocol p k α) (x y : Fin k → ZMod p)
    (same : ∀ q ∈ T.path x, eval y q = eval x q) : T.run y = T.run x := by
  induction T with
  | stop value => rfl
  | ask q next ih =>
    rw [path] at same
    have e := same q List.mem_cons_self
    rw [run, run, e]
    exact ih _ (fun g hg => same g (List.mem_cons_of_mem q hg))

end Protocol

end NandFiber

namespace NandFiber

open MvPolynomial NandCube

def featurePoint (p : ℕ) {k m : ℕ} (T : Fin k → Feature m) (x : Fin m → Bool) : Fin k → ZMod p :=
  fun i => cond ((T i).run x) 1 0

lemma degreeSum {p m k t : ℕ} [Fact p.Prime] (f : Fin k → MvPolynomial (Fin m) (ZMod p))
    (hf : ∀ i, (f i).totalDegree ≤ t) (qs : List (MvPolynomial (Fin k) (ZMod p))) :
    ((qs.map (bind₁ f)).map totalDegree).sum ≤ (qs.map totalDegree).sum * t := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.add_mul]
    exact Nat.add_le_add (degBound f hf q) ih

/-- Only the queries on the actual path through x have to be preserved. -/
theorem freeze {p m k t : ℕ} [Fact p.Prime] {α : Type}
    (T : Fin k → Feature m) (depth : ∀ i, (T i).depth ≤ t)
    (P : Protocol p k α) (x : Fin m → Bool) :
    ∃ qs : List (MvPolynomial (Fin m) (ZMod p)),
      (qs.map totalDegree).sum ≤ P.cost (featurePoint p T x) * t ∧
      ∀ y : Fin m → Bool, (∀ q ∈ qs,
        eval (fun i => cond (y i) (1 : ZMod p) 0) q =
        eval (fun i => cond (x i) (1 : ZMod p) 0) q) →
        P.run (featurePoint p T y) = P.run (featurePoint p T x) := by
  choose f deg val using (fun i => treeRep (p := p) (T i))
  have hdeg (i) := (deg i).trans (depth i)
  let qs := P.path (featurePoint p T x)
  refine ⟨qs.map (bind₁ f), degreeSum f hdeg qs, ?_⟩
  intro y he
  refine P.agree _ _ ?_
  intro q hq
  have eq := he (bind₁ f q) (List.mem_map_of_mem hq)
  rw [evalBound, evalBound] at eq
  unfold featurePoint
  simpa only [val] using eq

theorem adaptivePartner {p m k t : ℕ} [Fact p.Prime] {α : Type}
    (T : Fin k → Feature m) (depth : ∀ i, (T i).depth ≤ t)
    (P : Protocol p k α) (x : Fin m → Bool)
    (short : P.cost (featurePoint p T x) * t * (p - 1) < m) :
    ∃ y : Fin m → Bool, y ≠ x ∧ P.run (featurePoint p T y) = P.run (featurePoint p T x) := by
  obtain ⟨qs,hq,keep⟩ := freeze T depth P x
  obtain ⟨y,ne,he⟩ := boolPartner qs x ((Nat.mul_le_mul_right _ hq).trans_lt short)
  exact ⟨y,ne,keep y he⟩

/-- An exact prefix-state protocol on an injected cube must pay for its free
coordinates on a path through an easily described endpoint. -/
theorem stateLowerBound {p n r m k t : ℕ} [Fact p.Prime] {α : Type}
    (hn : 1000000 ≤ n) (hr : r+r ≤ n)
    (start : α) (step : α → Bool → α) (out : α → Bool)
    (correct : CorrectAt n start step out)
    (embed : (Fin m → Bool) → List Bool) (inj : Function.Injective embed)
    (len : ∀ x, (embed x).length = 2^r)
    (x : Fin m → Bool) (easy : Fits r ((r+1)*n^3) (embed x))
    (T : Fin k → Feature m) (depth : ∀ i, (T i).depth ≤ t)
    (P : Protocol p k α)
    (computes : ∀ z, P.run (featurePoint p T z) = stateAfter start step r (embed z)) :
    m ≤ P.cost (featurePoint p T x) * t * (p-1) := by
  by_contra! h
  obtain ⟨y,ne,e⟩ := adaptivePartner T depth P x h
  rw [computes, computes] at e
  exact ne (inj (isolation hn hr start step out correct (len x) (len y) easy e.symm).symm)

end NandFiber

/-! ## Counting partners on input faces -/

namespace NandFiber

open MvPolynomial

/-- Pin all coordinates outside I. Substitution by constants or variables
does not increase the degree, so the partner can be chosen on this slice. -/
lemma slicePartner {p m : ℕ} [Fact p.Prime] (qs : List (MvPolynomial (Fin m) (ZMod p)))
    (x : Fin m → Bool) (I : Finset (Fin m))
    (h : (qs.map MvPolynomial.totalDegree).sum * (p - 1) < I.card) :
    ∃ y : Fin m → Bool, y ≠ x ∧ (∀ i, i ∉ I → y i = x i) ∧ ∀ q ∈ qs,
      MvPolynomial.eval (fun i => cond (y i) (1 : ZMod p) 0) q =
      MvPolynomial.eval (fun i => cond (x i) (1 : ZMod p) 0) q := by
  let e : ↥I ≃ Fin I.card := Fintype.equivFinOfCardEq (Fintype.card_coe I)
  let proj := fun (a : Fin m → Bool) (i : Fin I.card) => a (e.symm i).val
  let plug := fun (a : Fin I.card → Bool) (i : Fin m) =>
    if hi : i ∈ I then a (e ⟨i,hi⟩) else x i
  have back : plug (proj x) = x := by
    funext i
    by_cases hi : i ∈ I <;> simp [proj,plug,hi]
  have forth (a) : proj (plug a) = a := by
    funext i
    simp [proj,plug,(e.symm i).property]
  let f : Fin m → MvPolynomial (Fin I.card) (ZMod p) := fun i =>
    if hi : i ∈ I then X (e ⟨i,hi⟩) else C (cond (x i) 1 0)
  have hf (i) : (f i).totalDegree ≤ 1 := by
    by_cases hi : i ∈ I <;> simp [f, hi]
  have hd (l : List (MvPolynomial (Fin m) (ZMod p))) :
      ((l.map (bind₁ f)).map totalDegree).sum ≤ (l.map totalDegree).sum := by
    induction l with
    | nil => simp
    | cons q l ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (by simpa only [Nat.mul_one] using degBound f hf q) ih
  obtain ⟨z, ne, same⟩ := boolPartner (qs.map (bind₁ f)) (proj x)
    ((Nat.mul_le_mul_right _ (hd qs)).trans_lt h)
  refine ⟨plug z, ?_, ?_, ?_⟩
  · intro hx
    exact ne ((forth z).symm.trans (congrArg proj hx))
  · intro i hi
    simp [plug,hi]
  · intro q hq
    have evalPlug (a : Fin I.card → Bool) (i : Fin m) :
        eval (fun j => cond (a j) (1 : ZMod p) 0) (f i) = cond (plug a i) (1 : ZMod p) 0 := by
      by_cases hi : i ∈ I <;> simp [f,plug,hi]
    have eq := same (bind₁ f q) (List.mem_map_of_mem hq)
    rw [evalBound, evalBound] at eq
    simpa only [evalPlug, back] using eq

end NandFiber

namespace NandFiber

/-- Each face through a member that allows more than D bits to vary contains a partner. -/
def Spacious {m : ℕ} (S : Finset (Fin m → Bool)) (D : ℕ) : Prop :=
  ∀ x ∈ S, ∀ I : Finset (Fin m), D < I.card →
    ∃ y ∈ S, y ≠ x ∧ ∀ i, i ∉ I → y i = x i

/-- Induct on the available coordinates. When there are more than D,
the partner condition supplies a coordinate that splits S into two nonempty parts. -/
lemma sizeBoundOn {m D : ℕ} (J : Finset (Fin m)) {S : Finset (Fin m → Bool)}
    (hne : S.Nonempty)
    (h : ∀ x ∈ S, ∀ I ⊆ J, D < I.card →
      ∃ y ∈ S, y ≠ x ∧ ∀ i, i ∉ I → y i = x i) :
    2^(J.card-D) ≤ S.card := by
  induction J using Finset.strongInductionOn generalizing S with
  | _ J ih =>
    by_cases small : J.card ≤ D
    · rw [Nat.sub_eq_zero_of_le small, pow_zero]
      exact Finset.card_pos.mpr hne
    obtain ⟨x,hx⟩ := hne
    obtain ⟨y,hy,ne,agree⟩ := h x hx J (Finset.Subset.refl _) (by omega)
    obtain ⟨i,diff⟩ := Function.ne_iff.mp ne
    have hi : i ∈ J := by
      by_contra outside
      exact diff (agree i outside)
    have split (p : Bool → Prop) [DecidablePred p]
        (good : (S.filter (fun z => p (z i))).Nonempty) :
        2^((J.erase i).card-D) ≤ (S.filter (fun z => p (z i))).card := by
      refine ih _ (Finset.erase_ssubset hi) good ?_
      intro z hz I sub large
      obtain ⟨mem,hit⟩ := Finset.mem_filter.mp hz
      obtain ⟨w,hw,distinct,eq⟩ := h z mem I (sub.trans (Finset.erase_subset _ _)) large
      have fix : w i = z i := eq i (fun hi' => Finset.notMem_erase i J (sub hi'))
      exact ⟨w,Finset.mem_filter.mpr ⟨hw,fix.symm ▸ hit⟩,distinct,eq⟩
    have left := split (fun b => b = x i) ⟨x,Finset.mem_filter.mpr ⟨hx,rfl⟩⟩
    have right := split (fun b => ¬ b = x i) ⟨y,Finset.mem_filter.mpr ⟨hy,diff⟩⟩
    have sum := Nat.add_le_add left right
    rw [Finset.card_filter_add_card_filter_not (s := S) (fun z => z i = x i)] at sum
    have step : J.card-D = ((J.erase i).card-D)+1 := by
      rw [Finset.card_erase_of_mem hi]
      omega
    rw [step, pow_succ, Nat.mul_two]
    exact sum

lemma sizeBound {m D : ℕ} {S : Finset (Fin m → Bool)} (hne : S.Nonempty)
    (h : Spacious S D) : 2^(m-D) ≤ S.card := by
  simpa only [Finset.card_univ, Fintype.card_fin] using
    sizeBoundOn (D := D) Finset.univ hne (fun x hx I _ large => h x hx I large)

end NandFiber

namespace NandFiber

open MvPolynomial NandCube

/-- On every face through x there are many inputs returning the same
answers to all polynomials encountered on the path through x. -/
theorem multiplicityOn {p m k t : ℕ} [Fact p.Prime] {α : Type}
    (T : Fin k → Feature m) (depth : ∀ i, (T i).depth ≤ t)
    (P : Protocol p k α) (x : Fin m → Bool) (J : Finset (Fin m)) :
    ∃ S : Finset (Fin m → Bool), x ∈ S ∧
      2^(J.card - P.cost (featurePoint p T x) * t * (p-1)) ≤ S.card ∧
      ∀ y ∈ S, (∀ i, i ∉ J → y i = x i) ∧
        P.run (featurePoint p T y) = P.run (featurePoint p T x) := by
  classical
  obtain ⟨qs, bound, keep⟩ := freeze T depth P x
  let value := fun (z : Fin m → Bool) (q : MvPolynomial (Fin m) (ZMod p)) =>
    eval (fun i => cond (z i) (1 : ZMod p) 0) q
  let S := Finset.univ.filter (fun y : Fin m → Bool =>
    (∀ i, i ∉ J → y i = x i) ∧ ∀ q ∈ qs, value y q = value x q)
  have xin : x ∈ S := by simp [S]
  refine ⟨S, xin, ?_, ?_⟩
  · apply sizeBoundOn J ⟨x,xin⟩
    intro z hz I sub large
    obtain ⟨outside,agree⟩ := (Finset.mem_filter.mp hz).2
    obtain ⟨w,ne,fix,eq⟩ := slicePartner qs z I ((Nat.mul_le_mul_right _ bound).trans_lt large)
    refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ne, fix⟩
    · exact fun i hi => (fix i (fun h => hi (sub h))).trans (outside i hi)
    · exact fun q hq => (eq q hq).trans (agree q hq)
  · intro y hy
    obtain ⟨fix,same⟩ := (Finset.mem_filter.mp hy).2
    exact ⟨fix,keep y same⟩

/-- Error lower bound for a state predictor, requiring correctness only at
one easy point. It also holds with the error set confined to any one face. -/
theorem errorBoundOn {p n r m k t : ℕ} [Fact p.Prime] {α : Type}
    (hn : 1000000 ≤ n) (hr : r+r ≤ n)
    (start : α) (step : α → Bool → α) (out : α → Bool)
    (correct : CorrectAt n start step out)
    (embed : (Fin m → Bool) → List Bool) (inj : Function.Injective embed)
    (len : ∀ x, (embed x).length = 2^r)
    (x : Fin m → Bool) (easy : Fits r ((r+1)*n^3) (embed x))
    (T : Fin k → Feature m) (depth : ∀ i, (T i).depth ≤ t)
    (P : Protocol p k α)
    (atX : P.run (featurePoint p T x) = stateAfter start step r (embed x))
    (J : Finset (Fin m)) :
    ∃ B : Finset (Fin m → Bool),
      2^(J.card - P.cost (featurePoint p T x) * t * (p-1)) - 1 ≤ B.card ∧
      ∀ y ∈ B, (∀ i, i ∉ J → y i = x i) ∧
        P.run (featurePoint p T y) ≠ stateAfter start step r (embed y) := by
  obtain ⟨S,hx,large,common⟩ := multiplicityOn T depth P x J
  refine ⟨S.erase x, ?_, ?_⟩
  · rw [Finset.card_erase_of_mem hx]
    exact Nat.sub_le_sub_right large 1
  · intro y hy
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hy
    obtain ⟨same,eq⟩ := common y mem
    refine ⟨same, ?_⟩
    intro good
    have merge := atX.symm.trans (eq.symm.trans good)
    exact ne (inj (isolation hn hr start step out correct (len x) (len y) easy merge).symm)

end NandFiber

/-! ## Encoding independent matrices outside the editable blocks -/

namespace NandCube

def guarded {h r m : ℕ} (g : List (List (Fin h))) (s : Fin m → Finset (Fin h))
    (x y : List Bool) (guard tag : List (List (Fin h)))
    (A : Finset (Fin m)) (u : Fin (h+r) → Bool) : Bool :=
  if mask guard (u ∘ Fin.castAdd r) then mask tag (u ∘ Fin.castAdd r)
  else edited (r := r) g s x y A u

end NandCube

namespace NandCube
namespace MaskProof

lemma readFalse {n : ℕ} (g : Gates) (a : Fin n → Bool) : wire g a 0 = false := by
  obtain ⟨ys, eq, _⟩ := grow g (false :: true :: List.ofFn a)
  unfold wire
  rw [eq]
  simp

/-- Append a mask without changing the existing wire numbers. -/
lemma appendMask {n : ℕ} (g : Gates) (groups : List (List (Fin n))) :
    ∃ t : Gates, t.length = 3 * (groups.length + (groups.map List.length).sum) + 1 ∧
      ∀ a : Fin n → Bool, outG (g ++ t) a = mask groups a := by
  induction groups with
  | nil =>
    refine ⟨[(0,0)], by simp, ?_⟩
    intro a
    rw [inv,readFalse]
    rfl
  | cons s ss ih =>
    obtain ⟨t, ht, he⟩ := ih
    obtain ⟨u, hu, hd⟩ := disj (g ++ t) s
    let v := [(pos n (g ++ t), pos n (g ++ t ++ u))]
    let w := pos n (g ++ t ++ u ++ v)
    refine ⟨t ++ u ++ v ++ [(w,w)], ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_nil, v,
        List.map_cons, List.sum_cons]
      omega
    intro a
    rw [← List.append_assoc, ← List.append_assoc, ← List.append_assoc]
    unfold w
    rw [inv, readLast]
    unfold v
    rw [nand, keep, readLast, he, hd, Bool.not_not]
    unfold mask
    rw [List.all_cons, Bool.and_comm (ss.all _)]

end MaskProof

open MaskProof in
/-- Keep the output of the data circuit except on the control mask, where the tag is used. -/
lemma muxG {n : ℕ} (gs : Gates) (guard tag : List (List (Fin n))) :
    ∃ gs' : Gates, gs'.length ≤ gs.length + 10*(guard.length + (guard.map List.length).sum +
      tag.length + (tag.map List.length).sum) + 10 ∧
      ∀ a : Fin n → Bool, outG gs' a = (if mask guard a then mask tag a else outG gs a) := by
  obtain ⟨t, ht, hguard⟩ := appendMask gs guard
  let c := gs ++ t
  let neg := c ++ [(pos n c, pos n c)]
  let l := neg ++ [(pos n neg, pos n gs)]
  obtain ⟨u, hu, htag⟩ := appendMask l tag
  let r := l ++ u ++ [(pos n (l ++ u), pos n c)]
  refine ⟨r ++ [(pos n r, pos n l)], ?_, ?_⟩
  · simp only [r, l, neg, c, List.length_append, List.length_cons, List.length_nil]
    omega
  intro a
  have hc : outG c a = mask guard a := hguard a
  have hgs : wire neg a (pos n gs) = outG gs a := by
    unfold neg c
    rw [List.append_assoc, keep]
  have hl : outG l a = !(!mask guard a && outG gs a) := by
    unfold l
    rw [nand, readLast, hgs]
    unfold neg
    rw [inv, readLast, hc]
  have hwire : wire (l ++ u) a (pos n c) = mask guard a := by
    unfold l neg
    rw [List.append_assoc, List.append_assoc, keep, hc]
  have hr : outG r a = !(mask tag a && mask guard a) := by
    unfold r
    rw [nand, readLast, htag, hwire]
  have hkeep : wire r a (pos n l) = outG l a := by
    unfold r
    rw [List.append_assoc, keep]
  rw [nand, readLast, hr, hkeep, hl]
  cases mask guard a <;> cases mask tag a <;> cases outG gs a <;> rfl

end NandCube

namespace NandCube

/-- Six guard inputs hide a matrix on every address with at most five high bits set.
An absent matrix entry duplicates the row literal, keeping the clause length fixed. -/
lemma tagFamily {h l : ℕ} (big : 6+l+l ≤ h) :
    ∃ (guard : List (List (Fin h))) (tag : (Fin l → Fin l → Bool) → List (List (Fin h))),
      guard.length + (guard.map List.length).sum ≤ 12 ∧
      (∀ b, (tag b).length + ((tag b).map List.length).sum ≤ l*l+2*l) ∧
      (∀ a : Fin h → Bool, (support a).card ≤ 5 → mask guard a = false) ∧
      (∀ b c, b ≠ c → ∃ a : Fin h → Bool, mask guard a = true ∧ mask (tag b) a ≠ mask (tag c) a) := by
  have ha : Fintype.card ((Fin 6 ⊕ Fin l) ⊕ Fin l) ≤ Fintype.card (Fin h) := by
    simpa only [Fintype.card_sum, Fintype.card_fin] using big
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le ha
  let ctrl := fun k : Fin 6 => e (.inl (.inl k))
  let row := fun i : Fin l => e (.inl (.inr i))
  let col := fun j : Fin l => e (.inr j)
  let g := List.ofFn fun k => [ctrl k]
  let entry := fun (b : Fin l → Fin l → Bool) i j => if b i j then col j else row i
  let clause := fun (b : Fin l → Fin l → Bool) i => row i :: List.ofFn (entry b i)
  let tags := fun b => List.ofFn (clause b)
  have guard_iff (a : Fin h → Bool) : mask g a = true ↔ ∀ k, a (ctrl k) = true := by
    rw [mask, List.all_eq_true]
    constructor
    · intro hall k
      simpa using hall [ctrl k] (List.mem_ofFn.mpr ⟨k, rfl⟩)
    · intro hall u hu
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hu
      simpa using hall k
  refine ⟨g, tags, ?_, ?_, ?_, ?_⟩
  · simp only [g, List.map_ofFn, Function.comp_def, List.length_ofFn, List.length_cons,
      List.length_nil, List.ofFn_const, List.sum_replicate_nat]
    decide
  · intro b
    simp only [tags, clause, List.map_ofFn, Function.comp_def, List.length_ofFn,
      List.length_cons, List.ofFn_const, List.sum_replicate_nat]
    exact le_of_eq (by ring)
  · intro a ha'
    apply Bool.eq_false_iff.mpr
    intro he
    have hc : Function.Injective ctrl := by
      intro i j hij
      exact Sum.inl.inj (Sum.inl.inj (e.injective hij))
    have sub : Finset.univ.image ctrl ⊆ support a := by
      intro u hu
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (guard_iff a).mp he k⟩
    have card := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ hc, Finset.card_univ, Fintype.card_fin] at card
    omega
  · intro b c ne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
    let bits : (Fin 6 ⊕ Fin l) ⊕ Fin l → Bool :=
      Sum.elim (Sum.elim (fun _ => true) (fun u => decide (u ≠ i))) (fun v => decide (v = j))
    let a := Function.extend e bits (fun _ => false)
    have ca (k) : a (ctrl k) = true := e.injective.extend_apply bits _ _
    have ra (u) : a (row u) = decide (u ≠ i) := e.injective.extend_apply bits _ _
    have va (v) : a (col v) = decide (v = j) := e.injective.extend_apply bits _ _
    have readout (d : Fin l → Fin l → Bool) : mask (tags d) a = d i j := by
      rw [Bool.eq_iff_iff, mask, List.all_eq_true]
      constructor
      · intro hall
        obtain ⟨u, hu, val⟩ := List.any_eq_true.mp (hall (clause d i)
          (List.mem_ofFn.mpr ⟨i, rfl⟩))
        rcases List.mem_cons.mp hu with rfl | hu
        · simp [ra] at val
        obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hu
        by_cases bit : d i v = true
        · have eq : v = j := by simpa [entry,bit,va] using val
          exact eq ▸ bit
        · simp [entry,bit,ra] at val
      · intro bit u hu
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hu
        apply List.any_eq_true.mpr
        by_cases ke : k = i
        · subst k
          exact ⟨entry d i j, List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨j,rfl⟩),
            by simp [entry,bit,va]⟩
        · exact ⟨row k, List.mem_cons_self, by simp [ra,ke]⟩
    exact ⟨a, (guard_iff a).mpr ca, by rw [readout,readout]; exact hj⟩

end NandCube

namespace NandCube

/-- The gate margin pays for two extra masks, including a quadratic array of tag bits. -/
lemma tagRoom {n k l : ℕ} (hn : 1000000 ≤ n) (hl : 10*l ≤ n) (hk : 8*k ≤ n^3) :
    8*(max (k+1) 2 + 10*(5+n) + 10*(12+l*l+2*l) + 10) ≤ (n+1)^3 := by
  have hm : max (k+1) 2 ≤ k+2 := by omega
  have hn' : 100 ≤ n := by omega
  have hsq := Nat.mul_le_mul_right n hn'
  have hl2 := Nat.mul_le_mul hl hl
  calc
    _ ≤ n^3 + 80*n + 80*(l*l) + 160*l + 1456 := by omega
    _ ≤ (n+1)^3 := by nlinarith only [hn', hl, hsq, hl2]

/-- Lift the data circuit, mask the five control groups and allow tags on the guard. -/
lemma tagBase {h r m l : ℕ} {x : List Bool} (hn : 1000000 ≤ h+r) (hl : 10*l ≤ h+r)
    (hx : Fits r ((r+1)*(h+r)^3) x) (g : List (List (Fin h)))
    (hg : g.length = 5) (hs : (g.map List.length).sum ≤ h)
    (s : Fin m → Finset (Fin h)) (y : List Bool) (guard tag : List (List (Fin h)))
    (hc : guard.length + (guard.map List.length).sum ≤ 12)
    (ht : tag.length + (tag.map List.length).sum ≤ l*l+2*l) :
    Small (guarded (r := r) g s x y guard tag ∅) := by
  obtain ⟨c, hcLen, he⟩ := hx
  let k := c.length / (8*(r+1))
  have hk : 8*k ≤ (h+r)^3 := by
    apply Nat.le_of_mul_le_mul_left (c := r+1) _ (Nat.succ_pos r)
    rw [← Nat.mul_assoc, Nat.mul_comm (r+1) 8]
    exact (Nat.mul_div_le _ _).trans hcLen
  obtain ⟨gs, hgs, hgEval⟩ := decodeG (n := r) c
  obtain ⟨gs₁, h₁, he₁⟩ := renameG gs (Fin.natAdd h : Fin r → Fin (h+r))
  let liftRows := fun rows : List (List (Fin h)) => rows.map (List.map (Fin.castAdd r))
  have sizes (rows : List (List (Fin h))) :
      (liftRows rows).length + ((liftRows rows).map List.length).sum =
        rows.length + (rows.map List.length).sum := by
    simp [liftRows, List.map_map, Function.comp_def]
  obtain ⟨gs₂, h₂, he₂⟩ := maskG gs₁ (liftRows g)
  obtain ⟨gs₃, h₃, he₃⟩ := muxG gs₂ (liftRows guard) (liftRows tag)
  refine ⟨gs₃, ?_, ?_⟩
  · have bound := tagRoom hn hl hk
    change gs.length ≤ k+1 at hgs
    rw [sizes] at h₂
    rw [sizes, Nat.add_assoc _ (liftRows tag).length, sizes] at h₃
    omega
  intro a
  rw [he₃, he₂, he₁, hgEval, he (List.ofFn (a ∘ Fin.natAdd h)) List.length_ofFn]
  simp [guarded, edited, mask, liftRows, Function.comp_def]

end NandCube

namespace NandCube

lemma guardView {h r m : ℕ} {g : List (List (Fin h))} {s : Fin m → Finset (Fin h)}
    {x y : List Bool} {guard tag : List (List (Fin h))} (A : Finset (Fin m))
    (a : Fin h → Bool) (b : Fin r → Bool) :
    guarded g s x y guard tag A (Fin.append a b) =
      if mask guard a then mask tag a else edited g s x y A (Fin.append a b) := by
  have high : Fin.append a b ∘ Fin.castAdd r = a := by
    funext j
    exact Fin.append_left _ _ _
  unfold guarded
  rw [high]

lemma guardedInject {h r m : ℕ} {g : List (List (Fin h))} {s : Fin m → Finset (Fin h)}
    {x y : List Bool} (hinj : Function.Injective s)
    (hon : ∀ i (a : Fin h → Bool), support a ⊆ s i → (mask g a = true ↔ support a = s i))
    (hx : x.length = 2^r) (hy : y.length = 2^r) (hne : x ≠ y)
    (guard tag : List (List (Fin h)))
    (off : ∀ a : Fin h → Bool, (support a).card ≤ 5 → mask guard a = false)
    (hs : ∀ i, (s i).card = 5) :
    Function.Injective (guarded (r := r) g s x y guard tag) := by
  intro A B he
  obtain ⟨b,hb⟩ := diffTbl hx hy hne
  ext i
  obtain ⟨a,ha⟩ := evalSupport (s i)
  have e := congrFun he (Fin.append a b)
  rw [guardView, guardView, off a (by rw [ha,hs]),
      editSel hinj hon A i a b ha,editSel hinj hon B i a b ha] at e
  by_cases ai : i ∈ A <;> by_cases bi : i ∈ B <;> simp [ai, bi, hb, Ne.symm hb] at e ⊢

lemma guardedEdge {h r m : ℕ} {g : List (List (Fin h))} {s : Fin m → Finset (Fin h)}
    {x y : List Bool} (hn : 1000000 ≤ h+r) (hh : 5 ≤ h)
    (hx : x.length = 2^r) (hy : y.length = 2^r) (hinj : Function.Injective s)
    (hs : ∀ i, (s i).card = 5)
    (hon : ∀ i (a : Fin h → Bool), support a ⊆ s i → (mask g a = true ↔ support a = s i))
    (A : Finset (Fin m)) (i : Fin m) (hi : i ∉ A)
    (guard tag : List (List (Fin h)))
    (off : ∀ a : Fin h → Bool, (support a).card ≤ 5 → mask guard a = false)
    (σ : Equiv.Perm (Fin h))
    (mapS : ∀ a : Fin h → Bool, (support (a ∘ σ) = s i ↔ support a = std h) ∧
        (support a ⊆ std h → support (a ∘ σ) ⊆ s i)) :
    let p := List.replicate (31 * 2^r) false
    let ok := Fits (h+r) ((h+r+1)^4)
    let e := guarded (r := r) g s x y guard tag
    ∃ t : List Bool, (p ++ x ++ t).length = 2^(h+r) ∧
      (Small (e A) ↔ ok (p ++ x ++ t)) ∧ (Small (e (insert i A)) ↔ ok (p ++ y ++ t)) ∧
      ∀ u : Fin (h+r) → Bool, bit (p ++ x ++ t) (List.ofFn u) = e A (u ∘ shuf (r := r) σ) := by
  intro p ok e
  let F := fun (B : Finset (Fin m)) (u : Fin (h+r) → Bool) => e B (u ∘ shuf (r := r) σ)
  obtain ⟨t, length, left, right⟩ := padPair hh hx hy (F A) (F (insert i A)) (by
    intro a b
    dsimp only [F, e]
    rw [shufAppend, guardView, guardView]
    constructor
    · intro he
      have ha := (mapS a).1.mpr he
      rw [off (a ∘ σ) (by rw [ha,hs]), editSel hinj hon A i _ _ ha,
        editSel hinj hon (insert i A) i _ _ ha]
      simp [hi]
    · intro ne
      have ha := fun q => ne ((mapS a).1.mp q)
      obtain ⟨same, zero⟩ := editAway (x := x) (y := y) hs hon A i _ b ha
      refine ⟨by rw [same], ?_⟩
      intro sub
      have incl := (mapS a).2 sub
      have low := (Finset.card_le_card incl).trans (hs i).le
      simp only [off _ low, Bool.false_eq_true, if_false, zero incl])
  refine ⟨t, length, ?_, ?_, left⟩
  · exact (smallShuf hn (e A) σ).trans (fits_small hn _ _ left).symm
  · exact (smallShuf hn (e (insert i A)) σ).trans (fits_small hn _ _ right).symm

end NandCube

/-! ## Finding many distinguishing suffixes -/

namespace NandCube

lemma escapeEdge {n : ℕ} (hn : 1000000 ≤ n)
    (e : Finset (Fin (2*(n+1)^4+1)) → (Fin n → Bool) → Bool)
    (inj : Function.Injective e) (start : Small (e ∅)) :
    ∃ A i, i ∉ A ∧ Small (e A) ∧ ¬Small (e (insert i A)) := by
  by_contra absent
  have every (A) : Small (e A) := by
    induction A using Finset.induction_on with
    | empty => exact start
    | @insert i A hi ih =>
      by_contra fail
      exact absent ⟨A,i,hi,ih,fail⟩
  choose cube _ realizes using (fun A => tbl (e A))
  have ok (A) := (fits_small hn (cube A) (e A) (realizes A)).mpr (every A)
  unfold Fits at ok
  choose c small eval using ok
  refine no_code_cube ((n+1)^4) c small ?_
  intro A B he
  apply inj
  funext u
  have eq := eval A (List.ofFn u) List.length_ofFn
  rw [he,eval B _ List.length_ofFn, realizes A, realizes B] at eq
  exact eq.symm

/-- At fixed permutation, the guarded values recover the tag, regardless
of which subset of the editable blocks had already been changed. -/
lemma tagRead {h r m : ℕ} {g guard tag : List (List (Fin h))}
    {s : Fin m → Finset (Fin h)} {x y : List Bool} {A : Finset (Fin m)}
    {t : List Bool} {σ : Equiv.Perm (Fin h)}
    (ev : ∀ u : Fin (h+r) → Bool, bit t (List.ofFn u) =
      guarded (r := r) g s x y guard tag A (u ∘ shuf (r := r) σ))
    (a : Fin h → Bool) (onTag : mask guard a = true) :
    bit t (List.ofFn (Fin.append (a ∘ σ.symm) (fun _ : Fin r => false))) = mask tag a := by
  rw [ev, shufAppend]
  have eq : ((a ∘ σ.symm) ∘ σ) = a := by funext i; simp
  rw [eq]
  have hi : Fin.append a (fun _ : Fin r => false) ∘ Fin.castAdd r = a :=
    funext (fun i => Fin.append_left _ _ i)
  unfold guarded
  rw [hi, onTag, if_pos rfl]

/-- Recovering the matrix from its index and tail bounds the cost of
possible repetitions of the same tail at different indices. -/
lemma tailCount {l m : ℕ} (i : (Fin l → Fin l → Bool) → Fin m)
    (t : (Fin l → Fin l → Bool) → List Bool)
    (dist : ∀ b c, i b = i c → t b = t c → b = c) :
    2^(l*l) ≤ m * (Finset.univ.image t).card := by
  let f := fun b => (i b, (⟨t b,Finset.mem_image_of_mem t (Finset.mem_univ b)⟩ :
    ↥(Finset.univ.image t)))
  have inj : Function.Injective f := by
    intro b c eq
    exact dist b c (congrArg Prod.fst eq) (congrArg (fun u => u.2.val) eq)
  have hc := Fintype.card_le_of_injective f inj
  simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_prod, Fintype.card_coe, pow_mul] using hc

end NandCube

namespace NandCube

/-- Distinguishing continuations, without any assumptions on an algorithm. -/
theorem manySuffixes {n r : ℕ} (hn : 1000000 ≤ n) (hr : r+r ≤ n)
    {x y : List Bool} (hx : x.length = 2^r) (hy : y.length = 2^r)
    (ne : x ≠ y) (easy : Fits r ((r+1)*n^3) x) :
    let p := List.replicate (31 * 2^r) false
    ∃ T : Finset (List Bool),
      2^((n/10)*(n/10)) ≤ (2*(n+1)^4+1)*T.card ∧
      ∀ t ∈ T, (p ++ x ++ t).length = 2^n ∧
        Fits n ((n+1)^4) (p ++ x ++ t) ∧ ¬Fits n ((n+1)^4) (p ++ y ++ t) := by
  intro p
  obtain ⟨h,rfl⟩ : ∃ h : ℕ, n = h+r := ⟨n-r,by omega⟩
  let l := (h+r)/10
  have hh : 5 ≤ h := by omega
  have enough : 6+l+l ≤ h := by unfold l; omega
  have hl : 10*l ≤ h+r := by unfold l; omega
  obtain ⟨g,s,hg,total,inj,card,onSel⟩ := selectors hh (packCount hn (by omega : r ≤ h))
  obtain ⟨guard,tag,hgCost,htCost,off,dist⟩ := tagFamily enough
  choose σ mapS using fun i => permSupport hh (s i) (card i)
  let m := 2*(h+r+1)^4+1
  let ok := Fits (h+r) ((h+r+1)^4)
  have pick (b : Fin l → Fin l → Bool) :
      ∃ (i : Fin m) (t : List Bool),
        ((p ++ x ++ t).length = 2^(h+r) ∧ ok (p ++ x ++ t) ∧ ¬ok (p ++ y ++ t)) ∧
        ∀ a : Fin h → Bool, mask guard a = true →
          bit (p ++ x ++ t) (List.ofFn (Fin.append (a ∘ (σ i).symm)
            (fun _ : Fin r => false))) = mask (tag b) a := by
    have unique := guardedInject inj onSel hx hy ne guard (tag b) off card
    have start := tagBase hn hl easy g hg total s y guard (tag b) hgCost (htCost b)
    obtain ⟨A,i,hi,yes,no⟩ := escapeEdge hn _ unique start
    obtain ⟨t,len,left,right,eval⟩ :=
      guardedEdge hn hh hx hy inj card onSel A i hi guard (tag b) off (σ i) (mapS i)
    exact ⟨i,t,⟨len, left.mp yes, fun eq => no (right.mpr eq)⟩, tagRead eval⟩
  choose idx tail good read using pick
  refine ⟨Finset.univ.image tail, tailCount idx tail ?_, ?_⟩
  · intro b c sameI sameT
    by_contra diff
    obtain ⟨a,ha,neq⟩ := dist b c diff
    have e := read b a ha
    rw [sameI,sameT] at e
    exact neq (e.symm.trans (read c a ha))
  · intro t ht
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ht
    exact good b

end NandCube

namespace NandCube

/-- Each suffix distinguishing two merged prefixes forces an error.
The chosen side can depend on the suffix, which can still be recovered by dropping the prefix. -/
lemma wrongTables {n r : ℕ} {α : Type} (start : α) (step : α → Bool → α) (out : α → Bool)
    {x y : List Bool} (hx : x.length = 2^r) (hy : y.length = 2^r)
    (merge : stateAfter start step r x = stateAfter start step r y) (T : Finset (List Bool))
    (hT : ∀ t ∈ T, (List.replicate (31 * 2^r) false ++ x ++ t).length = 2^n ∧
      Fits n ((n+1)^4) (List.replicate (31 * 2^r) false ++ x ++ t) ∧
      ¬Fits n ((n+1)^4) (List.replicate (31 * 2^r) false ++ y ++ t)) :
    ∃ W : Finset (List Bool), T.card ≤ W.card ∧ ∀ w ∈ W, w.length = 2^n ∧
      ¬(out (w.foldl step start) = true ↔ Fits n ((n+1)^4) w) := by
  let p := List.replicate (31 * 2^r) false ++ x
  let q := List.replicate (31 * 2^r) false ++ y
  have plen : q.length = p.length := by simp only [p, q, List.length_append, hx, hy]
  let bad := fun t : List Bool =>
    if out ((p ++ t).foldl step start) = true then q ++ t else p ++ t
  have recovers : Function.LeftInverse (List.drop p.length) bad := by
    intro t
    dsimp only [bad]
    split
    · exact List.drop_left' plen
    · exact List.drop_left
  refine ⟨T.image bad, (Finset.card_image_of_injective T recovers.injective).ge, ?_⟩
  intro w hw
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨len, fits, fails⟩ := hT t ht
  change (p ++ t).length = 2^n at len
  dsimp only [bad]
  split
  · next accept =>
      have same : (p ++ t).foldl step start = (q ++ t).foldl step start := by
        conv_lhs => rw [List.foldl_append]
        conv_rhs => rw [List.foldl_append]
        exact congrArg (fun s => t.foldl step s) merge
      rw [same] at accept
      refine ⟨?_, fun ok => fails (ok.mp accept)⟩
      rw [List.length_append, plen, ← List.length_append]
      exact len
  · next reject => exact ⟨len, fun ok => reject (ok.mpr fits)⟩

end NandCube

/-! ## Lower bounds on the number of incorrect full-table answers -/

namespace NandCube

lemma removeIndexCost {n a : ℕ} (hn : 1000000 ≤ n)
    (bound : 2^((n/10)*(n/10)) ≤ (2*(n+1)^4+1)*a) :
    2^((n/11)^2) ≤ a := by
  let v := n/11
  let u := n/10
  have hf : v+50 ≤ u := by unfold v u; omega
  have he : 4*n+2 ≤ 100*v := by unfold v; omega
  have hp : (4*n+2)+v^2 ≤ u*u := by
    calc
      _ ≤ 100*v+v^2 := Nat.add_le_add_right he _
      _ ≤ (v+50)*(v+50) := by nlinarith
      _ ≤ u*u := Nat.mul_le_mul hf hf
  have hd : n+1 ≤ 2^n := Nat.lt_two_pow_self
  have hidx : 2*(n+1)^4+1 ≤ 2^(4*n+2) := by
    rw [pow_add, Nat.mul_comm 4 n, pow_mul]
    have hpos : 0 < (2^n : ℕ)^4 := by positivity
    have := Nat.pow_le_pow_left hd 4
    norm_num
    omega
  apply Nat.le_of_mul_le_mul_left _ (show (0:ℕ) < 2^(4*n+2) by positivity)
  rw [← pow_add]
  exact (Nat.pow_le_pow_right (by decide : (0:ℕ)<2) hp).trans
    (bound.trans (Nat.mul_le_mul_right a hidx))

/-- A single collision with a small endpoint forces many wrong full-table
answers. The algorithm is arbitrary apart from the one-way state interface. -/
theorem collisionErrors {n r : ℕ} {α : Type} (hn : 1000000 ≤ n) (hr : r+r ≤ n)
    (start : α) (step : α → Bool → α) (out : α → Bool)
    {x y : List Bool} (hx : x.length = 2^r) (hy : y.length = 2^r)
    (ne : x ≠ y) (easy : Fits r ((r+1)*n^3) x)
    (merge : stateAfter start step r x = stateAfter start step r y) :
    ∃ W : Finset (List Bool), 2^((n/11)^2) ≤ W.card ∧
      ∀ w ∈ W, w.length = 2^n ∧ ¬(out (w.foldl step start) = true ↔ Fits n ((n+1)^4) w) := by
  obtain ⟨T,large,sep⟩ := manySuffixes hn hr hx hy ne easy
  obtain ⟨W,hw,wrong⟩ := wrongTables start step out hx hy merge T sep
  exact ⟨W,(removeIndexCost hn large).trans hw,wrong⟩

end NandCube

namespace NandFiber

open NandCube

/-- A low charge on one easy input suffices. No global correctness
assumption about the final answers is required. -/
theorem cheapPathErrors {p n r m k t : ℕ} [Fact p.Prime] {α : Type}
    (hn : 1000000 ≤ n) (hr : r+r ≤ n)
    (start : α) (step : α → Bool → α) (out : α → Bool)
    (embed : (Fin m → Bool) → List Bool) (inj : Function.Injective embed)
    (len : ∀ x, (embed x).length = 2^r)
    (x : Fin m → Bool) (easy : Fits r ((r+1)*n^3) (embed x))
    (T : Fin k → Feature m) (depth : ∀ i, (T i).depth ≤ t)
    (P : Protocol p k α)
    (computes : ∀ z, P.run (featurePoint p T z) = stateAfter start step r (embed z))
    (short : P.cost (featurePoint p T x) * t * (p - 1) < m) :
    ∃ W : Finset (List Bool), 2^((n/11)^2) ≤ W.card ∧
      ∀ w ∈ W, w.length = 2^n ∧ ¬(out (w.foldl step start) = true ↔ Fits n ((n+1)^4) w) := by
  obtain ⟨y,ne,e⟩ := adaptivePartner T depth P x short
  rw [computes, computes] at e
  exact collisionErrors hn hr start step out (len x) (len y)
    (fun h => ne (inj h.symm)) easy e.symm

end NandFiber
