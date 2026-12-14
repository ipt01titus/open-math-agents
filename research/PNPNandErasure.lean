import PNPNandAxis

/-!
# Adaptive membership queries for families admitting unique erasure recovery

Research with @ipt01titus. The input is a full block. On a smaller face all
bits outside a prescribed set are zero. If each test family has at most one
word on that face, the test reduces to one equality tape. The other queries
are pulled back through the same substitution, with no increase in length.
-/

namespace ResetScan.Erasure
open FreeScan

section Restriction

variable {I J α : Type} {m p L d t : ℕ}

/-- The answer of a binary program consists of its values at both initial states.
A membership answer can use any encoding of its two outcomes. -/
abbrev Obs (I : Type) := Word I → Bool → Bool

/-- A menu entry is a tape or a test for a family with at most one completion
of the all-zero exterior. The two outcomes need not be distinct. -/
def Allowed (fill : Word J → Word I) (f : Obs I) : Prop :=
  (∃ q : Tape I, f = q.run) ∨
  ∃ (C : Set (Word I)) (yes no : Bool → Bool),
    (∀ x y, fill x ∈ C → fill y ∈ C → x = y) ∧
    (∀ v ∈ C, f v = yes) ∧ (∀ v ∉ C, f v = no)

/-- A substitution fixes bits to constants or reads one free variable. -/
structure Sub (I J : Type) where
  coord : I → J
  value : I → Bool → Bool

def Sub.fill (s : Sub I J) (x : Word J) : Word I :=
  fun i => s.value i (x (s.coord i))

def Sub.pull {Y : Type} (s : Sub I J) (l : List (I × (Bool → Y))) :
    List (J × (Bool → Y)) := l.map (fun i => (s.coord i.1, i.2 ∘ s.value i.1))

lemma Sub.tape (s : Sub I J) (q : Tape I) (x : Word J) :
    Tape.run (s.pull q) x = q.run (s.fill x) := by
  funext b
  simp only [Tape.run, Sub.pull, List.foldr_map, Function.comp_apply, Sub.fill]

lemma Sub.perm (s : Sub I J) (q : Query I) (x : Word J) :
    Query.run (s.pull q) x = q.run (s.fill x) := by
  simp only [Query.run, Query.action, Sub.pull, List.map_map, Function.comp_def, Sub.fill]

lemma compress [Fintype J] (s : Sub I J) (f : Obs I) (h : Allowed s.fill f) :
    ∃ (q : Tape J) (decode : (Bool → Bool) → Bool → Bool),
      ∀ x, f (s.fill x) = decode (q.run x) := by
  classical
  rcases h with ⟨q,rfl⟩|⟨C,yes,no,uniq,pos,neg⟩
  · exact ⟨s.pull q,id,fun x => (s.tape q x).symm⟩
  by_cases hC : ∃ x, s.fill x ∈ C
  · obtain ⟨y,hy⟩ := hC
    let e := (Fintype.equivFin J).symm
    refine ⟨ResetBarrier.equalityTape e y, fun a => if a true then yes else no,fun x => ?_⟩
    simp only [ResetBarrier.equalityTape_run]
    by_cases eq : x = y
    · subst x
      simpa using pos _ hy
    · rw [if_neg eq]
      exact neg _ (fun hx => eq (uniq _ _ hx hy))
  · exact ⟨[],fun _ => no,fun x => neg _ (fun hx => hC ⟨x,hx⟩)⟩

inductive Tree (menu : Fin m → Obs I) :
    ℕ → ℕ → ℕ → ℕ → (Word I → α) → Prop
  | done (p L d t : ℕ) (a : α) : Tree menu p L d t (fun _ => a)
  | read {p L d t : ℕ} (i : I) (k : Bool → Word I → α)
      (next : ∀ b, Tree menu p L d t (k b)) :
      Tree menu p L d (t+1) (fun x => k (x i) x)
  | ask {p L d t : ℕ} (q : Query I) (short : q.length ≤ L)
      (k : F × F → Word I → α) (next : ∀ b, Tree menu p L d t (k b)) :
      Tree menu p L (d+1) t (fun x => k (q.run x) x)
  | use {p L d t : ℕ} (j : Fin m) (k : (Bool → Bool) → Word I → α)
      (next : ∀ b, Tree menu p L d t (k b)) :
      Tree menu (p+1) L d t (fun x => k (menu j x) x)

theorem restrict [Fintype J] {menu : Fin m → Obs I} {out : Word I → α}
    (s : Sub I J) (legal : ∀ i, Allowed s.fill (menu i))
    (tr : Tree menu p L d t out) :
    ∃ small : Fin m → Tape J, Interleaved small p L d t (fun x => out (s.fill x)) := by
  choose small decode sim using fun i => compress s (menu i) (legal i)
  refine ⟨small, ?_⟩
  induction tr with
  | done p L d t a => exact .done _ _ _ _ _
  | read i k _ ih =>
    exact .read (s.coord i) (fun b x => k (s.value i b) (s.fill x))
      (fun b => ih (s.value i b))
  | ask q h k _ ih =>
    simp only [← s.perm q]
    exact .ask (s.pull q) (by simpa [Sub.pull] using h) (fun b x => k b (s.fill x)) ih
  | use j k _ ih =>
    simp only [sim j]
    exact .tape j (fun b x => k (decode j b) (s.fill x)) (fun b => ih (decode j b))

end Restriction


open Synthesis NandCube NandCube.MaskProof OrderedScan
variable {r z R g a b B s u n : ℕ}
abbrev Face (R z r : ℕ) := (Fin z ⊕ Fin r) ≃ Fin R

section Face
variable (e : Face R z r)

def high (i : Bits R) : Bits z := fun j => i (e (.inl j))
def low (i : Bits R) : Bits r := fun j => i (e (.inr j))
def pack (v : Bits z) (y : Bits r) : Bits R := fun k => Sum.elim v y (e.symm k)
def blankWord (r : ℕ) : Block r := fun _ => false
def blank (z : ℕ) : Bits z := fun _ => false

def plane : Sub (Bits R) (Bits r) where
  coord := low e
  value i b := if high e i = blank z then b else false

lemma plane_read (x : Block r) (v : Bits z) (y : Bits r) :
    (plane e).fill x (pack e v y) = if v = blank z then x y else false := by
  have hh : high e (pack e v y) = v := by funext j; simp [high,pack]
  have hl : low e (pack e v y) = y := by funext j; simp [low,pack]
  simp [Sub.fill, plane, hh, hl]

theorem plane_injective : Function.Injective (plane e).fill := by
  intro x y same
  funext i
  simpa only [plane_read, if_true] using congrFun same (pack e (blank z) i)

/-- Use the shared lookup circuits on the data bits, with an extra guard
that kills the output away from the free face. -/
theorem simple (layout : Layout r g a b u) (space : 2^a ≤ B*s)
    (room : R+2+(gates g a b B s + 3*z+5) < 2^(4*(R+1)))
    (cap : 8*(gates g a b B s + 3*z+5) ≤ n^3)
    (coeff : Fin g → Bits a × Bits b → Bool) :
    Easy n ((plane e).fill (grouped (splitBits layout) coeff)) := by
  let ix : Fin g → Fin a → Fin R := fun j i => e (.inr (layout (.inl (j,.inl i))))
  let iy : Fin g → Fin b → Fin R := fun j i => e (.inr (layout (.inl (j,.inr i))))
  let f := grouped (splitBits layout) coeff
  obtain ⟨G,hG,avail⟩ := assemble ix iy space coeff []
  change Ready ([] ++ G) (fun x => f (low e x)) at avail
  rw [List.nil_append] at avail
  let pins := List.ofFn (fun j : Fin z => e (.inl j))
  obtain ⟨v,hv,ev⟩ := disj G pins
  have test : Ready (G ++ v) (fun x => pins.any x) := Ready.ofLast ev
  have zero : Ready (G ++ v) (fun _ : Bits R => false) := ⟨0,fun _ x => readFalse _ x⟩
  obtain ⟨w,hw,nw⟩ := test.mux (avail.later v) zero
  apply toEasy (c := g*(cost a b B s + 4) + 3*z + 5) _ (by unfold gates at room; omega)
    (by unfold gates at cap; omega)
  refine ⟨G ++ v ++ w, ?_, ?_⟩
  · simp only [pins, List.length_ofFn] at hv
    simp only [List.length_append]
    omega
  rw [List.nil_append]
  refine Eq.mp (congrArg (Ready (G ++ v ++ w)) ?_) nw
  funext i
  change cond (pins.any i) false (f (low e i)) =
    if high e i = blank z then f (low e i) else false
  have hit : pins.any i = true ↔ high e i ≠ blank z := by
    simp [pins,List.any_eq_true,List.mem_ofFn,Function.ne_iff,high,blank]
  by_cases hb : high e i = blank z
  · have no : pins.any i = false := by
      cases ha : pins.any i
      · rfl
      · exact (hit.mp ha hb).elim
    simp [hb,no]
  · simp [hb,hit.mpr hb]

/-- Prefixing one extra program to the menu preserves every old tree. -/
lemma widen {I α : Type} {m p L d t : ℕ} {menu : Fin m → Tape I} {out : Word I → α}
    (q : Tape I) (tr : Interleaved menu p L d t out) :
    Interleaved (Fin.cons q menu) p L d t out := by
  induction tr with
  | done => exact .done _ _ _ _ _
  | read i k _ ih => exact .read i k ih
  | ask q h k _ ih => exact .ask q h k ih
  | tape j k _ ih => simpa only [Fin.cons_succ] using
      (Interleaved.tape (menu := Fin.cons q menu) j.succ k ih)

/-- Patch an arbitrary value at one exceptional input with one more tape. -/
lemma patch {I α : Type} [Fintype I] {m p L d t : ℕ}
    {menu : Fin m → Tape I} {f actual : Word I → α}
    (tr : Interleaved menu p L d t f) (bad : Word I)
    (agree : ∀ x, x ≠ bad → f x = actual x) :
    ∃ large : Fin (m+1) → Tape I, Interleaved large (p+1) L d t actual := by
  classical
  let e := (Fintype.equivFin I).symm
  let q := ResetBarrier.equalityTape e bad
  let k := fun (b : Bool → Bool) => if b true then (fun _ : Word I => actual bad) else f
  have sub (b : Bool → Bool) : Interleaved (Fin.cons q menu) p L d t (k b) := by
    unfold k
    split
    · exact .done _ _ _ _ _
    · exact widen q tr
  refine ⟨Fin.cons q menu, ?_⟩
  have h := Interleaved.tape (menu := Fin.cons q menu) 0 k sub
  have eq : (fun x => k (Tape.run q x) x) = actual := by
    funext x
    simp only [k,q,ResetBarrier.equalityTape_run]
    by_cases hx : x = bad
    · simp [hx]
    · simp [hx,agree x hx]
  simp only [Fin.cons_zero] at h
  rw [eq] at h
  exact h

/-- Membership tests on the full block may have arbitrary computational
cost. Only their behaviour on the face and their number enter this bound. -/
theorem errorsOnFace {α : Type} {m p L d t h w K : ℕ} {small : Fin m → Tape (Bits r)}
    (hn : 1000000 ≤ n) (hr : R+R ≤ n) (start : α) (step : α → Bool → α) (out : α → Bool)
    (proto : Interleaved small p L d t (fun x => blockState start step R ((plane e).fill x)))
    (width : g*(a+b)+u = r) (space : 2^a ≤ B*s)
    (room : R+2+(gates g a b B s + 3*z+5) < 2^(4*(R+1)))
    (cap : 8*(gates g a b B s + 3*z+5) ≤ n^3)
    (hg : 0 < g) (density : 2^r ≤ 2^w * h)
    (rate : K + (2^a*2^b)*w ≤ 1 + g*(2^a*2^b - 1))
    (few : m < 2^K) (cheap : 2 ^ (p*(h+1)) * (charge L ^ d * 2 ^ t) < 2 ^ (2 ^ r)) :
    ∃ W : Finset (List Bool), 2^((n/11)^2) ≤ W.card ∧
      ∀ v ∈ W, v.length = 2^n ∧ ¬(out (v.foldl step start) = true ↔ Fits n ((n+1)^4) v) := by
  let layout : Layout r g a b u := Fintype.equivOfCardEq (by simp [width])
  obtain ⟨c,lowCost⟩ := rarePath (grouped (splitBits layout)) small p h (2^K)
    (groupedRarity (splitBits layout) hg density (by simpa [Bits] using rate)) few
  obtain ⟨Y,ne,same⟩ := proto.controlled.partner _ lowCost (by simpa [Bits] using cheap)
  obtain ⟨x,hx,vx,easy⟩ := simple e layout space room cap c
  obtain ⟨y,hy,vy⟩ := tbl ((plane e).fill Y)
  apply collisionErrors hn hr start step out hx hy _ easy
  · rw [atBlock start step x hx _ vx, atBlock start step y hy _ vy]
    exact same.symm
  · intro hxy
    apply ne
    apply plane_injective e
    funext i
    rw [← vy i, ← hxy, vx]

/-- The proxy need only reproduce the state on nonzero words supported
inside the face. Outside this promise the scanner has no restriction. -/
theorem errors {α : Type} {m p L d t h w K : ℕ} {menu : Fin m → Obs (Bits R)}
    (hn : 1000000 ≤ n) (hr : R+R ≤ n) (start : α) (step : α → Bool → α) (out : α → Bool)
    {proxy : Block R → α} (tree : Tree menu p L d t proxy)
    (agree : ∀ x, x ≠ blankWord r →
      proxy ((plane e).fill x) = blockState start step R ((plane e).fill x))
    (allow : ∀ j, Allowed (plane e).fill (menu j))
    (width : g*(a+b)+u = r) (space : 2^a ≤ B*s)
    (room : R+2+(gates g a b B s + 3*z+5) < 2^(4*(R+1)))
    (cap : 8*(gates g a b B s + 3*z+5) ≤ n^3)
    (hg : 0 < g) (density : 2^r ≤ 2^w * h)
    (rate : K + (2^a*2^b)*w ≤ 1 + g*(2^a*2^b - 1))
    (few : m+1 < 2^K) (cheap : 2 ^ ((p+1)*(h+1)) * (charge L ^ d * 2 ^ t) < 2 ^ (2 ^ r)) :
    ∃ W : Finset (List Bool), 2^((n/11)^2) ≤ W.card ∧
      ∀ v ∈ W, v.length = 2^n ∧ ¬(out (v.foldl step start) = true ↔ Fits n ((n+1)^4) v) := by
  obtain ⟨small,proto⟩ := restrict (plane e) allow tree
  obtain ⟨large,patched⟩ := patch (actual := fun x => blockState start step R ((plane e).fill x))
    proto (blankWord r) agree
  exact errorsOnFace e hn hr start step out patched width space room cap hg density rate few cheap

end Face

section Syndrome

variable (e : Face R z r)

def bitF (b : Bool) : ZMod 2 := if b then 1 else 0

/-- The parity of each line parallel to the z control coordinates. -/
def syndrome (x : Block R) (y : Bits r) : ZMod 2 :=
  ∑ v : Bits z, bitF (x (pack e v y))

lemma readSyndrome (x : Block r) (y : Bits r) :
    syndrome e ((plane e).fill x) y = bitF (x y) := by
  unfold syndrome
  rw [Finset.sum_eq_single (blank z)]
  · simp [plane_read]
  · intro v _ ne
    simp [plane_read, ne, bitF]
  · simp

lemma syndrome_injective {x y : Block r}
    (same : syndrome e ((plane e).fill x) = syndrome e ((plane e).fill y)) : x = y := by
  funext i
  have eq := congrFun same i
  rw [readSyndrome,readSyndrome] at eq
  exact (show ∀ b c : Bool, bitF b = bitF c → b = c by decide) _ _ eq

theorem allowedSyndrome (C : Set (Block R)) (s : Bits r → ZMod 2)
    (subset : ∀ x ∈ C, syndrome e x = s) (obs : Obs (Bits R)) (yes no : Bool → Bool)
    (ok : ∀ v ∈ C, obs v = yes) (bad : ∀ v ∉ C, obs v = no) :
    Allowed (plane e).fill obs :=
  Or.inr ⟨C,yes,no,fun _ _ hx hy =>
    syndrome_injective e ((subset _ hx).trans (subset _ hy).symm),ok,bad⟩

/-- The span over XOR of all functions that each ignore at least one
control bit. Different summands may ignore different bits. -/
inductive Missing : Block R → Prop
  | omitOne (f : Block R) (j : Fin z)
      (indep : ∀ v v' y, (∀ k, k ≠ j → v k = v' k) →
        f (pack e v y) = f (pack e v' y)) : Missing f
  | xor {f h : Block R} (hf : Missing f) (hh : Missing h) :
      Missing (fun x => f x ^^ h x)

lemma zeroSyndrome {x : Block R} (hx : Missing e x) : syndrome e x = 0 := by
  induction hx with
  | omitOne f j indep =>
    funext y
    let flip := fun v : Bits z => fun k => if k = j then !v k else v k
    change ∑ v : Bits z, bitF (f (pack e v y)) = 0
    apply Finset.sum_involution (fun v _ => flip v)
    · intro v _
      have eq := indep v (flip v) y (fun k ne => by simp [flip,ne])
      rw [← eq]
      exact (show ∀ b : Bool, bitF b + bitF b = 0 by decide) _
    · intro v _ _ same
      have h := congrFun same j
      simp [flip] at h
    · exact fun _ _ => Finset.mem_univ _
    · intro v _
      funext k
      by_cases eq : k = j <;> simp [flip,eq]
  | @xor f h _ _ ihf ihh =>
    have add : ∀ b c : Bool, bitF (b ^^ c) = bitF b + bitF c := by decide
    funext y
    simp only [syndrome,add,Finset.sum_add_distrib]
    exact (congrArg₂ (· + ·) (congrFun ihf y) (congrFun ihh y)).trans (zero_add _)

/-- A nonzero masked input defeats every such unshifted test simultaneously. -/
theorem escapes (x : Block r) (ne : x ≠ blankWord r) : ¬ Missing e ((plane e).fill x) := by
  intro inside
  apply ne
  apply syndrome_injective e
  rw [zeroSyndrome e inside]
  funext i
  rw [readSyndrome]
  simp [blankWord,bitF]




lemma lookupMissing {A : Type} (hz : 0 < z) (f : Fin g → A → Bool) (v : Bits R → Fin g → A)
    (one : ∀ j, Missing e (fun i => f j (v i j))) :
    Missing e (fun i => lookupXor f (v i)) := by
  induction g with
  | zero =>
    simp only [lookupXor, List.ofFn_zero, List.foldr_nil]
    exact .omitOne _ ⟨0,hz⟩ (fun _ _ _ _ => rfl)
  | succ g ih =>
    have h := Missing.xor (one 0)
      (ih (fun j => f j.succ) (fun i j => v i j.succ) (fun j => one j.succ))
    simpa only [lookupXor, List.ofFn_succ, List.foldr_cons] using h

/-- If there are more controls than address bits of one group, the group
must omit a control, independently of how its coordinates are chosen. -/
lemma unused (layout : Layout R g a b u) (more : a+b < z) (j : Fin g) :
    ∃ c : Fin z, ∀ k : Fin a ⊕ Fin b, layout (.inl (j,k)) ≠ e (.inl c) := by
  by_contra! all
  choose pos eq using all
  have inj : Function.Injective pos := by
    intro c d same
    have h := (eq c).symm.trans ((congrArg (fun k => layout (.inl (j,k))) same).trans (eq d))
    exact Sum.inl.inj (e.injective h)
  have small := Fintype.card_le_of_injective pos inj
  exact (not_le.mpr more) (by simpa using small)

lemma onPack {v v' : Bits z} {c : Fin z} (y : Bits r)
    (agree : ∀ k, k ≠ c → v k = v' k) {i : Fin R} (ne : i ≠ e (.inl c)) :
    pack e v y i = pack e v' y i := by
  obtain ⟨k|k,rfl⟩ := e.surjective i
  · simpa [pack] using agree k (fun h => ne (by rw [h]))
  · simp [pack]

lemma groupOmission (layout : Layout R g a b u) (more : a+b < z)
    (f : Fin g → Axis.Point a b → Bool) (j : Fin g) :
    Missing e (fun i => f j ((splitBits layout i).1 j)) := by
  obtain ⟨c,omits⟩ := unused e layout more j
  refine .omitOne _ c ?_
  intro v v' y agree
  apply congrArg (f j)
  exact Prod.ext (funext fun k => onPack e y agree (omits (.inl k)))
    (funext fun k => onPack e y agree (omits (.inr k)))

/-- No nonzero word on the face can pass even one complete axis scan
whose group width is smaller than the number of control bits. -/
theorem defeatsAxis (layout : Layout R g a b u) (more : a+b < z)
    (x : Block r) (ne : x ≠ blankWord r) :
    (Axis.finalState layout ((plane e).fill x)).2 = false := by
  let X := (plane e).fill x
  have hz : 0 < z := by omega
  have h := (Axis.invariant (Axis.predict_causal layout) X (2^R) le_rfl).2
  by_contra! bad
  have ok : (Axis.finalState layout X).2 = true := by
    cases eq : (Axis.finalState layout X).2
    · exact (bad eq).elim
    · rfl
  have eq : (fun i => Axis.predict layout i (X ∘ Axis.anchor layout)) = X :=
    funext fun i => h.mp ok i (Axis.number R i).isLt
  apply escapes e x ne
  change Missing e X
  rw [← eq]
  let base := (X ∘ Axis.anchor layout) none
  let f := fun j y => (X ∘ Axis.anchor layout) (some (j,y)) ^^ base
  have origin : Missing e (fun _ => base) := .omitOne _ ⟨0,hz⟩ (fun _ _ _ _ => rfl)
  exact .xor origin (lookupMissing e hz f (fun i => (splitBits layout i).1)
    (groupOmission e layout more f))

end Syndrome
end ResetScan.Erasure

