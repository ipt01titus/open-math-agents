import Std

/-! A bounded refinement bridge into an arbitrarily-long-hold invariant.
The white moves charged by land/hit use two independent natural budgets.
The last charged move is checked, even when it exhausts the budget.
No completeness of the geometric abstraction is asserted here. -/
namespace BlackAdaptive

structure Rules (σ : Type) where
  black : σ → Prop
  safe : σ → Prop
  live : σ → Prop
  next : σ → σ → Prop
  land : σ → σ → Nat
  hit : σ → σ → Nat

abbrev Inv (σ : Type) := Nat → Nat → σ → Prop

def Layer {σ : Type} (G : Rules σ) (P : Inv σ) : Inv σ :=
  fun r c x =>
    G.safe x ∧
    (0 < r → G.live x →
      (G.black x → ∃ y, G.next x y ∧ P r c y) ∧
      (¬ G.black x → ∀ y, G.next x y →
        G.land x y ≤ r → G.hit x y ≤ c →
        P (r-G.land x y) (c-G.hit x y) y))

def Closed {σ : Type} (G : Rules σ) (P : Inv σ) : Prop :=
  ∀ r c x, P r c x → Layer G P r c x

/-- All states with a closed safety invariant, allowing arbitrary numbers of
uncharged moves. Terminal positions need no outgoing edge. -/
def Holds {σ : Type} (G : Rules σ) : Inv σ :=
  fun r c x => ∃ P, Closed G P ∧ P r c x

variable {σ : Type} (G : Rules σ)

theorem layer_mono {P Q : Inv σ} (h : ∀ r c x, P r c x → Q r c x)
    {r c : Nat} {x : σ} (hp : Layer G P r c x) : Layer G Q r c x := by
  refine ⟨hp.1, ?_⟩
  intro hr hl
  obtain ⟨hb,hw⟩ := hp.2 hr hl
  refine ⟨?_,?_⟩
  · intro hx
    obtain ⟨y,hy,hyP⟩ := hb hx
    exact ⟨y,hy,h _ _ _ hyP⟩
  · intro hx y hxy hland hhit
    exact h _ _ _ (hw hx y hxy hland hhit)

theorem holds_closed : Closed G (Holds G) := by
  intro r c x hx
  obtain ⟨P,hP,hx⟩ := hx
  exact layer_mono G (fun r c x hx => ⟨P,hP,hx⟩) (hP r c x hx)

theorem layer_holds {r c : Nat} {x : σ} (hx : Layer G (Holds G) r c x) :
    Holds G r c x := by
  let Q : Inv σ := fun a b y => Holds G a b y ∨ Layer G (Holds G) a b y
  refine ⟨Q, ?_, Or.inr hx⟩
  intro a b y hy
  exact layer_mono G (fun _ _ _ h => Or.inl h)
    (hy.elim (holds_closed G a b y) id)

theorem holds_iff_layer {r c : Nat} {x : σ} :
    Holds G r c x ↔ Layer G (Holds G) r c x :=
  ⟨holds_closed G r c x, layer_holds G⟩

/-- The nonstationary part of the proof has at most depth further
half moves before handing over to an existing closed invariant.
The depth decreases even on a zero-charge white move. -/
def Finite : Nat → Inv σ
  | 0 => Holds G
  | n+1 => Layer G (Finite n)

theorem finite_sound (depth : Nat) {r c : Nat} {x : σ}
    (h : Finite G depth r c x) : Holds G r c x := by
  induction depth generalizing r c x with
  | zero => exact h
  | succ n ih =>
    apply layer_holds G
    exact layer_mono G (fun a b y h => ih h) h

theorem finite_complete (depth : Nat) {r c : Nat} {x : σ}
    (h : Holds G r c x) : Finite G depth r c x := by
  induction depth generalizing r c x with
  | zero => exact h
  | succ n ih =>
    exact layer_mono G (fun a b y h => ih h) (holds_closed G r c x h)

theorem inclusive_last {r c : Nat} {x y : σ} (h : Holds G r c x)
    (hr : 0 < r) (hl : G.live x) (hw : ¬ G.black x)
    (hm : G.next x y) (hc : G.hit x y ≤ c) (hfinal : G.land x y = r) :
    G.safe y := by
  have h' := (holds_closed G r c x h).2 hr hl
  have hy : Holds G (r-G.land x y) (c-G.hit x y) y :=
    h'.2 hw y hm (by omega) hc
  exact (holds_closed G _ _ y hy).1

variable {α β : Type}

def Certified (rep : α → σ → Prop) (depth r c : Nat) (a : α) : Prop :=
  ∀ x, rep a x → Finite G depth r c x

/-- Refinements may overlap. Only coverage is essential. The choice of
response belongs to the observed state, not the coarse class. -/
theorem observation_split (rep : α → σ → Prop) (a : α)
    (refine : β → α) (depth r c : Nat)
    (cover : ∀ x, rep a x → ∃ b, rep (refine b) x)
    (check : ∀ b, Certified G rep depth r c (refine b)) :
    Certified G rep depth r c a := by
  intro x hx
  obtain ⟨b,hb⟩ := cover x hx
  exact check b x hb

theorem black_layer (rep : α → σ → Prop) (a : α) (depth r c : Nat)
    (turn : ∀ x, rep a x → G.black x)
    (safe : ∀ x, rep a x → G.safe x)
    (reply : ∀ x, rep a x → 0 < r → G.live x →
      ∃ (y : σ) (b : α), G.next x y ∧ rep b y ∧ Certified G rep depth r c b) :
    Certified G rep (depth+1) r c a := by
  intro x hx
  refine ⟨safe x hx,?_⟩
  intro hr hl
  refine ⟨?_,fun h => False.elim (h (turn x hx))⟩
  intro _
  obtain ⟨y,b,hy,hrep,hcert⟩ := reply x hx hr hl
  exact ⟨y,hy,hcert y hrep⟩

theorem white_layer (rep : α → σ → Prop) (a : α) (depth r c : Nat)
    (turn : ∀ x, rep a x → ¬ G.black x)
    (safe : ∀ x, rep a x → G.safe x)
    (respond : ∀ x, rep a x → 0 < r → G.live x →
      ∀ y, G.next x y → G.land x y ≤ r → G.hit x y ≤ c →
      ∃ b, rep b y ∧
        Certified G rep depth (r-G.land x y) (c-G.hit x y) b) :
    Certified G rep (depth+1) r c a := by
  intro x hx
  refine ⟨safe x hx,?_⟩
  intro hr hl
  refine ⟨fun h => False.elim (turn x hx h),?_⟩
  intro _ y hxy hland hhit
  obtain ⟨b,hb,hcert⟩ := respond x hx hr hl y hxy hland hhit
  exact hcert y hb

/-- Two-ply bridge: choose a black move after observing the refined state,
then enumerate EVERY affordable white move, including a zero-charge wait.
No common black move across the refined classes is needed. -/
theorem adaptive_pair (rep : α → σ → Prop) (a : α) (r c : Nat)
    (turn : ∀ x, rep a x → G.black x)
    (safe : ∀ x, rep a x → G.safe x)
    (bridge : ∀ x, rep a x → 0 < r → G.live x →
      ∃ y, G.next x y ∧ G.safe y ∧ ¬ G.black y ∧
        (G.live y → ∀ z, G.next y z → G.land y z ≤ r → G.hit y z ≤ c →
          Holds G (r-G.land y z) (c-G.hit y z) z)) :
    Certified G rep 0 r c a := by
  intro x hx
  apply finite_sound G 2
  refine ⟨safe x hx,?_⟩
  intro hr hl
  refine ⟨?_,fun h => False.elim (h (turn x hx))⟩
  intro _
  obtain ⟨y,hy,hs,hw,hnext⟩ := bridge x hx hr hl
  refine ⟨y,hy,hs,?_⟩
  intro _ hl
  exact ⟨fun h => False.elim (hw h),fun _ => hnext hl⟩

end BlackAdaptive

#print axioms BlackAdaptive.layer_mono
#print axioms BlackAdaptive.holds_closed
#print axioms BlackAdaptive.layer_holds
#print axioms BlackAdaptive.finite_sound
#print axioms BlackAdaptive.finite_complete
#print axioms BlackAdaptive.inclusive_last
#print axioms BlackAdaptive.observation_split
#print axioms BlackAdaptive.black_layer
#print axioms BlackAdaptive.white_layer
#print axioms BlackAdaptive.adaptive_pair

namespace BlackAdaptive
variable {σ : Type} (G : Rules σ)

/-- New closed sets may also hand off to any previously certified set. -/
theorem extend_closed (P : Inv σ)
    (step : ∀ r c x, P r c x →
      Layer G (fun r c x => Holds G r c x ∨ P r c x) r c x) :
    ∀ r c x, P r c x → Holds G r c x := by
  let Q : Inv σ := fun r c x => Holds G r c x ∨ P r c x
  have hc : Closed G Q := by
    intro r c x hx
    rcases hx with h | h
    · exact layer_mono G (fun _ _ _ a => Or.inl a)
        (holds_closed G r c x h)
    · exact step r c x h
  intro r c x hx
  exact ⟨Q,hc,Or.inr hx⟩

/-- A black-to-move intermediate state may choose its successor after
observing all of the actual board, not only the abstract node. -/
def BlackBridge (P : Inv σ) (r c : Nat) (x : σ) : Prop :=
  G.safe x ∧ G.black x ∧
    (0 < r → G.live x → ∃ y, G.next x y ∧ P r c y)

/-- A finite graph of White-to-move abstract states can survive arbitrary
unbudgeted waiting moves. Each move changing the abstraction may instead
hand off to a separately established invariant. -/
theorem cyclic_pair (P : Inv σ)
    (step : ∀ r c x, P r c x →
      G.safe x ∧ ¬ G.black x ∧
      (0 < r → G.live x → ∀ y, G.next x y →
        G.land x y ≤ r → G.hit x y ≤ c →
        Holds G (r-G.land x y) (c-G.hit x y) y ∨
        BlackBridge G P (r-G.land x y) (c-G.hit x y) y)) :
    ∀ r c x, P r c x → Holds G r c x := by
  let Q : Inv σ := fun r c x => P r c x ∨ BlackBridge G P r c x
  have hQ : ∀ r c x, Q r c x →
      Layer G (fun r c x => Holds G r c x ∨ Q r c x) r c x := by
    intro r c x h
    rcases h with hp | hb
    · obtain ⟨hs,hw,hn⟩ := step r c x hp
      refine ⟨hs,?_⟩
      intro hr hl
      refine ⟨fun h => False.elim (hw h),?_⟩
      intro _ y hxy hland hhit
      exact (hn hr hl y hxy hland hhit).elim Or.inl
        (fun h => Or.inr (Or.inr h))
    · obtain ⟨hs,hb,hr⟩ := hb
      refine ⟨hs,?_⟩
      intro hn hl
      refine ⟨?_,fun h => False.elim (h hb)⟩
      intro _
      obtain ⟨y,hxy,hy⟩ := hr hn hl
      exact ⟨y,hxy,Or.inr (Or.inl hy)⟩
  intro r c x hp
  exact extend_closed G Q hQ r c x (Or.inl hp)

section Prune

variable {α β : Type}

/-! Finite elimination of post-black nodes. Each node has a finite list
of white wait outcomes and a Boolean array of legal black responses
back into that component. A "good" node additionally passed all
non-wait branches. Geometry is an external input. -/

def prune (good : α → Bool) (outcomes : α → List β)
    (reply : β → α → Bool) (V : List α) : List α :=
  V.filter (fun x => good x &&
    (outcomes x).all (fun u => V.any (reply u)))

def Stable (good : α → Bool) (outcomes : α → List β)
    (reply : β → α → Bool) (V : List α) : Prop :=
  ∀ x ∈ V, good x = true ∧
    ∀ u ∈ outcomes x, ∃ y ∈ V, reply u y = true

theorem prune_subset (good : α → Bool) (outcomes : α → List β)
    (reply : β → α → Bool) (V : List α) :
    prune good outcomes reply V ⊆ V := by
  intro x hx
  exact (List.mem_filter.mp hx).1

theorem stable_survives (good : α → Bool) (outcomes : α → List β)
    (reply : β → α → Bool) {V S : List α}
    (hS : Stable good outcomes reply S) (hsub : S ⊆ V) :
    S ⊆ prune good outcomes reply V := by
  intro x hx
  apply List.mem_filter.mpr
  refine ⟨hsub hx,?_⟩
  obtain ⟨hg,hr⟩ := hS x hx
  simp only [Bool.and_eq_true, hg, true_and, List.all_eq_true, List.any_eq_true]
  intro u hu
  obtain ⟨y,hy,hr⟩ := hr u hu
  exact ⟨y,hsub hy,hr⟩

theorem stable_of_fixed (good : α → Bool) (outcomes : α → List β)
    (reply : β → α → Bool) (V : List α)
    (fixed : prune good outcomes reply V = V) : Stable good outcomes reply V := by
  intro x hx
  have hp : x ∈ prune good outcomes reply V := by rwa [fixed]
  have h := (List.mem_filter.mp hp).2
  simpa only [Bool.and_eq_true,List.all_eq_true,List.any_eq_true] using h

def iteratePrune (good : α → Bool) (outcomes : α → List β)
    (reply : β → α → Bool) : Nat → List α → List α
  | 0, V => V
  | n+1,V => prune good outcomes reply (iteratePrune good outcomes reply n V)

theorem survives_iterations (good : α → Bool) (outcomes : α → List β)
    (reply : β → α → Bool) {V S : List α}
    (stable : Stable good outcomes reply S) (sub : S ⊆ V) (n : Nat) :
    S ⊆ iteratePrune good outcomes reply n V := by
  induction n with
  | zero => exact sub
  | succ n ih => exact stable_survives good outcomes reply stable ih

/-- A validated fixed point contains every stable subset of the original
candidate list. This does not claim that the initial candidate list
contains every legal chess board or black move. -/
theorem greatest_restricted (good : α → Bool) (outcomes : α → List β)
    (reply : β → α → Bool) (V : List α) (n : Nat)
    (fixed : prune good outcomes reply (iteratePrune good outcomes reply n V) =
      iteratePrune good outcomes reply n V) :
    Stable good outcomes reply (iteratePrune good outcomes reply n V) ∧
    ∀ S, S ⊆ V → Stable good outcomes reply S →
      S ⊆ iteratePrune good outcomes reply n V := by
  refine ⟨stable_of_fixed good outcomes reply _ fixed,?_⟩
  intro S hs h
  exact survives_iterations good outcomes reply h hs n

end Prune
end BlackAdaptive

#print axioms BlackAdaptive.extend_closed
#print axioms BlackAdaptive.cyclic_pair
#print axioms BlackAdaptive.prune_subset
#print axioms BlackAdaptive.stable_survives
#print axioms BlackAdaptive.stable_of_fixed
#print axioms BlackAdaptive.survives_iterations
#print axioms BlackAdaptive.greatest_restricted

namespace BlackAdaptive
variable {σ : Type} (G : Rules σ)

/-- Exact form of a finite safety horizon, ignoring the landing budget. -/
def Horizon : Nat → σ → Prop
  | 0 => fun _ => True
  | n+1 => fun x => G.safe x ∧
      (G.live x →
        (G.black x → ∃ y, G.next x y ∧ Horizon n y) ∧
        (¬ G.black x → ∀ y, G.next x y → Horizon n y))

/-- If the budget cannot expire in a finite horizon, a budget certificate
gives the corresponding unbudgeted finite invariant. This is a sufficient
bridge to the shape of R2.H2; the actual chess-rule interpretation of
safe/live/next and the large initial budget proof remain separate. -/
theorem horizon_of_holds
    (land1 : ∀ x y, G.next x y → G.land x y ≤ 1)
    (hit1 : ∀ x y, G.next x y → G.hit x y ≤ 1)
    (n r c : Nat) (x : σ) (hr : n ≤ r) (hc : n ≤ c)
    (h : Holds G r c x) : Horizon G n x := by
  induction n generalizing r c x with
  | zero => trivial
  | succ n ih =>
    have step := holds_closed G r c x h
    refine ⟨step.1,?_⟩
    intro hl
    obtain ⟨hb,hw⟩ := step.2 (by omega) hl
    refine ⟨?_,?_⟩
    · intro hturn
      obtain ⟨y,hxy,hy⟩ := hb hturn
      exact ⟨y,hxy,ih r c y (by omega) (by omega) hy⟩
    · intro hturn y hxy
      have ha := land1 x y hxy
      have hb := hit1 x y hxy
      have hm := hw hturn y hxy (by omega) (by omega)
      exact ih _ _ y (by omega) (by omega) hm

end BlackAdaptive

/-! The finite observation cover actually used after the third e6
capture, with the rook on a8. Square IDs are 0..31 on the exterior,
i.e. subtracted by 32 from the C++ IDs. Only these Boolean masks are
formalized; the positive chess-search entries are external premises. -/
namespace E6Observation

def knightOK (n : Fin 32) : Prop := n.val ≠ 4 ∧ n.val ≠ 6
def bishopOK (b : Fin 32) : Prop := b.val ≠ 0 ∧ b.val ≠ 6 ∧ b.val ≠ 15
def pairOK (n b : Fin 32) : Prop :=
  (n.val = 4 ∧ (b.val = 0 ∨ b.val = 6 ∨ b.val = 15)) ∨
  (n.val = 6 ∧ (b.val = 0 ∨ b.val = 15))

/-- Every distinct exterior knight and bishop pair is covered by one
of the two verified one-piece masks or the five residual pair entries.
In the bishop branch we use the particular original light bishop. -/
theorem cover (n b : Fin 32) (distinct : n ≠ b) :
    knightOK n ∨ bishopOK b ∨ pairOK n b := by
  by_cases hn : knightOK n
  · exact Or.inl hn
  by_cases hb : bishopOK b
  · exact Or.inr (Or.inl hb)
  right
  right
  unfold knightOK at hn
  unfold bishopOK at hb
  unfold pairOK
  have hval : n.val ≠ b.val := fun e => distinct (Fin.ext e)
  omega

theorem combine {σ : Type} (G : BlackAdaptive.Rules σ)
    (n b : Fin 32) (distinct : n ≠ b) (x : σ) (r c : Nat)
    (oneKnight : knightOK n → BlackAdaptive.Holds G r c x)
    (oneBishop : bishopOK b → BlackAdaptive.Holds G r c x)
    (twoPieces : pairOK n b → BlackAdaptive.Holds G r c x) :
    BlackAdaptive.Holds G r c x := by
  rcases cover n b distinct with h | h | h
  · exact oneKnight h
  · exact oneBishop h
  · exact twoPieces h

end E6Observation
#print axioms BlackAdaptive.horizon_of_holds
#print axioms E6Observation.cover
#print axioms E6Observation.combine
