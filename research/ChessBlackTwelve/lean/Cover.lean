import Std

/-! A finite material-count certificate for the existence of an evasion.
Each candidate is a distinct label for a possible black reply (or for
being out of check already). Each actual exterior attacker contributes
a list of candidates it could invalidate. The geometry is external.
Counting duplicate attacks is conservative. -/
namespace BlackFourCaptures

structure ThreatGroup (α : Type) where
  allowance : Nat
  perPiece : Nat
  attacks : List (List α)
  cardinal : attacks.length ≤ allowance
  individual : ∀ a ∈ attacks, a.length ≤ perPiece

theorem length_flatten_le_mul {α : Type} (L : List (List α))
    (m : Nat) (h : ∀ a ∈ L, a.length ≤ m) :
    L.flatten.length ≤ L.length * m := by
  induction L with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht : ∀ x ∈ xs, x.length ≤ m := by
      intro x hx
      exact h x (by simp [hx])
    have hh := ih ht
    simpa [List.flatten_cons, List.length_append, Nat.succ_mul, Nat.add_comm] using
      Nat.add_le_add ha hh

theorem group_bound {α : Type} (g : ThreatGroup α) :
    g.attacks.flatten.length ≤ g.allowance * g.perPiece := by
  exact Nat.le_trans (length_flatten_le_mul _ _ g.individual)
    (Nat.mul_le_mul_right _ g.cardinal)

def union {α : Type} (groups : List (ThreatGroup α)) : List α :=
  groups.flatMap (fun g => g.attacks.flatten)

def budget {α : Type} (groups : List (ThreatGroup α)) : Nat :=
  (groups.map (fun g => g.allowance * g.perPiece)).sum

theorem union_bound {α : Type} (groups : List (ThreatGroup α)) :
    (union groups).length ≤ budget groups := by
  induction groups with
  | nil => simp [union, budget]
  | cons g gs ih =>
    simpa [union, budget] using Nat.add_le_add (group_bound g) ih

/-- If the sum of maximum coverage capacities is too small, at least
one distinct candidate is not in the union of possible attacks. -/
theorem exists_uncovered {α : Type} (candidates : List α)
    (distinct : candidates.Nodup) (groups : List (ThreatGroup α))
    (bound : budget groups < candidates.length) :
    ∃ c ∈ candidates, c ∉ union groups := by
  classical
  apply Classical.byContradiction
  intro h
  have sub : candidates ⊆ union groups := by
    intro c hc
    exact Classical.byContradiction (fun hu => h ⟨c, hc, hu⟩)
  exact (Nat.not_lt_of_ge (Nat.le_trans
    (distinct.length_le_of_subset sub) (union_bound groups))) bound

/-- The selected candidate is legal, assuming the attack list contains
every invalid candidate. This is the geometry/model interface. -/
theorem exists_legal {α : Type} (candidates : List α)
    (distinct : candidates.Nodup) (groups : List (ThreatGroup α))
    (legal : α → Prop)
    (covers : ∀ c ∈ candidates, ¬ legal c → c ∈ union groups)
    (bound : budget groups < candidates.length) :
    ∃ c ∈ candidates, legal c := by
  obtain ⟨c, hc, hu⟩ := exists_uncovered candidates distinct groups bound
  exact ⟨c, hc, Classical.byContradiction (fun h => hu (covers c hc h))⟩

/-! Exhaustive finite cover search with an explicit slot for each
available attacker. A slot contains all relaxed attack sets of that
piece, including the empty set if the piece need not be present. -/
variable {α : Type}

inductive Allowed : List (List (List α)) → List (List α) → Prop
  | nil : Allowed [] []
  | cons {options : List (List α)} {other : List (List (List α))}
      {a : List α} {rest : List (List α)} :
      a ∈ options → Allowed other rest →
      Allowed (options :: other) (a :: rest)

def search [DecidableEq α] :
    List (List (List α)) → List α → Bool
  | [], candidates => candidates.isEmpty
  | options :: other, candidates =>
      options.any (fun a =>
        search other (candidates.filter (fun c => !a.contains c)))

/-- Every actual covering arrangement is found by the unpruned
search. No disjointness of exterior attackers' cells is required. -/
theorem search_complete [DecidableEq α]
    {slots : List (List (List α))} {actual : List (List α)}
    (choice : Allowed slots actual) (candidates : List α)
    (all : candidates ⊆ actual.flatten) :
    search slots candidates = true := by
  induction choice generalizing candidates with
  | nil =>
    cases candidates with
    | nil => rfl
    | cons c cs => exact False.elim (by simpa using all (List.mem_cons_self ..))
  | @cons options other a rest ha hrest ih =>
    unfold search
    rw [List.any_eq_true]
    refine ⟨a, ha, ih _ ?_⟩
    intro c hc
    have hc' : c ∈ candidates ∧ c ∉ a := by simpa using hc
    have hs : c ∈ a ++ rest.flatten := by
      simpa using all hc'.1
    exact (List.mem_append.mp hs).resolve_left hc'.2

/-- A negative exhaustive cover test certifies the existence of
at least one legal evasion, if every illegal candidate is attacked. -/
theorem legal_of_search_false [DecidableEq α]
    {slots : List (List (List α))} {actual : List (List α)}
    (choice : Allowed slots actual) (candidates : List α)
    (negative : search slots candidates = false)
    (legal : α → Prop)
    (covers : ∀ c ∈ candidates, ¬ legal c → c ∈ actual.flatten) :
    ∃ c ∈ candidates, legal c := by
  classical
  apply Classical.byContradiction
  intro h
  have sub : candidates ⊆ actual.flatten := by
    intro c hc
    exact covers c hc (fun yes => h ⟨c, hc, yes⟩)
  have yes := search_complete choice candidates sub
  rw [negative] at yes
  contradiction

variable {β : Type}

/-- Selecting one slot and retaining all the other slots. -/
def picks : List β → List (β × List β)
  | [] => []
  | x :: xs => (x,xs) :: (picks xs).map (fun (y,ys) => (y,x::ys))

theorem picks_length {xs : List β} {x : β} {ys : List β}
    (h : (x,ys) ∈ picks xs) : ys.length + 1 = xs.length := by
  induction xs generalizing x ys with
  | nil => simp [picks] at h
  | cons a rest ih =>
    simp only [picks, List.mem_cons, Prod.mk.injEq, List.mem_map] at h
    rcases h with ⟨_,rfl⟩ | ⟨⟨b,bs⟩,hb,he⟩
    · simp
    · obtain ⟨rfl,rfl⟩ := he
      have hh := ih hb
      simp only [List.length_cons]
      omega

theorem pivot_choice {slots : List (List (List α))} {actual : List (List α)}
    (choice : Allowed slots actual) {c : α} (hc : c ∈ actual.flatten) :
    ∃ (o : List (List α)) (r : List (List (List α))) (a : List α)
      (rest : List (List α)), (o,r) ∈ picks slots ∧ a ∈ o ∧ c ∈ a ∧
      Allowed r rest ∧ ∀ x ∈ actual.flatten, x ∉ a → x ∈ rest.flatten := by
  induction choice with
  | nil => simp at hc
  | @cons opts other head tail hhead htail ih =>
    simp only [List.flatten_cons, List.mem_append] at hc
    rcases hc with h | h
    · refine ⟨opts,other,head,tail,by simp [picks],hhead,h,htail,?_⟩
      intro x hx hn
      simpa only [List.flatten_cons, List.mem_append, hn, false_or] using hx
    · obtain ⟨o,r,a,rest,hp,ha,hc,hal,hs⟩ := ih h
      refine ⟨o,opts::r,a,head::rest,?_,ha,hc,.cons hhead hal,?_⟩
      · simp only [picks, List.mem_cons, List.mem_map]
        exact Or.inr ⟨(o,r),hp,rfl⟩
      · intro x hx hn
        simp only [List.flatten_cons,List.mem_append] at hx ⊢
        exact hx.imp id (fun hx => hs x hx hn)

/-- Choosing a still uncovered candidate as the pivot avoids searching
all permutations of pieces unrelated to the pivot. -/
def pivotSearch [DecidableEq α] :
    Nat → List (List (List α)) → List α → Bool
  | _,_,[] => true
  | 0,_,_::_ => false
  | f+1,slots,c::cs =>
    (picks slots).any (fun (o,r) =>
      o.any (fun a => a.contains c &&
        pivotSearch f r (cs.filter (fun x => !a.contains x))))

theorem pivot_complete [DecidableEq α] (fuel : Nat)
    {slots : List (List (List α))} {actual : List (List α)}
    (choice : Allowed slots actual) (len : slots.length ≤ fuel)
    (candidates : List α) (all : candidates ⊆ actual.flatten) :
    pivotSearch fuel slots candidates = true := by
  induction fuel generalizing slots actual candidates with
  | zero =>
    cases candidates with
    | nil => rfl
    | cons c cs =>
      obtain ⟨_,_,_,_,hp,_,_,_,_⟩ := pivot_choice choice (all (List.mem_cons_self ..))
      have hh := picks_length hp
      omega
  | succ f ih =>
    cases candidates with
    | nil => rfl
    | cons c cs =>
      obtain ⟨o,r,a,rest,hp,ha,hc,hal,hs⟩ :=
        pivot_choice choice (all (List.mem_cons_self ..))
      have hlen := picks_length hp
      simp only [pivotSearch, List.any_eq_true]
      refine ⟨(o,r), hp, a,ha, ?_⟩
      simp only [Bool.and_eq_true]
      refine ⟨by simpa using hc,?_⟩
      apply ih hal (by omega)
      intro x hx
      simp only [List.mem_filter,List.contains_eq_mem, Bool.not_eq_true', decide_eq_false_iff_not] at hx
      exact hs x (all (List.mem_cons_of_mem _ hx.1)) hx.2

theorem legal_of_pivot_false [DecidableEq α]
    {slots : List (List (List α))} {actual : List (List α)}
    (choice : Allowed slots actual) (candidates : List α)
    (negative : pivotSearch slots.length slots candidates = false)
    (legal : α → Prop)
    (covers : ∀ c ∈ candidates, ¬ legal c → c ∈ actual.flatten) :
    ∃ c ∈ candidates, legal c := by
  classical
  apply Classical.byContradiction
  intro h
  have sub : candidates ⊆ actual.flatten := by
    intro c hc
    exact covers c hc (fun yes => h ⟨c,hc,yes⟩)
  have yes := pivot_complete slots.length choice (Nat.le_refl _) candidates sub
  rw [negative] at yes
  contradiction

end BlackFourCaptures

#print axioms BlackFourCaptures.length_flatten_le_mul
#print axioms BlackFourCaptures.group_bound
#print axioms BlackFourCaptures.union_bound
#print axioms BlackFourCaptures.exists_uncovered
#print axioms BlackFourCaptures.exists_legal

#print axioms BlackFourCaptures.search_complete
#print axioms BlackFourCaptures.legal_of_search_false
#print axioms BlackFourCaptures.picks_length
#print axioms BlackFourCaptures.pivot_choice
#print axioms BlackFourCaptures.pivot_complete
#print axioms BlackFourCaptures.legal_of_pivot_false
