import ChessTwentyMinimum

/-! Classification of minimum-size first-reply policies under the 160 proved opening inequalities. -/
namespace ChessReplyPolicies
open ChessPawnRepairs ChessOpeningValueTable ChessTwentyMinimum
abbrev Policy := Opening → Opening
private def knight : Opening := 2
private abbrev Exception := Option (File × Opening)
private def lossAt (e : Exception) (u : Opening) : Opening :=
  match e with
  | none => knight
  | some (f,v) => if u = s f then v else knight

/-- Cells that must be wins for White when the proposed losing reply is chosen in each row. -/
private def forced (e : Exception) (u v : Opening) : Prop :=
  match e with
  | none => u = knight ∧ ∃ f, v = d f
  | some (f,z) => (u = knight ∧ ∃ g, g ≠ f ∧ v = d g) ∨ (u = z ∧ v = d f) ∨
      ∃ g, z = d g ∧ u = s g ∧ v = s f
private instance (e : Exception) (u v : Opening) : Decidable (forced e u v) := by
  unfold forced; split <;> infer_instance

private def Form (e : Exception) : Prop :=
  (∀ u : Opening, ¬forced e u (lossAt e u)) ∧ ∀ (f : File) (u : Opening),
    (lossAt e u = d f → forced e (s f) u) ∧ (lossAt e (s f) = u → forced e u (d f))
private instance (e : Exception) : Decidable (Form e) := by unfold Form; infer_instance

private theorem ordinary : Form none := by decide +kernel
-- Eight independently reduced, bounded sets of twenty possible exceptions.
set_option maxHeartbeats 3200000 in
private theorem cases0 : ∀ v : Opening, Form (some (0,v)) := by decide +kernel
set_option maxHeartbeats 3200000 in
private theorem cases1 : ∀ v : Opening, Form (some (1,v)) := by decide +kernel
set_option maxHeartbeats 3200000 in
private theorem cases2 : ∀ v : Opening, Form (some (2,v)) := by decide +kernel
set_option maxHeartbeats 3200000 in
private theorem cases3 : ∀ v : Opening, Form (some (3,v)) := by decide +kernel
set_option maxHeartbeats 3200000 in
private theorem cases4 : ∀ v : Opening, Form (some (4,v)) := by decide +kernel
set_option maxHeartbeats 3200000 in
private theorem cases5 : ∀ v : Opening, Form (some (5,v)) := by decide +kernel
set_option maxHeartbeats 3200000 in
private theorem cases6 : ∀ v : Opening, Form (some (6,v)) := by decide +kernel
set_option maxHeartbeats 3200000 in
private theorem cases7 : ∀ v : Opening, Form (some (7,v)) := by decide +kernel
private theorem shape (e : Exception) : Form e := by
  rcases e with _ | ⟨f,v⟩
  · exact ordinary
  · fin_cases f
    · exact cases0 v
    · exact cases1 v
    · exact cases2 v
    · exact cases3 v
    · exact cases4 v
    · exact cases5 v
    · exact cases6 v
    · exact cases7 v

private theorem counter (π : Policy) (e : Exception) (free : ∀ u, ¬forced e u (π u)) :
    ∃ a : Table, Compatible a ∧ (∀ u, a u (π u) ≤ 1) ∧ (∀ u, ∃ v, a u v = 0) := by
  classical
  let a : Table := fun u v => if lossAt e u = v then 0 else if forced e u v then 2 else 1
  have win {u v} (h : forced e u v) : a u v = 2 := by
    have ne : lossAt e u ≠ v := by rintro rfl; exact (shape e).1 u h
    simp [a,ne,h]
  refine ⟨a,⟨?_,?_⟩,?_,?_⟩
  · intro u v; dsimp [a]; split <;> (try split) <;> decide
  · intro f u
    obtain ⟨left,right⟩ := (shape e).2 f u
    by_cases h : lossAt e u = d f
    · rw [win (left h)]; omega
    by_cases k : lossAt e (s f) = u
    · rw [win (right k)]; omega
    simp only [a,if_neg h,if_neg k]; split <;> split <;> decide
  · intro u
    dsimp [a]; rw [if_neg (free u)]; split <;> decide
  · intro u; exact ⟨lossAt e u,by simp [a]⟩

private theorem distinct : Function.Injective d := by decide +kernel
private theorem separate : ∀ f g : File, s f ≠ d g := by decide +kernel

/-- For every other first-reply policy an explicit abstract score table permits Black to win from every first move. -/
theorem otherPolicy (π : Policy) (other : ¬∃ f : File, ∀ u, π u = d f) :
    ∃ a : Table, Compatible a ∧ (∀ u, a u (π u) ≤ 1) ∧ (∀ u, ∃ v, a u v = 0) := by
  classical
  by_cases hit : ∃ f : File, π knight = d f
  · obtain ⟨f,hf⟩ := hit
    have different : ∃ u : Opening, π u ≠ d f := by by_contra! h; exact other ⟨f,h⟩
    obtain ⟨v,hv⟩ := different
    have finish (z : Opening) (bad : π z ≠ d f) (guard : ∀ g : File, z = d g → π (s g) ≠ s f) :
        ∃ a : Table, Compatible a ∧ (∀ u, a u (π u) ≤ 1) ∧ (∀ u, ∃ w, a u w = 0) := by
      apply counter π (some (f,z))
      intro u h
      rcases h with ⟨rfl,g,ne,eq⟩ | ⟨rfl,eq⟩ | ⟨g,ze,rfl,eq⟩
      · exact ne (distinct (eq.symm.trans hf))
      · exact bad eq
      · exact guard g ze eq
    by_cases guard : ∀ g : File, v = d g → π (s g) ≠ s f
    · exact finish v hv guard
    · push Not at guard
      obtain ⟨g,_,eq⟩ := guard
      apply finish (s g)
      · simpa only [eq] using separate f f
      · intro t h; exact (separate g t h).elim
  · apply counter π none
    rintro u ⟨rfl,f,h⟩
    exact hit ⟨f,h⟩

theorem classification (π : Policy) :
    (∀ a : Table, Compatible a → (∀ u, a u (π u) ≤ 1) → DrawTable a) ↔
    ∃ f : File, ∀ u, π u = d f := by
  classical
  constructor
  · intro sufficient
    by_contra h
    obtain ⟨a,ok,holds,loss⟩ := otherPolicy π h
    obtain ⟨⟨u,good⟩,_⟩ := sufficient a ok holds
    obtain ⟨v,bad⟩ := loss u
    have := good v; omega
  · rintro ⟨f,h⟩ a ok holds
    apply twentySuffice ok f
    intro p hp
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hp
    simpa only [h u] using holds u

#print axioms otherPolicy
#print axioms classification
end ChessReplyPolicies
