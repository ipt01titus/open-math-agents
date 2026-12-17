import A268084Parity
import A268084Seven

/-!
# An additional restriction for the parity conjecture

For a binary word with even letter totals and no mixed square, either there
are at most two runs or exactly four odd runs. In the latter case all
even-even prefix vertices lie on the first and last runs, and pure types
in the internal runs compensate for the two separate endpoints.

Trimming to the offending residue class gives the stronger parity bound
for all words with at most three copies of either letter, and all words
without a mixed square.
-/

namespace Extremal.Parity
open OMA.S_oeis_a268084 AbelianSquareObstruction

theorem has_mixed {w : Word} {s : Multiset Bool} (h : s ∈ mt w) : mixed w := by
  obtain ⟨⟨u,hu,rfl⟩,hf,ht⟩ := h
  exact ⟨u,hu,hf,ht⟩

theorem no_reverse {w : Word} (hn : ¬mixed w) : ¬mixed w.reverse := by
  rintro ⟨u,⟨hi,s⟩,hf,ht⟩
  have i := hi.reverse
  rw [List.reverse_reverse] at i
  exact hn ⟨_,⟨i,reverse_square s⟩,by simpa using hf,by simpa using ht⟩

theorem odd_middle {w : Word} {a : Bool} {x y z t : ℕ}
    (hn : ¬mixed w) (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (hi : fourB a x y z t <:+: w) : y%2=1 := by
  by_contra! even
  have i : fourB a 1 y 1 0 <:+: w := by
    refine List.IsInfix.trans ?_ hi
    refine ⟨R a (x-1),R a (z-1) ++ R (!a) t,?_⟩
    have p : R a (x-1) ++ R a 1 = R a x := by
      unfold R
      rw [←List.replicate_add]
      congr 1
      omega
    have q : R a 1 ++ R a (z-1) = R a z := by
      unfold R
      rw [←List.replicate_add]
      congr 1
      omega
    rw [fourB,fourB,show R (!a) 0=[] by rfl,List.append_nil]
    simp only [List.append_assoc]
    rw [←List.append_assoc,p,←List.append_assoc (R a 1),q]
  exact hn (has_mixed (witnessB hy (by omega) (by omega) (by omega) i))

theorem four_restriction {w : Word} {a : Bool} {x y z t : ℕ}
    (hn : ¬mixed w) (hy : 0<y) (hz : 0<z) (ht : 0<t)
    (hi : fourB a x y z t <:+: w) : x < z := by
  by_contra! high
  have i := (trimB (a:=a) (z:=z) (y:=y) high (show y%2 ≤ t by omega)).trans hi
  exact hn (has_mixed (witnessB (e:=y%2) hy (by omega) (by omega) hz i))

theorem five_mixed {w : Word} {a : Bool} {x y z t u : ℕ}
    (hx : 0<x) (hy : 0<y) (hz : 0<z) (ht : 0<t) (hu : 0<u)
    (hi : row a x y z t u <:+: w) : mixed w := by
  by_contra h
  have i : fourB (!a) y z t u <:+: w :=
    List.IsInfix.trans ⟨R a x,[],by simp [fourB,row]⟩ hi
  have j : fourB (!a) t z y x <:+: w.reverse :=
    List.IsInfix.trans ⟨R a u,[],by simp [fourB,row,R]⟩ hi.reverse
  have := four_restriction h hz ht hu i
  have := four_restriction (no_reverse h) hz hy hx j
  omega

-- Adapted from AbelianUnaryCenter.split_run in A268084Rigidity.
theorem split_lead (a : Bool) (u : Word) :
    ∃ x v, 0<x ∧ a::u = R a x ++ v ∧ (v=[] ∨ ∃ s, v=(!a)::s) := by
  induction u with
  | nil => exact ⟨1,[],by decide,by simp [R],Or.inl rfl⟩
  | cons b u ih =>
    by_cases h : b=a
    · subst b
      obtain ⟨x,v,hx,hv,ht⟩ := ih
      exact ⟨x+1,v,by omega,by simpa [R,List.replicate_succ] using congrArg (List.cons a) hv,ht⟩
    · have hb : b = !a := by cases a <;> cases b <;> simp_all
      exact ⟨1,b::u,by decide,by simp [R],Or.inr ⟨u,by rw [hb]⟩⟩

theorem consecutive (x y : ℕ) :
    hit x y + hit (x+1) y ≤ 1 ∧ hit x y + hit x (y+1) ≤ 1 := by
  unfold hit
  split_ifs <;> omega

theorem half_visits (x y : ℕ) (w : Word) : visits x y w ≤ w.length/2+1 := by
  induction w using (measure (fun v : Word => v.length)).wf.induction generalizing x y with
  | h w ih =>
    cases w with
    | nil => exact hit_le x y
    | cons a w =>
      have c := consecutive x y
      cases w with
      | nil =>
        cases a <;> simp only [visits,List.length_cons,List.length_nil] <;> omega
      | cons b v =>
        specialize ih v (show v.length < (a::b::v).length by simp)
        cases a <;> cases b <;> simp only [visits,List.length_cons]
        · have := ih (x+1+1) y; omega
        · have := ih (x+1) (y+1); omega
        · have := ih (x+1) (y+1); omega
        · have := ih x (y+1+1); omega

theorem zero_false {y : ℕ} (hy : y%2=1) (x n : ℕ) :
    visits x y (R false n) = 0 := by
  induction n generalizing x with
  | zero => simp [R,visits,hit,hy]
  | succ n ih =>
    rw [R,List.replicate_succ,visits]
    change hit x y + visits (x+1) y (R false n) = 0
    simp [ih,hit,hy]

theorem zero_true {x : ℕ} (hx : x%2=1) (y n : ℕ) :
    visits x y (R true n) = 0 := by
  induction n generalizing y with
  | zero => simp [R,visits,hit,hx]
  | succ n ih =>
    rw [R,List.replicate_succ,visits]
    change hit x y + visits x (y+1) (R true n) = 0
    simp [ih,hit,hx]

theorem two_bound {w : Word} (z : w.count false % 2=0) (o : w.count true % 2=0)
    {a : Bool} {x y : ℕ} (e : w = R a x ++ R (!a) y) :
    visits 0 0 w ≤ numNonequiv w + 1 := by
  have h := two_pure_runs a
    (show R a x <:+: w from ⟨[],R (!a) y,by simp [e]⟩)
    (show R (!a) y <:+: w from ⟨R a x,[],by simp [e]⟩)
  have b := half_visits 0 0 w
  have l : w.length=x+y := by simp [e,R]
  cases a <;> simp [e,R,List.count_replicate] at z o <;> omega

theorem four_visits (a : Bool) {x y : ℕ} (px : x%2=1) (py : y%2=1) (z t : ℕ) :
    visits 0 0 (fourB a x y z t) ≤ x/2 + t/2 + 2 := by
  have b := half_visits 0 0 (R a x)
  have c := split_visits 0 0 (R a x) (R (!a) y)
  have d := split_visits 0 0 (R a x ++ R (!a) y) (R a z)
  let v := R a x ++ R (!a) y ++ R a z
  have e := split_visits 0 0 v (R (!a) t)
  have f := half_visits (v.count false) (v.count true) (R (!a) t)
  cases a
  · have h := zero_true px 0 y
    have i := zero_false py x z
    simp [fourB,v,R,List.count_replicate] at b c d e f h i ⊢
    omega
  · have h := zero_false px 0 y
    have i := zero_true py x z
    simp [fourB,v,R,List.count_replicate] at b c d e f h i ⊢
    omega

theorem four_bound {w : Word} (evenF : w.count false % 2=0)
    (evenT : w.count true % 2=0) (hn : ¬mixed w) {a : Bool} {x y z t : ℕ}
    (hx : 0<x) (hy : 0<y) (hz : 0<z) (ht : 0<t)
    (e : w = fourB a x y z t) : visits 0 0 w ≤ numNonequiv w + 1 := by
  have i : fourB a x y z t <:+: w := ⟨[],[],by simp [e]⟩
  have j : fourB (!a) t z y x <:+: w.reverse :=
    ⟨[],[],by simp [e,fourB,R]⟩
  have s := four_restriction hn hy hz ht i
  have py := odd_middle hn hx hy hz i
  have pz := odd_middle (no_reverse hn) ht hz hy j
  have px : x%2=1 := by
    cases a <;> simp [e,fourB,R,List.count_replicate] at evenF evenT <;> omega
  have q := four_visits a px py z t
  rw [←e] at q
  have lo := two_pure_runs a
    (show R a z <:+: w from ⟨R a x ++ R (!a) y,R (!a) t,by simp [e,fourB]⟩)
    (show R (!a) t <:+: w from ⟨R a x ++ R (!a) y ++ R a z,[],by simp [e,fourB]⟩)
  omega

theorem unary_bound {w : Word} (evenF : w.count false % 2=0)
    (evenT : w.count true % 2=0) (hn : ¬mixed w) :
    visits 0 0 w ≤ numNonequiv w + 1 := by
  by_cases nil : w = []
  · subst w
    simp [visits,hit]
  obtain ⟨a,u,hw⟩ : ∃ a u, w=a::u := by
    cases w with
    | nil => exact False.elim (by contradiction)
    | cons a u => exact ⟨a,u,rfl⟩
  obtain ⟨x,v,hx,e1,t1⟩ := split_lead a u
  rcases t1 with nil1|⟨u2,e2⟩
  · exact two_bound evenF evenT (a:=a) (x:=x) (y:=0) (by simp [hw,e1,nil1,R])
  obtain ⟨y,v2,hy,e3,t2⟩ := split_lead (!a) u2
  rcases t2 with nil2|⟨u3,e4⟩
  · exact two_bound evenF evenT (a:=a) (x:=x) (y:=y) (by simp [hw,e1,e2,e3,nil2])
  simp only [Bool.not_not] at e4
  obtain ⟨z,v3,hz,e5,t3⟩ := split_lead a u3
  rcases t3 with nil3|⟨u4,e6⟩
  · have eq : w = fourB a x y z 0 := by
      simp [hw,e1,e2,e3,e4,e5,nil3,List.append_assoc,fourB,R]
    have py := odd_middle hn hx hy hz (a:=a) (t:=0) ⟨[],[],by simp [eq]⟩
    cases a <;> simp [eq,fourB,R,List.count_replicate] at evenF evenT <;> omega
  obtain ⟨t,v4,ht,e7,t4⟩ := split_lead (!a) u4
  have ew : w=fourB a x y z t ++ v4 := by
    simp [hw,e1,e2,e3,e4,e5,e6,e7,fourB,List.append_assoc]
  rcases t4 with nil4|⟨u5,e8⟩
  · exact four_bound evenF evenT hn hx hy hz ht (a:=a) (by simpa [nil4] using ew)
  simp only [Bool.not_not] at e8
  have i : row a x y z t 1 <:+: w :=
    ⟨[],u5,by simp [ew,e8,fourB,row,R]⟩
  exact (hn (five_mixed hx hy hz ht (by omega) i)).elim

theorem obstruction_mixed {w : Word} (h : obstruction w) : mixed w := by
  by_contra hn
  have := unary_bound h.1 h.2.1 hn
  have := h.2.2.1
  omega

/-- With only two occurrences of the opposite letter, all even-even
vertices lie outside the open interval between those two steps. -/
theorem two_mark_visits (a : Bool) (x y z : ℕ) :
    visits 0 0 (frame a x y z [!a] [!a]) ≤ x/2 + z/2 + 2 := by
  have left := half_visits 0 0 (R a x)
  have sp := split_visits 0 0 (R a x) ((!a) :: (R a y ++ (!a) :: R a z))
  cases a
  · have mid := zero_false (y:=1) rfl x y
    have cut := split_visits x 1 (R false y) (true :: R false z)
    have right := half_visits (x+y) 2 (R false z)
    simp [frame,visits,R,List.count_replicate] at sp mid cut left right ⊢
    omega
  · have mid := zero_true (x:=1) rfl x y
    have cut := split_visits 1 x (R true y) (false :: R true z)
    have right := half_visits 2 (x+y) (R true z)
    simp [frame,visits,R,List.count_replicate] at sp mid cut left right ⊢
    omega

theorem two_mark_bound {w : Word} {a : Bool} {x y z : ℕ}
    (hm : mixed w) (e : w = frame a x y z [!a] [!a]) :
    visits 0 0 w ≤ numNonequiv w + 1 := by
  have v := two_mark_visits a x y z
  rw [←e] at v
  have pm := pos_m hm
  have i : frame a x y z [!a] [!a] <:+: w := ⟨[],[],by simp [e]⟩
  have g : segment w a 1 (max 1 ((y+1)/2)) (min x z + y/2) := by
    refine span (x:=0) (y:=0) i (by simp) (by simp) (by simp) (by simp)
      (by omega) (by omega) (by omega)
  have gain := g.one
  have emp : R (!a) 0 <:+: w := ⟨[],w,by simp [R]⟩
  have first : R a x <:+: w :=
    ⟨[],[!a] ++ R a y ++ [!a] ++ R a z,by simp [e,frame]⟩
  have last : R a z <:+: w :=
    ⟨R a x ++ [!a] ++ R a y ++ [!a],[],by simp [e,frame]⟩
  have := budget a first emp
  have := budget a last emp
  omega

theorem two_mark_form {w : Word} {a : Bool} (h : w.count (!a) = 2) :
    ∃ x y z, w = frame a x y z [!a] [!a] := by
  obtain ⟨x,u,e⟩ := first_mark a w (List.count_pos_iff.mp (by omega))
  have hu : u.count (!a) = 1 := by
    simp [e,R,List.count_replicate] at h
    omega
  obtain ⟨y,v,f⟩ := first_mark a u (List.count_pos_iff.mp (by omega))
  have hv : v.count (!a) = 0 := by
    simp [f,R,List.count_replicate] at hu
    omega
  have eq : v = R a v.length := by
    apply List.eq_replicate_of_mem
    intro c hc
    by_contra he
    have ca : c = !a := by cases a <;> cases c <;> simp_all
    have := List.count_pos_iff.mpr (show (!a) ∈ v from ca ▸ hc)
    omega
  exact ⟨x,y,v.length,by rw [e,f,eq]; simp [frame,R]⟩

theorem obstruction_counts {w : Word} (h : obstruction w) (b : Bool) :
    4 ≤ w.count b := by
  have m := obstruction_mixed h
  have hb : 0 < w.count b := by
    obtain ⟨v,⟨i,_⟩,f,t⟩ := m
    have c := i.count_le b
    have pos := List.count_pos_iff.mpr (show b ∈ v by cases b <;> assumption)
    omega
  have even : w.count b % 2 = 0 := by cases b; exact h.1; exact h.2.1
  by_contra! lt
  obtain ⟨x,y,z,e⟩ := two_mark_form (a:=!b) (w:=w) (by rw [Bool.not_not]; omega)
  have := two_mark_bound m e
  have := h.2.2.1
  omega

theorem alt_count {w : Word} (a : Bool) (ha : alt w) {k : ℕ} (l : w.length = 2*k) :
    w.count a = k := by
  induction k generalizing w with
  | zero =>
    have e : w=[] := by simpa using l
    simp [e]
  | succ k ih =>
    obtain ⟨b,c,v,e⟩ : ∃ b c v, w=b::c::v := by
      cases w with
      | nil => simp at l
      | cons b v =>
        cases v with
        | nil => simp at l; omega
        | cons c v => exact ⟨b,c,v,rfl⟩
    subst w
    have av : alt v := List.IsChain.infix ha ⟨[b,c],[],by simp⟩
    have eq := ih av (by simp only [List.length_cons] at l; omega)
    rw [alt,List.isChain_cons_cons] at ha
    have ne := ha.1
    cases a <;> cases b <;> cases c <;> simp_all

theorem obstruction_not_alt {w : Word} (h : obstruction w) : ¬alt w := by
  intro ha
  have f := h.1
  have t := h.2.1
  have len : w.count false + w.count true = w.length := total w false
  have eq := alt_count false ha (k:=w.length/2) (by omega)
  let k := w.length/4
  have l : w.length=4*k := by unfold k; omega
  have c := obstruction_counts h false
  have pos : 0<k := by omega
  let v := w.take (2*k)
  let u := w.drop (2*k)
  have ev : v.length=2*k := by unfold v; rw [List.length_take]; omega
  have eu : u.length=2*k := by unfold u; rw [List.length_drop]; omega
  have av : alt v := List.IsChain.infix ha (List.take_prefix _ _).isInfix
  have au : alt u := List.IsChain.infix ha (List.drop_suffix _ _).isInfix
  have p : v.Perm u := List.perm_iff_count.mpr fun a =>
    (alt_count a av ev).trans (alt_count a au eu).symm
  apply h.2.2.2.2.2.1
  have s := joined (by omega : 0<v.length) p
  simpa [v,u] using s

theorem mixed_criterion
    (h : ∀ w, obstruction w → mixed w → ¬alt w → (∀ b, 4 ≤ w.count b) → False) :
    ∀ n : ℕ, 1 ≤ n → minDistinct n = n / 4 ∧ minNonequiv n = n / 4 := by
  apply parity_criterion
  intro w bad
  exact h w bad (obstruction_mixed bad) (obstruction_not_alt bad) (obstruction_counts bad)

/-- Remove endpoints outside the offending class until both endpoints
lie in it. Excess is preserved, with the class relabeled if necessary. -/
theorem trim_to_class {w : Word} {x y : ℕ}
    (h : numNonequiv w + 1 < visits x y w) :
    ∃ v : Word, v <:+: w ∧ v.count false % 2 = 0 ∧ v.count true % 2 = 0 ∧
      numNonequiv v + 1 < visits 0 0 v := by
  induction w using (measure (fun v : Word => v.length)).wf.induction generalizing x y with
  | h w ih =>
    have shorter (u : Word) (hu : u <:+: w) (l : u.length < w.length)
        (i j : ℕ) (he : visits x y w = visits i j u) :
        ∃ v : Word, v <:+: w ∧ v.count false % 2 = 0 ∧ v.count true % 2 = 0 ∧
          numNonequiv v + 1 < visits 0 0 v := by
      have := mono hu
      obtain ⟨v,t,p⟩ := @ih u l i j (by omega)
      exact ⟨v,t.trans hu,p⟩
    by_cases first : hit x y = 0
    · cases w with
      | nil => rw [visits,first] at h; omega
      | cons a u =>
        have hi : u <:+: a::u := ⟨[a],[],by simp⟩
        cases a
        · exact shorter u hi (by simp) (x+1) y (by rw [visits,first,Nat.zero_add])
        · exact shorter u hi (by simp) x (y+1) (by rw [visits,first,Nat.zero_add])
    by_cases last : hit (x+w.count false) (y+w.count true) = 0
    · obtain ⟨u,a,e⟩ : ∃ u a, w = u ++ [a] := by
        induction w using List.reverseRecOn with
        | nil => simp at last; contradiction
        | append_singleton u a _ => exact ⟨u,a,rfl⟩
      subst w
      have sp := split_visits x y u [a]
      refine shorter u ⟨[],[a],by simp⟩ (by simp) x y ?_
      cases a <;> simp [visits,←Nat.add_assoc] at sp last <;> omega
    have f : hit x y = 1 := by have := hit_le x y; omega
    have g : hit (x+w.count false) (y+w.count true) = 1 := by
      have := hit_le (x+w.count false) (y+w.count true)
      omega
    simp [hit] at f g
    have := change_origin (u:=0) (v:=0) f.1 f.2 w
    exact ⟨w,⟨[],[],by simp⟩,by omega,by omega,by omega⟩

theorem sparse_bound {w : Word}
    (h : (¬mixed w) ∨ ∃ b, w.count b ≤ 3) (x y : ℕ) :
    visits x y w ≤ numNonequiv w + 1 := by
  by_contra! bad
  obtain ⟨v,i,f,t,ex⟩ := trim_to_class bad
  have m : mixed v := by
    by_contra hn
    exact (Nat.not_lt_of_ge (unary_bound f t hn)) ex
  rcases h with no|⟨b,hb⟩
  · obtain ⟨s,⟨j,q⟩,p⟩ := m
    exact no ⟨s,⟨j.trans i,q⟩,p⟩
  have even : v.count b % 2 = 0 := by cases b <;> assumption
  have pos : 0 < v.count b := by
    obtain ⟨s,⟨j,_⟩,sf,st⟩ := m
    have := j.count_le b
    have := List.count_pos_iff.mpr (show b ∈ s by cases b <;> assumption)
    omega
  have := i.count_le b
  obtain ⟨X,Y,Z,e⟩ := two_mark_form (a:=!b) (w:=v) (by rw [Bool.not_not]; omega)
  exact (Nat.not_lt_of_ge (two_mark_bound m e)) ex

theorem sparse_lower {w : Word} (h : (¬mixed w) ∨ ∃ b, w.count b ≤ 3) :
    w.length/4 ≤ numNonequiv w ∧ w.length/4 ≤ numDistinct w := by
  have l : w.length/4 ≤ numNonequiv w := by
    have sp := all_visits w 0 0
    simp only [Nat.zero_add] at sp
    have a := sparse_bound h 0 0
    have b := sparse_bound h 0 1
    have c := sparse_bound h 1 0
    have d := sparse_bound h 1 1
    omega
  exact ⟨l,l.trans (Set.ncard_image_le (squareSet_finite w))⟩

end Extremal.Parity
