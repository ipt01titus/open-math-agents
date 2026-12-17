import A268084Seven

/-!
# A268084. Distinct square words from paired outside lengths

Consider a factor a^X u a^z v a^Y where u and v have the same positive
number of copies of the other letter. Each pair i ≤ X and j ≤ Y for which
the total number of a's is even and the two partial counts i + |u|_a,
j + |v|_a differ by at most z gives an abelian square. The position of
the first other letter recovers i, hence the total length recovers j.

* packing counts arbitrary valid pairs within a band of total lengths.
* balanced counts at least (e+1) floor((e+1)/2) distinct words whenever
  u and v are anagrams and X,Y,z are at least e. These may represent
  only e+1 types. The surplus is added to the full type count.
* layers adds the corresponding gains from arbitrarily many witnesses
  at different half-counts b of the other letter. A layer with parameters
  (b,r,k) certifies r(k+1) words and a gain of at least rk over types.

These are lower bounds for the distinct-word minimum problem. The
unrestricted sharp bound is still open here.
-/

namespace Extremal.Distinct
open OMA.S_oeis_a268084 AbelianSquareObstruction

/-- In any family of S square words yielding at most C types, the extra
S − C distinct words can be added to the total number of types. -/
theorem excess {w : Word} {S : Set Word} (h : S ⊆ abSq w) :
    numNonequiv w + S.ncard ≤ numDistinct w +
      (((↑) : Word → Multiset Bool) '' S).ncard := by
  let f : Word → Multiset Bool := (↑)
  have e : abSq w ⊆ (abSq w \ S) ∪ S := by
    intro x hx
    by_cases b : x ∈ S
    · exact .inr b
    · exact .inl ⟨hx,b⟩
  have sf := squareSet_finite w
  have af := sf.sdiff (t:=S)
  have bf := sf.subset h
  have le : numNonequiv w ≤ (f '' (abSq w \ S)).ncard + (f '' S).ncard := by
    have s : f '' abSq w ⊆ f '' (abSq w \ S) ∪ (f '' S) := by
      rw [←Set.image_union]
      exact Set.image_mono e
    exact (Set.ncard_le_ncard s ((af.image _).union (bf.image _))).trans
      (Set.ncard_union_le _ _)
  have q := Set.ncard_image_le (f:=f) af
  have t := Set.ncard_sdiff_add_ncard_of_subset h sf
  change numNonequiv w + S.ncard ≤ (abSq w).ncard + (f '' S).ncard
  omega

/-- Concatenate opposite-letter balanced words with a middle run, and
vary the two outside lengths. Every valid pair gives a square word. -/
theorem member {w : Word} {a : Bool} {X Y z i j : ℕ} {u v : Word}
    (hi : frame a X z Y u v <:+: w)
    (hu : (!a) ∈ u) (hb : u.count (!a) = v.count (!a))
    (left : i ≤ X) (right : j ≤ Y)
    (l : u.count a + i ≤ v.count a + j + z)
    (r : v.count a + j ≤ u.count a + i + z)
    (even : (u.count a+i+v.count a+j+z)%2=0) :
    frame a i z j u v ∈ abSq w := by
  let p := (v.count a+j+z-(u.count a+i))/2
  let q := z-p
  have pq : p+q=z := by dsimp [p,q]; omega
  have sum : i + u.count a + p = q + v.count a + j := by dsimp [p,q]; omega
  let t := R a i ++ u ++ R a p
  let s := R a q ++ v ++ R a j
  have eq : frame a i z j u v = t ++ s := by
    have eq₀ : R a z = R a p ++ R a q := by rw [←List.replicate_add,pq]
    simp only [t,s,frame,eq₀,List.append_assoc]
  rw [eq]
  refine ⟨slice_frame hi left right pq,joined ?_ ?_⟩
  · have pos := List.length_pos_of_mem hu
    simp only [t,List.length_append]
    omega
  · apply List.perm_iff_count.mpr
    intro b
    rcases (show b=a ∨ b=(!a) by cases a <;> cases b <;> decide) with rfl|rfl
    · simpa [t,s,R,Nat.add_assoc] using sum
    · simp [t,s,R,List.count_replicate,hb]

theorem lead_eq (a : Bool) (i j : ℕ) (s t : Word)
    (h : R a i ++ (!a)::s = R a j ++ (!a)::t) : i=j := by
  induction i generalizing j with
  | zero =>
    cases j
    · rfl
    · simp [R,List.replicate_succ] at h
  | succ i ih =>
    cases j with
    | zero => simp [R,List.replicate_succ] at h
    | succ j =>
      simp only [R,List.replicate_succ,List.cons_append,List.cons.injEq,true_and] at h
      exact congrArg Nat.succ (ih _ h)

theorem frame_inj {a : Bool} {u v : Word} {z i j k l : ℕ}
    (hu : (!a) ∈ u) (h : frame a i z j u v = frame a k z l u v) :
    i=k ∧ j=l := by
  obtain ⟨t,r,ht⟩ := first_mark a u hu
  have e : i+t=k+t := by
    apply lead_eq a _ _ (r ++ R a z ++ v ++ R a j) (r ++ R a z ++ v ++ R a l)
    unfold R; rw [List.replicate_add,List.replicate_add]
    simpa only [frame,ht,R,List.append_assoc,List.cons_append,List.nil_append] using h
  have ll := congrArg List.length h
  simp [frame,R] at ll
  omega

/-- An arbitrary collection of valid endpoint pairs can be counted by
its cardinality, even if many pairs yield the same type. -/
theorem packing {w : Word} {a : Bool} {X Y z : ℕ} {u v : Word}
    (hi : frame a X z Y u v <:+: w)
    (hu : (!a) ∈ u) (hb : u.count (!a) = v.count (!a))
    {α : Type} {I : Set α} (i j : α → ℕ)
    (inj : ∀ x ∈ I, ∀ y ∈ I, i x = i y → j x = j y → x=y)
    {L W : ℕ}
    (valid : ∀ x ∈ I, i x ≤ X ∧ j x ≤ Y ∧
      u.count a + i x ≤ v.count a + j x + z ∧
      v.count a + j x ≤ u.count a + i x + z ∧
      (u.count a + i x + v.count a + j x + z)%2=0 ∧
      L ≤ i x + j x ∧ i x + j x < L+2*W) :
    I.ncard ≤ numDistinct w ∧ numNonequiv w + I.ncard ≤ numDistinct w + W := by
  let f (x : α) := frame a (i x) z (j x) u v
  have hit : f '' I ⊆ abSq w := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨p,q,l,r,t,_⟩ := valid x hx
    exact member hi hu hb p q l r t
  have fj : Set.InjOn f I := by
    intro x hx y hy eq
    obtain ⟨e,g⟩ := frame_inj hu eq
    exact inj x hx y hy e g
  have first := Set.ncard_le_ncard hit (squareSet_finite w)
  have second := excess hit
  rw [fj.ncard_image] at first second
  let code (s : Multiset Bool) := (s.card - (u.length+z+v.length+L))/2
  let S := ((↑) : Word → Multiset Bool) '' (f '' I)
  have cover : Set.MapsTo code S (↑(Finset.range W) : Set ℕ) := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    apply Finset.mem_range.mpr
    have := valid x hx
    simp [code,f,frame,R]
    omega
  have cj : Set.InjOn code S := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩ _ ⟨_,⟨y,hy,rfl⟩,rfl⟩ eq
    have := valid x hx
    have := valid y hy
    simp [code,f,frame,R] at eq
    apply Multiset.ext.mpr
    intro b
    rcases (show b=a ∨ b=(!a) by cases a <;> cases b <;> decide) with rfl|rfl
    · simp [f,frame,R]
      omega
    · simp [f,frame,R,List.count_replicate]
  have le := Set.ncard_le_ncard_of_injOn code cover cj (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset,Finset.card_range] at le
  exact ⟨first,second.trans (Nat.add_le_add_left le _)⟩

theorem prod_card (r s : ℕ) :
    ((↑(Finset.range r) : Set ℕ) ×ˢ (↑(Finset.range s) : Set ℕ)).ncard = r*s := by
  rw [Set.ncard_prod,Set.ncard_coe_finset,Set.ncard_coe_finset,
    Finset.card_range,Finset.card_range]

/-- The intervals of outside lengths [p,p+r) and [q,q+2s) fit every
balance inequality. Choose half the second interval according to parity. -/
theorem rectangle {w : Word} {a : Bool} {X Y z : ℕ} {u v : Word}
    (hi : frame a X z Y u v <:+: w)
    (hu : (!a) ∈ u) (hb : u.count (!a) = v.count (!a))
    {p q r s : ℕ}
    (fit : p+r ≤ X+1 ∧ q+2*s ≤ Y+1)
    (l : u.count a + p+r ≤ v.count a + q + z+1)
    (h : v.count a + q+2*s ≤ u.count a + p + z+1) :
    r*s ≤ numDistinct w ∧ numNonequiv w + r*s ≤ numDistinct w + (r/2+s) := by
  let i (x : ℕ × ℕ) := p+x.1
  let j (x : ℕ × ℕ) := q+2*x.2 + (u.count a+i x+v.count a+q+z)%2
  rw [←prod_card]
  refine packing hi hu hb i j (L:=p+q) ?_ ?_
  · intro x _ y _ hi' hj'
    dsimp [j,i] at hi' hj'
    exact Prod.ext (by omega) (by omega)
  · rintro x ⟨hx,hy⟩
    have := Finset.mem_range.mp hx
    have := Finset.mem_range.mp hy
    dsimp [j,i]
    omega

theorem balanced {w : Word} {a : Bool} {X Y z : ℕ} {u v : Word}
    (hi : frame a X z Y u v <:+: w)
    (hu : (!a) ∈ u) (h : u.Perm v)
    {e : ℕ} (fit : e ≤ X ∧ e ≤ Y ∧ e ≤ z) :
    (e+1)*((e+1)/2) ≤ numDistinct w ∧
    numNonequiv w + (e+1)*((e+1)/2) ≤ numDistinct w + (e+1) := by
  have ne := h.count_eq a
  have v' := rectangle hi hu (h.count_eq (!a)) (p:=0) (q:=0) (r:=e+1) (s:=(e+1)/2)
    (by omega) (by omega) (by omega)
  exact ⟨v'.1,by omega⟩

theorem five_equal {w : Word} {a : Bool} {X Y b z : ℕ}
    (hi : row a X b z b Y <:+: w) (hb : 0<b)
    {e : ℕ} (fit : e ≤ X ∧ e ≤ Y ∧ e ≤ z) :
    (e+1)*((e+1)/2) ≤ numDistinct w ∧
    numNonequiv w + (e+1)*((e+1)/2) ≤ numDistinct w + (e+1) :=
  balanced (u:=R (!a) b) (v:=R (!a) b) hi (by simp [R];omega) (List.Perm.refl _) fit


/-- A word family with at least g more elements than types. -/
def gain (w : Word) (F : Set Word) (g : ℕ) : Prop :=
  F ⊆ abSq w ∧ (((↑) : Word → Multiset Bool) '' F).ncard + g ≤ F.ncard

theorem gain.add {w : Word} {F G : Set Word} {g h : ℕ}
    (hf : gain w F g) (hg : gain w G h) (dis : Disjoint F G) :
    gain w (F ∪ G) (g+h) := by
  refine ⟨Set.union_subset hf.1 hg.1,?_⟩
  rw [Set.ncard_union_eq dis ((squareSet_finite w).subset hf.1)
    ((squareSet_finite w).subset hg.1),Set.image_union]
  have := hf.2
  have := hg.2
  have := Set.ncard_union_le (((↑) : Word → Multiset Bool) '' F)
    (((↑) : Word → Multiset Bool) '' G)
  omega

theorem gain.bound {w : Word} {F : Set Word} {g : ℕ} (hf : gain w F g) :
    numNonequiv w + g ≤ numDistinct w := by
  have := excess hf.1
  have := hf.2
  omega

def framed (a : Bool) (u : Word) (z : ℕ) (v : Word)
    (p q k : ℕ) (x : ℕ × ℕ) : Word :=
  frame a (p+x.1+x.2) z (q+x.1+(k-x.2)) u v

def box (r k : ℕ) := (↑(Finset.range r) : Set ℕ) ×ˢ (↑(Finset.range (k+1)) : Set ℕ)

/-- Along one diagonal t, all k+1 words have the same type. The next
diagonal has a different length. Hence the gain is exactly r*k. -/
theorem diagonal {w : Word} {a : Bool} {X Y z p q r k : ℕ} {u v : Word}
    (hi : frame a X z Y u v <:+: w)
    (hu : (!a) ∈ u) (hb : u.count (!a) = v.count (!a))
    (bal : u.count a + p = v.count a + q)
    (fit : p+r+k ≤ X+1 ∧ q+r+k ≤ Y+1)
    (room : k ≤ z ∧ k%2=z%2) :
    let F := framed a u z v p q k '' box r k
    F.ncard = r*(k+1) ∧ gain w F (r*k) := by
  let f := framed a u z v p q k
  have hit : f '' box r k ⊆ abSq w := by
    rintro _ ⟨x,⟨hx,hy⟩,rfl⟩
    have := Finset.mem_range.mp hx
    have := Finset.mem_range.mp hy
    apply member hi hu hb <;> omega
  have hj : Set.InjOn f (box r k) := by
    rintro x ⟨_,hx⟩ y ⟨_,hy⟩ eq
    have := Finset.mem_range.mp hx
    have := Finset.mem_range.mp hy
    obtain ⟨l,m⟩ := frame_inj hu eq
    exact Prod.ext (by omega) (by omega)
  have card : (f '' box r k).ncard = r*(k+1) := by
    rw [hj.ncard_image]
    exact prod_card ..
  refine ⟨card,hit,?_⟩
  let t (i : ℕ) := ((↑) : Word → Multiset Bool) (f (i,0))
  have inc : ((↑) : Word → Multiset Bool) '' (f '' box r k) ⊆
      t '' (↑(Finset.range r) : Set ℕ) := by
    rintro _ ⟨_,⟨x,⟨hx,hy⟩,rfl⟩,rfl⟩
    refine ⟨x.1,hx,?_⟩
    have := Finset.mem_range.mp hy
    apply Multiset.ext.mpr
    intro b
    rcases (show b=a ∨ b=(!a) by cases a <;> cases b <;> decide) with rfl|rfl
    · simp [t,f,framed,frame,R]
      omega
    · simp [t,f,framed,frame,R,List.count_replicate]
  have le := (Set.ncard_le_ncard inc ((Finset.finite_toSet _).image _)).trans
    (Set.ncard_image_le (Finset.finite_toSet _))
  rw [Set.ncard_coe_finset,Finset.card_range] at le
  change (((↑) : Word → Multiset Bool) '' (f '' box r k)).ncard + r*k ≤ (f '' box r k).ncard
  rw [card,Nat.mul_succ]
  omega

def layer (w : Word) (a : Bool) (b r k : ℕ) : Prop :=
  ∃ (X Y z p q : ℕ) (u v : Word), frame a X z Y u v <:+: w ∧
    0 < b ∧ u.count (!a) = b ∧ v.count (!a) = b ∧
    u.count a + p = v.count a + q ∧
    p+r+k ≤ X+1 ∧ q+r+k ≤ Y+1 ∧ k ≤ z ∧ k%2=z%2

def totalWords : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (_,r,k)::s => r*(k+1)+totalWords s

def totalGain : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (_,r,k)::s => r*k+totalGain s

theorem layer_family {w : Word} {a : Bool} {s : List (ℕ × ℕ × ℕ)}
    (levels : (s.map Prod.fst).Nodup)
    (all : ∀ x ∈ s, layer w a x.1 x.2.1 x.2.2) :
    ∃ F : Set Word, gain w F (totalGain s) ∧ F.ncard = totalWords s ∧
      ∀ u ∈ F, u.count (!a) / 2 ∈ s.map Prod.fst := by
  induction s with
  | nil =>
    exact ⟨∅,by simp [gain,totalGain],by simp [totalWords],by simp⟩
  | cons x s ih =>
    rcases x with ⟨b,r,k⟩
    rw [List.map_cons,List.nodup_cons] at levels
    obtain ⟨G,hG,ng,lg⟩ := ih levels.2 (fun y hy => all y (List.mem_cons_of_mem _ hy))
    obtain ⟨X,Y,z,p,q,u,v,h,pos,hu,hv,bal,i,j,f,g⟩ :=
      all (b,r,k) (List.mem_cons_self ..)
    change 0 < b at pos
    change u.count (!a) = b at hu
    change v.count (!a) = b at hv
    let F := framed a u z v p q k '' box r k
    have mem : (!a) ∈ u := List.count_pos_iff.mp (hu.symm ▸ pos)
    obtain ⟨nf,hF⟩ := diagonal h mem (hu.trans hv.symm) bal (p:=p) (q:=q)
      (r:=r) (k:=k) ⟨i,j⟩ ⟨f,g⟩
    have lf (t : Word) (ht : t ∈ F) : t.count (!a)/2=b := by
      obtain ⟨x,_,rfl⟩ := ht
      simp [framed,frame,R,List.count_replicate,hu,hv]
      omega
    have dj : Disjoint F G := by
      rw [Set.disjoint_left]
      intro t ht hg
      have := lg t hg
      rw [lf t ht] at this
      exact levels.1 this
    refine ⟨F ∪ G,hF.add hG dj,?_,?_⟩
    · rw [Set.ncard_union_eq dj ((squareSet_finite w).subset hF.1)
        ((squareSet_finite w).subset hG.1),ng]
      exact congrArg (· + totalWords s) nf
    · rintro t (ht|hg)
      · exact List.mem_cons.mpr (.inl (lf t ht))
      · exact List.mem_cons_of_mem _ (lg t hg)

/-- Simultaneous bounds with no restriction on the number of layers. -/
theorem layers {w : Word} {a : Bool} {s : List (ℕ × ℕ × ℕ)}
    (levels : (s.map Prod.fst).Nodup)
    (all : ∀ x ∈ s, layer w a x.1 x.2.1 x.2.2) :
    totalWords s ≤ numDistinct w ∧ numNonequiv w + totalGain s ≤ numDistinct w := by
  obtain ⟨F,h,n,_⟩ := layer_family levels all
  exact ⟨n ▸ Set.ncard_le_ncard h.1 (squareSet_finite w),h.bound⟩

end Extremal.Distinct
