import A268084ParityMixed

/-!
# A268084. Rigidity with one mixed anagram class

A mixed abelian square uses both letters. For any binary word, if the
number of mixed types is at most one, then it consists of at most six runs
or is exactly the seven-letter alternating word. This is sharp for seven
runs. The two conjectured lower bounds follow in this regime. In
particular, every remaining critical obstruction needs at least two
different mixed types.

The proof uses the intervals of types in A268084Seven. Lean lemma
`oriented` pins the unique mixed half-counts in a seven-run factor
of lengths a,b,c,d,e,f,g (with e ≤ c) to e and ceil(d/2). Intervals
from the other runs then force every length to equal one. An eighth
run would create a second mixed type.
-/

namespace Extremal.Single
open OMA.S_oeis_a268084 AbelianSquareObstruction

theorem upper {w : Word} {a : Bool} {x y b l h : ℕ}
    (cap : mcount w ≤ 1)
    (fixed : ∃ s ∈ mt w, s.count a = 2*x ∧ s.count (!a) = 2*y)
    (s : segment w a b l h) (ne : l ≤ h) :
    x=l ∧ x=h ∧ y=b := by
  obtain ⟨v,hv,fx,fy⟩ := fixed
  obtain ⟨u,hu,p,q⟩ := s l le_rfl ne
  obtain ⟨t,ht,p',_⟩ := s h ne le_rfl
  have uv := (Set.ncard_le_one_iff (mf w)).mp cap hu hv
  have tv := (Set.ncard_le_one_iff (mf w)).mp cap ht hv
  rw [uv] at p q
  rw [tv] at p'
  omega

theorem oriented {o : Bool} {a b c d e f g : ℕ}
    (pos : 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ 0<e ∧ 0<f ∧ 0<g)
    (ce : e≤c) (cap : mcount (blocks o a b c d e f g) ≤ 1) :
    a=1 ∧ b=1 ∧ c=1 ∧ d=1 ∧ e=1 ∧ f=1 ∧ g=1 := by
  let w := blocks o a b c d e f g
  let y := (d+1)/2
  have fixed : ∃ s ∈ mt w, s.count (!o) = 2*y ∧ s.count o = 2*e := by
    have h := line235 o pos ce trivial y le_rfl (by unfold y; omega)
    simpa using h
  have swap : ∃ s ∈ mt w, s.count o = 2*e ∧ s.count (!o) = 2*y := by
    obtain ⟨v,hv,p,q⟩ := fixed
    exact ⟨v,hv,q,p⟩
  have ys : ∃ s ∈ mt w, s.count (!o) = 2*y ∧ s.count (!(!o)) = 2*e := by
    simpa using fixed
  have yl : y=(d+1)/2 := rfl
  have le : e=1 ∧ y=min d f := by
    rcases le_total d f with h|h
    · have := upper cap swap (line245 o pos ce h) (by omega)
      omega
    · have := upper cap swap (line346 o pos ce h) (by omega)
      omega
  have ri : c≤2 ∧ y=min b d := by
    rcases le_total b d with h|h
    · have := upper cap swap (line023 o pos ce h) (by omega)
      omega
    · have := upper cap swap (line124 o pos ce h) (by omega)
      omega
  have ec : c=e := by
    by_contra! bad
    by_cases hi : 2≤d
    · have := upper cap ys (line136 o pos ce (by omega)) (by omega)
      omega
    by_cases bf : d+f≤b
    · have := upper cap swap (line126 o pos ce bf) (by omega)
      omega
    have := upper cap swap (line025 o pos ce (by omega)) (by omega)
    omega
  have := upper cap ys (line135 o pos ce ec) (by omega)
  have bd : b=d := by omega
  have df : d=f := by omega
  have := upper cap swap (line024 o pos ce bd) (by omega)
  have sub : frame o c e g (R (!o) d) (R (!o) f) <:+: w :=
    ⟨R o a ++ R (!o) b,[],by simp [w,frame,blocks]⟩
  have r : segment w o d 1 (min (min (c+e) (g+e)) ((c+g+e)/2)) := by
    apply span (x:=0) (y:=0) sub
    all_goals first | omega | simp [R,List.count_replicate,df]
  have := upper cap swap r (by omega)
  omega

theorem seven_shape {o : Bool} {a b c d e f g : ℕ}
    (pos : 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ 0<e ∧ 0<f ∧ 0<g)
    (cap : mcount (blocks o a b c d e f g) ≤ 1) :
    a=1 ∧ b=1 ∧ c=1 ∧ d=1 ∧ e=1 ∧ f=1 ∧ g=1 := by
  rcases le_total e c with h|h
  · exact oriented pos h cap
  have pr := (rev_m _).trans cap
  rw [show (blocks o a b c d e f g).reverse = blocks o g f e d c b a by simp [blocks,R]] at pr
  have := oriented (by omega) h pr
  omega

theorem monotone {v w : Word} (s : v <:+: w) : mcount v ≤ mcount w := by
  apply Set.ncard_le_ncard _ (mf w)
  rintro x ⟨h,t⟩
  exact ⟨sub s h,t⟩

theorem alternating_eight {o : Bool} :
    2 ≤ mcount (blocks o 1 1 1 1 1 1 1 ++ [!o]) := by
  let w := blocks o 1 1 1 1 1 1 1 ++ [!o]
  have p : segment w o 1 1 1 := by
    intro i lo hi
    obtain rfl : i=1 := by omega
    have sub : [o,!o] ++ [o,!o] <:+: w :=
      ⟨[],[o,!o,o,!o],by simp [w,blocks,R]⟩
    apply vector_mem o (by decide) (by decide) sub
    all_goals cases o <;> decide
  have q : segment w o 2 2 2 := by
    intro i lo hi
    obtain rfl : i=2 := by omega
    have sub : [o,!o,o,!o] ++ [o,!o,o,!o] <:+: w :=
      ⟨[],[],by simp [w,blocks,R]⟩
    apply vector_mem o (by decide) (by decide) sub
    all_goals cases o <;> decide
  exact p.parallel q (by decide)

theorem run_shape {w : Word} (low : mcount w ≤ 1) :
    six w ∨ (∃ o, w = blocks o 1 1 1 1 1 1 1) := by
  by_cases nil : w = []
  · exact .inl ⟨false,0,0,0,0,0,0,by simp [nil,row,R]⟩
  obtain ⟨o,u1,h⟩ : ∃ o u, w=o::u := by
    cases w with
    | nil => exact False.elim (by contradiction)
    | cons a v => exact ⟨a,v,rfl⟩
  obtain ⟨a,v1,p1,h1,t1⟩ := Parity.split_lead o u1
  rcases t1 with nil1|⟨u2,f1⟩
  · exact .inl ⟨o,a,0,0,0,0,0,by simp [h,h1,nil1,row,R]⟩
  obtain ⟨b,v2,p2,h2,t2⟩ := Parity.split_lead (!o) u2
  rcases t2 with nil2|⟨u3,f2⟩
  · exact .inl ⟨o,a,b,0,0,0,0,by simp [h,h1,f1,h2,nil2,row,R]⟩
  simp only [Bool.not_not] at f2
  obtain ⟨c,v3,p3,h3,t3⟩ := Parity.split_lead o u3
  rcases t3 with nil3|⟨u4,f3⟩
  · exact .inl ⟨o,a,b,c,0,0,0,by simp [h,h1,f1,h2,f2,h3,nil3,row,R]⟩
  obtain ⟨d,v4,p4,h4,t4⟩ := Parity.split_lead (!o) u4
  rcases t4 with nil4|⟨u5,f4⟩
  · exact .inl ⟨o,a,b,c,d,0,0,by simp [h,h1,f1,h2,f2,h3,f3,h4,nil4,row,R]⟩
  simp only [Bool.not_not] at f4
  obtain ⟨e,v5,p5,h5,t5⟩ := Parity.split_lead o u5
  rcases t5 with nil5|⟨u6,f5⟩
  · exact .inl ⟨o,a,b,c,d,e,0,by simp [h,h1,f1,h2,f2,h3,f3,h4,f4,h5,nil5,row,R]⟩
  obtain ⟨f,v6,p6,h6,t6⟩ := Parity.split_lead (!o) u6
  rcases t6 with nil6|⟨u7,f6⟩
  · exact .inl ⟨o,a,b,c,d,e,f,by simp [h,h1,f1,h2,f2,h3,f3,h4,f4,h5,f5,h6,nil6,row,R]⟩
  simp only [Bool.not_not] at f6
  obtain ⟨g,v7,p7,h7,t7⟩ := Parity.split_lead o u7
  rcases t7 with nil7|⟨u8,f7⟩
  · have eq : w = blocks o a b c d e f g := by
      simp [blocks,h,h1,f1,h2,f2,h3,f3,h4,f4,h5,f5,h6,f6,h7,nil7]
    rw [eq] at low
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := seven_shape (by omega) low
    exact .inr ⟨o,eq⟩
  · have eq : w = blocks o a b c d e f g ++ (!o)::u8 := by
      simp [blocks,h,h1,f1,h2,f2,h3,f3,h4,f4,h5,f5,h6,f6,h7,f7]
    have i : blocks o a b c d e f g <:+: w := ⟨[],(!o)::u8,by simp [eq]⟩
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := seven_shape (by omega) ((monotone i).trans low)
    have j : blocks o 1 1 1 1 1 1 1 ++ [!o] <:+: w := ⟨[],u8,by simp [eq]⟩
    have := alternating_eight.trans ((monotone j).trans low)
    omega

theorem single_lower {w : Word} (low : mcount w ≤ 1) :
    w.length/4 ≤ numNonequiv w ∧ w.length/4 ≤ numDistinct w := by
  apply seven_lower
  rcases run_shape low with s|⟨o,e⟩
  · exact .inl s
  exact .inr ⟨o,1,1,1,1,1,1,1,by decide,e⟩

theorem critical_two {k : ℕ} {w : Word} (h : critical k w) : 2 ≤ mcount w := by
  by_contra! lt
  obtain ⟨big,len,_,_,_,_,_,_,hn⟩ := h
  obtain s|⟨o,e⟩ := run_shape (show mcount w ≤ 1 by omega)
  · contradiction
  simp [e,blocks,R] at len
  omega

theorem criterion_two
    (h : ∀ k w, critical k w → ¬seven w → 2 ≤ mcount w → False) :
    ∀ n : ℕ, 1 ≤ n → minDistinct n = n / 4 ∧ minNonequiv n = n / 4 := by
  apply criterion_eight
  intro k w c s
  exact h k w c s (critical_two c)

end Extremal.Single

