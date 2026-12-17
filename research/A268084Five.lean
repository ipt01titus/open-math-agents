import A268084ParityMixed

/-!
# A268084. Five occurrences of one letter

The parity lower bound holds at all lengths with at most five occurrences of
either letter. Trim to the first and last visit to the class in question.
Only the case of exactly four occurrences is new. Write the resulting word
as five gaps separated by four marks. The first, third and fifth gaps
contain all even-even visits. Use two parallel intervals of mixed square
types, one with one mark per half, one with two. An imbalance between
the second and fourth gaps shortens the second interval. The first
interval or the longest pure run then compensates.

This file imports the definitions and the previous parity cases.
No assertion is made that the six-occurrence threshold is sharp.
-/

namespace Extremal.Parity
open OMA.S_oeis_a268084 AbelianSquareObstruction

/-- A word with four marks and five unrestricted gaps. -/
def marked (a : Bool) (x u y v z : ℕ) : Word :=
  R a x ++ [!a] ++ R a u ++ [!a] ++ R a y ++ [!a] ++ R a v ++ [!a] ++ R a z

theorem four_mark_form {w : Word} {a : Bool} (h : w.count (!a) = 4) :
    ∃ x u y v z, w = marked a x u y v z := by
  obtain ⟨x,s,e⟩ := first_mark a w (List.count_pos_iff.mp (by omega))
  have hs : s.count (!a) = 3 := by
    simp [e,R,List.count_replicate] at h
    omega
  obtain ⟨u,t,f⟩ := first_mark a s (List.count_pos_iff.mp (by omega))
  have ht : t.count (!a) = 2 := by
    simp [f,R,List.count_replicate] at hs
    omega
  obtain ⟨y,v,z,g⟩ := two_mark_form ht
  exact ⟨x,u,y,v,z,by simp [e,f,g,marked,frame]⟩

/-- The gap after the first mark contributes nothing. Each visit is
counted in the first gap or after the second mark. -/
theorem mark_step (a : Bool) (x u : ℕ) (w : Word) (i j : ℕ)
    (e : if a then i%2=0 else j%2=0) :
    visits i j (R a x ++ [!a] ++ R a u ++ [!a] ++ w) ≤
      x/2+1 + visits (if a then i+2 else i+x+u) (if a then j+x+u else j+2) w := by
  have left := half_visits i j (R a x)
  have sp := split_visits i j (R a x) ((!a) :: (R a u ++ (!a) :: w))
  cases a
  · simp only [Bool.false_eq_true,if_false] at e
    have mid := zero_false (y:=j+1) (by omega) (i+x) u
    have cut := split_visits (i+x) (j+1) (R false u) (true :: w)
    simp [visits,R,List.count_replicate,Nat.add_assoc] at sp mid cut left ⊢
    omega
  · simp only [if_true] at e
    have mid := zero_true (x:=i+1) (by omega) (j+x) u
    have cut := split_visits (i+1) (j+x) (R true u) (false :: w)
    simp [visits,R,List.count_replicate,Nat.add_assoc] at sp mid cut left ⊢
    omega

theorem four_mark_visits (a : Bool) (x u y v z : ℕ) :
    visits 0 0 (marked a x u y v z) ≤ x/2+y/2+z/2+3 := by
  have first := mark_step a x u (R a y ++ [!a] ++ R a v ++ [!a] ++ R a z) 0 0
    (by cases a <;> decide)
  cases a
  · have second := mark_step false y v (R false z) (x+u) 2 (by simp)
    have last := half_visits (x+u+y+v) 4 (R false z)
    simp [marked,R,Nat.add_assoc] at first second last ⊢
    omega
  · have second := mark_step true y v (R true z) 2 (x+u) (by simp)
    have last := half_visits 4 (x+u+y+v) (R true z)
    simp [marked,R,Nat.add_assoc] at first second last ⊢
    omega

def low1 (u : ℕ) := max 1 ((u+1)/2)
def high1 (x u y : ℕ) := min (min (x+u) (y+u)) ((x+y+u)/2)
def low2 (u y v : ℕ) := max 1 (max (max u v) ((u+y+v+1)/2))
def high2 (x u y v z : ℕ) := min (min (u+x+y) (v+z+y)) ((u+v+y+x+z)/2)

/-- Each side interval contains at least as many types as the smaller
adjacent gap. If just one endpoint has size zero and the central gap is
positive, at least one type remains. -/
theorem one_basic (x u y : ℕ) :
    min x y ≤ high1 x u y + 1 - low1 u ∧
    (0 < u → 0 < x+y → 1 ≤ high1 x u y + 1 - low1 u) := by
  unfold high1 low1
  omega

/-- When the middle gap absorbs the discrepancy, the interval for two
marks per half contains one more type than the smaller outside gap. -/
theorem two_balanced {x u y v z : ℕ}
    (ev : (x+u+y+v+z)%2=0)
    (pos : 0 < u+y+v) (h : u ≤ v+y) (g : v ≤ u+y) :
    min x z + 1 ≤ high2 x u y v z + 1 - low2 u y v := by
  unfold low2 high2
  rw [max_eq_right (show max u v ≤ (u+y+v+1)/2 by omega)]
  omega

theorem two_tilted {x u y v z : ℕ} (h : v+y < u) :
    min (x+1) (z+1+v+y-u) ≤ high2 x u y v z + 1 - low2 u y v := by
  unfold low2 high2
  omega

theorem zero_case {x z A B m : ℕ}
    (ax : x ≤ A) (az : z ≤ A) (b : 2 ≤ B) (mp : 1 ≤ m)
    (extra : min x z ≤ m) : x/2 + z/2 + 2 ≤ A/2 + B/2 + m := by
  omega

theorem outer_case {x y z A B m : ℕ}
    (ay : y ≤ A) (az : z ≤ A)
    (pz : 0 < z) (px : x+1 + min y z ≤ m)
    (p0 : y = 0 → 2 ≤ B) : x/2+y/2+z/2+2 ≤ A/2+B/2+m := by
  omega

theorem tilted_inner {x u y v z A B m : ℕ}
    (ev : (x+u+y+v+z)%2=0)
    (cap : x≤A ∧ y≤A ∧ z≤A ∧ u≤A ∧ v≤A)
    (one : y=0 ∨ u=0 ∨ v=0 → 2≤B)
    (g : (x+y+u)/2 + 1 + (z+1+v+y-u) ≤ m+(u+1)/2) :
    x/2+y/2+z/2+2 ≤ A/2+B/2+m := by
  grind (splits := 30) only

theorem tilted_min {x y u v z A B m : ℕ}
    (cap : x≤A ∧ y≤A ∧ z≤A)
    (one : y=0 ∨ u=0 ∨ v=0 → 2≤B)
    (g : (min x y) + u + 1 + (z+1+v+y-u) ≤ m+(u+1)/2) :
    x/2+y/2+z/2+2 ≤ A/2+B/2+m := by
  grind (splits := 30) only [min_def]

theorem tilted {x u y v z A B m : ℕ}
    (ev : (x+u+y+v+z)%2=0)
    (cap : x≤A ∧ y≤A ∧ z≤A ∧ u≤A ∧ v≤A)
    (one : y=0 ∨ u=0 ∨ v=0 → 2≤B)
    (left : (high1 x u y + 1 - low1 u) + (high2 x u y v z + 1 - low2 u y v) ≤ m)
    (right : (high1 y v z + 1 - low1 v) + (high2 x u y v z + 1 - low2 u y v) ≤ m)
    (h : v+y < u) : x/2+y/2+z/2+2 ≤ A/2+B/2+m := by
  have tl := two_tilted (x:=x) (z:=z) h
  by_cases d : x+1 < z+1+v+y-u
  · have := (one_basic y v z).1
    exact outer_case cap.2.1 cap.2.2.1 (by omega) (by omega) (by omega)
  have g : high1 x u y + 1 + (z+1+v+y-u) ≤ m+(u+1)/2 := by
    unfold low1 at left
    omega
  unfold high1 at g
  rcases le_total (min (x+u) (y+u)) ((x+y+u)/2) with hh|hh
  · rw [min_eq_left hh] at g
    apply tilted_min (u:=u) (v:=v) ⟨cap.1,cap.2.1,cap.2.2.1⟩ one
    omega
  · rw [min_eq_right hh] at g
    exact tilted_inner ev cap one g


theorem balanced_core {x y z A B m : ℕ}
    (cap : x≤A ∧ y≤A ∧ z≤A)
    (zero : y=0 → 2≤B)
    (both : x=0 → z=0 → 2 ≤ m+B/2)
    (l : min x z + 1 + min x y ≤ m)
    (r : min x z + 1 + min y z ≤ m) :
    x/2+y/2+z/2+2 ≤ A/2+B/2+m := by
  grind (splits := 30) only [min_def]

theorem balanced {x u y v z A B m : ℕ}
    (ev : (x+u+y+v+z)%2=0)
    (cap : x≤A ∧ y≤A ∧ z≤A ∧ u≤A ∧ v≤A)
    (one : y=0 ∨ u=0 ∨ v=0 → 2≤B)
    (left : (high1 x u y + 1 - low1 u) + (high2 x u y v z + 1 - low2 u y v) ≤ m)
    (right : (high1 y v z + 1 - low1 v) + (high2 x u y v z + 1 - low2 u y v) ≤ m)
    (pos : 0 < u+y+v) (h : u ≤ v+y) (g : v ≤ u+y) :
    x/2+y/2+z/2+2 ≤ A/2+B/2+m := by
  have b := two_balanced ev pos h g
  obtain ⟨l,s⟩ := one_basic x u y
  have r := (one_basic y v z).1
  apply balanced_core ⟨cap.1,cap.2.1,cap.2.2.1⟩ (fun hy => one (.inl hy)) _ (by omega) (by omega)
  intro hx hz
  by_cases t : 0<u ∧ 0<y
  · have := s t.1 (by omega)
    omega
  have := one (by omega)
  omega

theorem high1_rev (x u y : ℕ) : high1 x u y = high1 y u x := by
  unfold high1
  rw [min_comm (x+u),Nat.add_comm x y]

theorem low2_rev (u y v : ℕ) : low2 u y v = low2 v y u := by
  unfold low2
  rw [max_comm u v,show u+y+v=v+y+u by omega]

theorem high2_rev (x u y v z : ℕ) : high2 x u y v z = high2 z v y u x := by
  unfold high2
  rw [min_comm (u+x+y),show u+v+y+x+z=v+u+y+z+x by omega]

theorem mark_arith {x u y v z A B m : ℕ}
    (ev : (x+u+y+v+z)%2=0)
    (cap : x≤A ∧ y≤A ∧ z≤A ∧ u≤A ∧ v≤A)
    (one : y=0 ∨ u=0 ∨ v=0 → 2≤B)
    (hm : 1 ≤ m)
    (left : (high1 x u y + 1 - low1 u) + (high2 x u y v z + 1 - low2 u y v) ≤ m)
    (right : (high1 y v z + 1 - low1 v) + (high2 x u y v z + 1 - low2 u y v) ≤ m) :
    x/2+y/2+z/2+2 ≤ A/2+B/2+m := by
  by_cases first : v+y < u
  · exact tilted ev cap one left right first
  by_cases last : u+y < v
  · have l := right
    have r := left
    rw [high1_rev,high2_rev,low2_rev] at l r
    have := tilted (x:=z) (u:=v) (y:=y) (v:=u) (z:=x) (A:=A) (B:=B)
      (by omega) (by omega) (by omega) l r last
    omega
  by_cases pos : 0 < u+y+v
  · exact balanced ev cap one left right pos (by omega) (by omega)
  obtain ⟨rfl,rfl,rfl⟩ : u=0 ∧ y=0 ∧ v=0 := by omega
  have step : min x z ≤ high2 x 0 0 0 z + 1 - low2 0 0 0 := by
    unfold high2 low2
    omega
  have := zero_case cap.1 cap.2.2.1 (one (by omega)) hm (by omega)
  omega

theorem mark_lines {w : Word} {a : Bool} {x u y v z : ℕ}
    (e : w = marked a x u y v z) :
    segment w a 1 (low1 u) (high1 x u y) ∧
    segment w a 1 (low1 v) (high1 y v z) ∧
    segment w a 2 (low2 u y v) (high2 x u y v z) := by
  have l : frame a x u y [!a] [!a] <:+: w :=
    ⟨[],[!a] ++ R a v ++ [!a] ++ R a z,by simp [e,marked,frame]⟩
  have r : frame a y v z [!a] [!a] <:+: w :=
    ⟨R a x ++ [!a] ++ R a u ++ [!a],[],by simp [e,marked,frame]⟩
  have full : frame a x y z ([!a] ++ R a u ++ [!a]) ([!a] ++ R a v ++ [!a]) <:+: w :=
    ⟨[],[],by simp [e,marked,frame]⟩
  refine ⟨?_,?_,?_⟩
  · apply span (x:=0) (y:=0) l
    all_goals first | (solve | simp) | unfold low1; omega | unfold high1; omega
  · apply span (x:=0) (y:=0) r
    all_goals first | (solve | simp) | unfold low1; omega | unfold high1; omega
  · refine span (x:=u) (y:=v) full ?_ ?_ ?_ ?_ (by decide) ?_ ?_
    · simp [R,List.count_replicate]
    · simp [R,List.count_replicate]
    · simp [R]
    · simp [R]
    · unfold low2; omega
    · unfold high2; omega

theorem marked_caps {w : Word} {a : Bool} {x u y v z A B : ℕ}
    (e : w = marked a x u y v z)
    (capA : ∀ j, R a j <:+: w → j ≤ A) (capB : ∀ j, R (!a) j <:+: w → j ≤ B) :
    (x≤A ∧ y≤A ∧ z≤A ∧ u≤A ∧ v≤A) ∧ (y=0 ∨ u=0 ∨ v=0 → 2≤B) := by
  constructor
  · refine ⟨capA _ ?_,capA _ ?_,capA _ ?_,capA _ ?_,capA _ ?_⟩
    · exact ⟨[],[!a] ++ R a u ++ [!a] ++ R a y ++ [!a] ++ R a v ++ [!a] ++ R a z,
        by simp [e,marked]⟩
    · exact ⟨R a x ++ [!a] ++ R a u ++ [!a],[!a] ++ R a v ++ [!a] ++ R a z,
        by simp [e,marked]⟩
    · exact ⟨R a x ++ [!a] ++ R a u ++ [!a] ++ R a y ++ [!a] ++ R a v ++ [!a],[],
        by simp [e,marked]⟩
    · exact ⟨R a x ++ [!a],[!a] ++ R a y ++ [!a] ++ R a v ++ [!a] ++ R a z,
        by simp [e,marked]⟩
    · exact ⟨R a x ++ [!a] ++ R a u ++ [!a] ++ R a y ++ [!a],[!a] ++ R a z,
        by simp [e,marked]⟩
  · intro h
    apply capB
    rcases h with rfl|rfl|rfl
    · exact ⟨R a x ++ [!a] ++ R a u,R a v ++ [!a] ++ R a z,by simp [e,marked,R,List.replicate_succ]⟩
    · exact ⟨R a x,R a y ++ [!a] ++ R a v ++ [!a] ++ R a z,by simp [e,marked,R,List.replicate_succ]⟩
    · exact ⟨R a x ++ [!a] ++ R a u ++ [!a] ++ R a y,R a z,by simp [e,marked,R,List.replicate_succ]⟩

theorem four_mark_bound {w : Word} {b : Bool} (evenF : w.count false % 2=0)
    (evenT : w.count true % 2=0) (hb : w.count b = 4) :
    visits 0 0 w ≤ numNonequiv w + 1 := by
  by_cases hm : mixed w
  · let a := !b
    obtain ⟨x,u,y,v,z,e⟩ := four_mark_form (a:=a) (w:=w) (by simp [a,hb])
    have ev : (x+u+y+v+z)%2=0 := by
      have hh : w.count a % 2 = 0 := by cases a <;> assumption
      simpa [e,marked,R,←Nat.add_assoc] using hh
    obtain ⟨A,ha,maxA⟩ := maximum_run w a
    obtain ⟨B,hb',maxB⟩ := maximum_run w (!a)
    obtain ⟨cap,one⟩ := marked_caps e maxA maxB
    obtain ⟨s,t,q⟩ := mark_lines e
    have ar := mark_arith ev cap one (pos_m hm) (s.parallel q (by decide)) (t.parallel q (by decide))
    have bd := budget a ha hb'
    have vi := four_mark_visits a x u y v z
    rw [←e] at vi
    omega
  exact unary_bound evenF evenT hm

/-- The strengthened inequality for arbitrary lengths and at most five
occurrences of either chosen letter. -/
theorem five_bound {w : Word} {b : Bool} (h : w.count b ≤ 5) (x y : ℕ) :
    visits x y w ≤ numNonequiv w + 1 := by
  by_contra! bad
  obtain ⟨v,i,f,t,ex⟩ := trim_to_class bad
  have even : v.count b % 2 = 0 := by cases b <;> assumption
  have := i.count_le b
  by_cases low : v.count b ≤ 3
  · exact (Nat.not_lt_of_ge (sparse_bound (.inr ⟨b,low⟩) 0 0)) ex
  exact (Nat.not_lt_of_ge (four_mark_bound f t (b:=b) (by omega))) ex

theorem five_lower {w : Word} {b : Bool} (h : w.count b ≤ 5) :
    w.length/4 ≤ numNonequiv w ∧ w.length/4 ≤ numDistinct w := by
  have l : w.length/4 ≤ numNonequiv w := by
    have sp := all_visits w 0 0
    simp only [Nat.zero_add] at sp
    have := five_bound h 0 0
    have := five_bound h 0 1
    have := five_bound h 1 0
    have := five_bound h 1 1
    omega
  exact ⟨l,l.trans (Set.ncard_image_le (squareSet_finite w))⟩

theorem six_criterion
    (h : ∀ w, obstruction w → mixed w → ¬alt w → (∀ b, 6 ≤ w.count b) → False) :
    ∀ n : ℕ, 1 ≤ n → minDistinct n = n / 4 ∧ minNonequiv n = n / 4 := by
  apply parity_criterion
  intro w bad
  refine h w bad (obstruction_mixed bad) (obstruction_not_alt bad) ?_
  intro b
  by_contra! low
  have := five_bound (w:=w) (b:=b) (by omega) 0 0
  have := bad.2.2.1
  omega

end Extremal.Parity
