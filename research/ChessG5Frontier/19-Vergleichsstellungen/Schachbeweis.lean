import ChessPolicyFirstMove

/-! Exact and one-sided certificates for a single unresolved opening cell. -/
namespace ChessPivotalOpening
open OMA.S_wp_first_move_advantage_in_chess ChessRestart ChessPawnRepairs ChessPawnScores
open ChessOpeningObligations ChessOpeningValueTable ChessTwentyMinimum

private theorem bounded (g : Game) : points g ≤ 2 := by
  classical
  unfold points
  split <;> (try split) <;> decide

private theorem holds (g : Game) : 1 ≤ points g ↔ Safe .white g := by
  classical
  by_cases w : Safe .white g
  · by_cases b : Safe .black g <;> simp [points,w,b]
  · simp [points,w]

private theorem blackHolds (g : Game) : points g ≤ 1 ↔ Safe .black g := by
  have dual := @ChessOutcomeDuality.win_iff .black g
  change (Guarantees .white (fun o => o = .whiteWins) g ↔ ¬ Safe .black g) at dual
  have score := (pointsMeaning g).1.trans dual
  have bound := bounded g
  by_cases h : Safe .black g <;> simp_all
  omega

theorem safeRoot : 1 ≤ points initial ↔ ∃ u, ∀ v, 1 ≤ actual u v := by
  rw [holds]
  constructor
  · exact ChessPolicyObstruction.safeRow
  · rintro ⟨u,h⟩
    exact pick rfl (legal u 0).1 ((ChessPolicyFirstMove.openerSafe u).mpr h)

theorem winRoot : points initial = 2 ↔ ∃ u, ∀ v, actual u v = 2 := by
  rw [(pointsMeaning initial).1]
  constructor
  · intro h
    obtain ⟨m,l,w⟩ := chooses (c := .white) h rfl ⟨_,(legal 0 0).1⟩
    obtain ⟨u,rfl⟩ := whiteCovered m l
    exact ⟨u,fun v => (pointsMeaning _).1.mpr
      (follows w (by intro eq; cases eq) (blackMove v) (legal u v).2)⟩
  · rintro ⟨u,hw⟩
    apply (@ChessOutcomeDuality.win_iff .black initial).mpr
    intro sb
    have sw : Safe .white initial :=
      (holds _).mp (safeRoot.mpr ⟨u,fun v => by rw [hw v]; decide⟩)
    obtain ⟨v,hv⟩ := (exactRoot.mp ⟨sw,sb⟩).2 u
    rw [hw v] at hv
    omega

/-- With a win elsewhere along the row and a losing choice in each other row, this cell decides. -/
theorem pivotal (u v : Opening) (row : ∀ j, j ≠ v → actual u j = 2)
    (others : ∀ i, i ≠ u → ∃ j, actual i j = 0) :
    points initial = actual u v := by
  have select (i : Opening) (h : ∀ j, 1 ≤ actual i j) : i = u := by
    by_contra ne
    obtain ⟨j,bad⟩ := others i ne
    have := h j
    omega
  have one : 1 ≤ points initial ↔ 1 ≤ actual u v := by
    rw [safeRoot]
    constructor
    · rintro ⟨i,hi⟩
      obtain rfl := select i hi
      exact hi v
    · intro hv
      refine ⟨u,fun j => ?_⟩
      by_cases h : j = v
      · simpa [h] using hv
      · rw [row j h]; decide
  have two : points initial = 2 ↔ actual u v = 2 := by
    rw [winRoot]
    constructor
    · rintro ⟨i,hi⟩
      obtain rfl := select i (fun j => by rw [hi j]; decide)
      exact hi v
    · intro hv
      refine ⟨u,fun j => ?_⟩
      by_cases h : j = v
      · simpa [h] using hv
      · exact row j h
  have := bounded initial
  have := actualCompatible.1 u v
  omega

/-- Nineteen Black wins in one double-push column identify the whole game's value with a symmetric single-push position. -/
theorem fileExact (f : File) (col : ∀ u, u ≠ s f → actual u (d f) = 0) :
    points initial = actual (s f) (s f) := by
  apply pivotal
  · intro j ne
    have lower := actualCompatible.2 f j
    have upper := actualCompatible.1 (s f) j
    rw [col j ne] at lower
    omega
  · exact fun i ne => ⟨d f,col i ne⟩

/-- Nineteen Black nonlosses suffice for a one-sided transfer in either direction. -/
theorem fileNonloss (f : File) (col : ∀ u, u ≠ s f → actual u (d f) ≤ 1) :
    (1 ≤ actual (s f) (s f) → 1 ≤ points initial) ∧
    (actual (s f) (s f) ≤ 1 → points initial ≤ 1) := by
  constructor
  · intro h
    apply safeRoot.mpr
    refine ⟨s f,fun j => ?_⟩
    by_cases eq : j = s f
    · simpa [eq] using h
    · have := actualCompatible.2 f j
      have := col j eq
      omega
  · intro h
    have bound := bounded initial
    by_contra! high
    obtain ⟨i,all⟩ := winRoot.mp (show points initial = 2 by omega)
    by_cases eq : i = s f
    · subst i
      have := all (s f)
      omega
    · have := col i eq
      have := all (d f)
      omega

theorem drawFromSymmetric (f : File) (col : ∀ u, u ≠ s f → actual u (d f) ≤ 1)
    (sym : actual (s f) (s f) = 1) : type_of% @OMA.S_wp_first_move_advantage_in_chess.main := by
  obtain ⟨low,high⟩ := fileNonloss f col
  exact ⟨(holds _).mp (low (by omega)),(blackHolds _).mp (high (by omega))⟩

#print axioms safeRoot
#print axioms winRoot
#print axioms pivotal
#print axioms fileExact
#print axioms fileNonloss
#print axioms drawFromSymmetric
end ChessPivotalOpening
