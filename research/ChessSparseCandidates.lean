import ChessHistorySearch

/-! Compact enumeration of opponent replies for endgame certificates. Movement
geometry bounds the possible destinations of kings and pawns before king safety
is considered. A listed reply needs no legality test for universal coverage. -/
namespace ChessSparseCandidates
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions
set_option maxRecDepth 8192

private def offset (s : Square) (d : Fin 8 × Fin 8) : Square := (s.1 + d.1,s.2 + d.2)

private def kingSteps : List Square := [(7,7),(7,0),(7,1),(0,7),(0,1),(1,7),(1,0),(1,1)]
private def pawnSteps (c : Color) : List Square :=
  match c with
  | .white => [(0,1),(0,2),(1,1),(7,1)]
  | .black => [(0,7),(0,6),(1,7),(7,7)]

private def pawnGeom (c : Color) (s t : Square) : Prop :=
  (fileOf t = fileOf s ∧ (rankOf t = rankOf s + forward c ∨ rankOf t = rankOf s + 2 * forward c)) ∨
    PawnDiagonal c s t

private instance (c : Color) (s t : Square) : Decidable (pawnGeom c s t) := by
  unfold pawnGeom PawnDiagonal
  infer_instance

private instance (s t : Square) : Decidable (KingStep s t) := by unfold KingStep; infer_instance

set_option maxHeartbeats 3200000 in
private theorem king_members : ∀ s t : Square, KingStep s t → t ∈ kingSteps.map (offset s) := by decide

set_option maxHeartbeats 3200000 in
private theorem pawn_members : ∀ (c : Color) (s t : Square), pawnGeom c s t →
    t ∈ (pawnSteps c).map (offset s) := by
  intro c
  cases c <;> decide

private theorem squares_mem : ∀ s : Square, s ∈ squares := by decide

private def destinations (p : Position) (pc : Piece) (s : Square) : List Square :=
  match pc.kind with
  | .pawn => (pawnSteps p.turn).map (offset s)
  | .king => kingSteps.map (offset s) ++
      (if p.castleShort p.turn then [(6,homeRank p.turn)] else []) ++
      (if p.castleLong p.turn then [(2,homeRank p.turn)] else [])
  | _ => squares

private theorem destination_mem {p : Position} {m : Move} {pc : Piece}
    (hs : p.board m.src = some pc) (h : Legal p m) : m.dst ∈ destinations p pc m.src := by
  obtain ⟨q,hq,_,_,how⟩ := h.1
  cases hs.symm.trans hq
  cases k : pc.kind with
  | pawn =>
    rw [if_pos k] at how
    have geom : pawnGeom p.turn m.src m.dst := by
      rcases how.1 with h | h | h
      · exact .inl ⟨h.1,.inl h.2.1⟩
      · exact .inl ⟨h.1,.inr h.2.2.1⟩
      · exact .inr h.1
    simpa [destinations,k] using pawn_members _ _ _ geom
  | king =>
    rw [if_neg (by simp [k])] at how
    simp only [destinations,k,List.mem_append]
    rcases how.2 with normal | ⟨_,sh|lo⟩
    · exact .inl (.inl (king_members _ _ (by simpa [Reaches,k] using normal)))
    · exact .inl (.inr (by simp [sh.2.2.1,sh.2.1]))
    · exact .inr (by simp [lo.2.2.1,lo.2.1])
  | _ => simpa [destinations,k] using squares_mem m.dst

private def promotions (p : Position) (pc : Piece) (t : Square) : List (Option Kind) :=
  if pc.kind = .pawn ∧ t.2 = lastRank p.turn then
    [some .queen, some .rook, some .bishop, some .knight] else [none]

private theorem promotion_mem {p : Position} {m : Move} {pc : Piece}
    (hs : p.board m.src = some pc) (h : Legal p m) : m.promotion ∈ promotions p pc m.dst := by
  obtain ⟨q,hq,_,_,how⟩ := h.1
  cases hs.symm.trans hq
  by_cases k : pc.kind = .pawn
  · rw [if_pos k] at how
    by_cases last : m.dst.2 = lastRank p.turn
    · have hp := how.2
      rw [if_pos last] at hp
      simpa [promotions,k,last] using hp
    · have hp := how.2
      rw [if_neg last] at hp
      simpa [promotions,k,last] using hp
  · rw [if_neg k] at how
    simp [promotions,k,how.1]

def candidates (p : Position) : List Move := squares.flatMap fun s =>
  match p.board s with
  | none => []
  | some pc => if pc.color = p.turn then (destinations p pc s).flatMap fun t =>
      (promotions p pc t).map fun pr => ⟨s,t,pr⟩
    else []

theorem covers {p : Position} {m : Move} (hm : Legal p m) : m ∈ candidates p := by
  obtain ⟨pc,hs,t,_,_⟩ := hm.1
  apply List.mem_flatMap.mpr
  refine ⟨m.src,squares_mem _,?_⟩
  simp only [hs,t,if_true]
  apply List.mem_flatMap.mpr
  exact ⟨m.dst,destination_mem hs hm,List.mem_map.mpr ⟨m.promotion,promotion_mem hs hm,rfl⟩⟩

def allLegal (p : Position) (test : Move → Bool) : Bool :=
  (candidates p).all fun m => test m || !decide (Legal p m)

theorem allLegal_spec (p : Position) (test : Move → Bool) :
    allLegal p test = true ↔ ∀ m, Legal p m → test m = true := by
  simp only [allLegal,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not]
  constructor
  · intro all m hm
    exact (all m (covers hm)).resolve_right (not_not.mpr hm)
  · intro all m _
    by_cases hm : Legal p m
    · exact .inl (all m hm)
    · exact .inr hm

#print axioms covers
#print axioms allLegal_spec
end ChessSparseCandidates
