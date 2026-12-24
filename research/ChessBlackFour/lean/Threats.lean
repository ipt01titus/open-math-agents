import Local

/-! A move reaching a weak square must use a piece outside the remaining
ordinary deployment. The first attacker is no longer on the board when the
second move is made. -/
namespace BlackFour
open OMA.S_wp_first_move_advantage_in_chess FirstCapture TwoCapture
open ChessMoveDecisions

def firstRisk (s : Square) := s ∈ ([(2,6),(5,6),(6,6),(5,7),(7,6),(7,5)] : List Square)
def secondRisk (s : Square) := s ∈ ([(2,6),(5,6),(6,6),(5,7),(5,5)] : List Square)
instance (s : Square) : Decidable (firstRisk s) := by unfold firstRisk; infer_instance
instance (s : Square) : Decidable (secondRisk s) := by unfold secondRisk; infer_instance

private def route (a s : Square) : Kind → Prop
  | .king => KingStep a s
  | .knight => KnightJump a s
  | .bishop => BishopLine a s
  | .queen => RookLine a s ∨ BishopLine a s
  | .rook => RookLine a s
  | .pawn => ((fileOf s = fileOf a ∧ rankOf s = rankOf a + 1) ∨
      (fileOf s = fileOf a ∧ a.2 = pawnRank .white ∧ rankOf s = rankOf a + 2 * forward .white) ∨
      PawnDiagonal .white a s)

private instance (a s : Square) (k : Kind) : Decidable (route a s k) := by
  cases k <;> simp only [route,KingStep,KnightJump,BishopLine,RookLine,PawnDiagonal] <;> infer_instance

private theorem path {p : Position} {m : Move} {k : Kind}
    (turn : p.turn = .white) (l : Legal p m) (src : p.board m.src = some ⟨.white,k⟩)
    (rank : m.dst.2 ≠ 0) : route m.src m.dst k ∧
    ((k = .rook ∨ k = .bishop) → Clear p.board m.src m.dst) := by
  obtain ⟨pc,h,_,_,how⟩ := l.1
  rw [src] at h
  have eq := Option.some.inj h
  subst pc
  by_cases pawn : k = .pawn
  · subst k
    rw [if_pos rfl] at how
    refine ⟨?_,by simp⟩
    have way := how.1
    rw [turn] at way
    exact way.imp (fun v => ⟨v.1,v.2.1⟩) (fun v => v.imp
      (fun z => ⟨z.1,z.2.1,z.2.2.1⟩) (fun z => z.1))
  rw [if_neg pawn] at how
  rcases how.2 with reach|⟨_,castle⟩
  · cases k <;> simp_all [Reaches,route]
  · have off : m.dst.2 ≠ homeRank p.turn := by rw [turn]; exact rank
    rcases castle with h|h <;> rw [h.2.1] at off <;> exact (off rfl).elim

set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

private theorem dist (k : Kind) : ∀ a, Far a k → ∀ s, secondRisk s → ¬ route a s k := by
  cases k <;> decide +kernel

private theorem front (k : Kind) :
    ∀ a, Cold (fun _ => some ⟨.white,.pawn⟩) a k → ∀ s, firstRisk s → route a s k →
      (k = .bishop ∧ a = (2,0) ∧ Between a (3,1) s) ∨
      (k = .rook ∧ a = (7,0) ∧ Between a (7,1) s) := by
  cases k <;> decide +kernel

private theorem leave {p : Position} {m : Move} {x : Square} {k : Kind}
    (turn : p.turn = .white) (off : m.dst.2 ≠ 0) (full : p.board m.dst ≠ none)
    (ne : x ≠ m.dst) (h : (play p m).board x = some ⟨.white,k⟩) :
    m.src ≠ x ∧ p.board x = some ⟨.white,k⟩ := by
  have away (i : Fin 8) : m.dst ≠ (i,homeRank p.turn) := by
    intro e
    rw [e,turn] at off
    exact off rfl
  simp only [play,away,and_false,if_false,full,Function.update_of_ne ne] at h
  by_cases same : x = m.src
  · rw [same,Function.update_self] at h; contradiction
  · exact ⟨Ne.symm same,by rwa [Function.update_of_ne same] at h⟩

theorem no_pair {p q : Position} {m r : Move}
    (guard : Screen p) (l : Legal p m) (full : p.board m.dst ≠ none)
    (risk : firstRisk m.dst) (turn : q.turn = .white)
    (clear : ∀ x pc, q.board x = some pc → pc.color = .white → ¬ inside .black x)
    (trace : ∀ x j, q.board x = some ⟨.white,j⟩ → (play p m).board x = some ⟨.white,j⟩)
    (lr : Legal q r) : ¬ secondRisk r.dst := by
  intro danger
  obtain ⟨⟨c,k⟩,src,col,_⟩ := lr.1
  change c = q.turn at col
  rw [turn] at col
  subst c
  have off : ∀ s, secondRisk s → s.2 ≠ 0 := by decide
  have fast : ¬ Far r.src k := fun low =>
    dist _ _ low _ danger (path turn lr src (off _ danger)).1
  have near : ∀ s, firstRisk s → inside .black s ∧ s.2 ≠ 0 := by decide
  have ne : r.src ≠ m.dst := fun e => clear _ _ src rfl (e.symm ▸ (near _ risk).1)
  have w : p.turn = .white := guard.1.1
  obtain ⟨apart,old⟩ := leave w (near _ risk).2 full ne (trace _ _ src)
  have g := guard.2.2 r.src
  rw [Guard,old] at g
  have other := g rfl fast m.src
  obtain ⟨⟨e,j⟩,src',color,_⟩ := l.1
  change e = p.turn at color
  rw [w] at color
  subst e
  rw [Other,src'] at other
  have cold : Cold p.board m.src j := other rfl apart
  have c' : Cold (fun _ => some ⟨.white,.pawn⟩) m.src j := by
    cases j <;> simp [Cold] at cold ⊢ <;> tauto
  obtain ⟨route',free⟩ := path w l src' (near _ risk).2
  rcases front _ _ c' _ risk route' with ⟨rfl,a,h⟩ | ⟨rfl,a,h⟩
  · have block := free (.inr rfl) _ h
    simp [Cold,a,block] at cold
  · have block := free (.inl rfl) _ h
    simp [Cold,a,block] at cold

#print axioms no_pair
end BlackFour
