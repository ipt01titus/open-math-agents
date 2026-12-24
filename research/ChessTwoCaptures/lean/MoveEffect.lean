import Arrival

/-!
Effects of an opponent move with no en passant right. Adapted from
FirstCapture in Arrival.lean, with no defensive formation hypothesis.
Credit: @ipt01titus.
-/
namespace TwoCapture
open OMA.S_wp_first_move_advantage_in_chess
open FirstCapture (near near_off changed opp)

variable {d : Color} {p : Position} {m : Move}

private theorem excludesEP (ep : p.enPassant = none) (l : Legal p m) :
    ¬ (p.board m.src = some ⟨p.turn,.pawn⟩ ∧ m.src.1 ≠ m.dst.1 ∧ p.board m.dst = none) := by
  rintro ⟨a,b,c⟩
  obtain ⟨pc,e,_,_,how⟩ := l.1
  rw [a] at e
  have eq := Option.some.inj e
  subst pc
  have h : PawnMove p m := by simpa using how
  rcases h.1 with h|h|h
  · have := h.1; unfold fileOf at this; exact b (Fin.ext (by omega))
  · have := h.1; unfold fileOf at this; exact b (Fin.ext (by omega))
  · rcases h.2 with ⟨q,f,_⟩|f
    · rw [c] at f; cases f
    · rw [ep] at f; cases f

private theorem localEffect (t : p.turn = d.other) (ep : p.enPassant = none) (l : Legal p m) {s : Square} (n : near d s) :
    (play p m).board s = changed p m s := by
  simp only [play, if_neg (excludesEP ep l), changed]
  split
  · simp only [Function.update_of_ne (near_off t n _)]; rfl
  · split
    · simp only [Function.update_of_ne (near_off t n _)]; rfl
    · rfl

theorem oldFriend (t : p.turn = d.other) (ep : p.enPassant = none) (l : Legal p m) {s : Square} {pc : Piece}
    (e : (play p m).board s = some pc) (c : pc.color = d) : p.board s = some pc := by
  have bad : p.turn ≠ pc.color := by rw [t,c]; exact opp d
  have base (v : changed p m s = some pc) : p.board s = some pc := by
    obtain ⟨a,hs,col,_⟩ := l.1
    by_cases ds : s = m.dst
    · rw [changed,ds,Function.update_self,hs,Option.map_some] at v
      cases pr : m.promotion <;> rw [pr] at v <;> have ev := congrArg Piece.color (Option.some.inj v) <;>
        exact (bad (col.symm.trans ev)).elim
    by_cases ss : s = m.src
    · rw [changed,Function.update_of_ne ds,ss,Function.update_self] at v; cases v
    · simpa only [changed, Function.update_of_ne ds, Function.update_of_ne ss] using v
  have castle (a b : Square)
      (v : Function.update (Function.update (changed p m) a none) b
         (some ⟨p.turn,.rook⟩) s = some pc) : p.board s = some pc := by
    by_cases sb : s = b
    · rw [sb,Function.update_self] at v
      exact (bad (congrArg Piece.color (Option.some.inj v))).elim
    rw [Function.update_of_ne sb] at v
    by_cases sa : s = a
    · rw [sa,Function.update_self] at v; cases v
    rw [Function.update_of_ne sa] at v
    exact base v
  simp only [play, if_neg (excludesEP ep l)] at e
  split at e
  · exact castle (7,homeRank p.turn) (5,homeRank p.turn) e
  split at e
  · exact castle (0,homeRank p.turn) (3,homeRank p.turn) e
  exact base e

theorem persist (t : p.turn = d.other) (ep : p.enPassant = none) (l : Legal p m) {s : Square} {k : Kind}
    (n : near d s) (e : p.board s = some ⟨d,k⟩) (ne : s ≠ m.dst) :
    (play p m).board s = some ⟨d,k⟩ := by
  have ns : s ≠ m.src := by
    intro eq
    obtain ⟨a,hs,col,_⟩ := l.1
    rw [← eq, e] at hs
    exact opp d (t.symm.trans (col.symm.trans (congrArg Piece.color (Option.some.inj hs).symm)))
  rw [localEffect t ep l n,changed,Function.update_of_ne ne,Function.update_of_ne ns,e]

theorem empty (t : p.turn = d.other) (ep : p.enPassant = none) (l : Legal p m)
    {s : Square} (n : near d s) (e : p.board s = none) (ne : s ≠ m.dst) :
    (play p m).board s = none := by
  rw [localEffect t ep l n,changed,Function.update_of_ne ne]
  by_cases eq : s = m.src
  · rw [eq,Function.update_self]
  rwa [Function.update_of_ne eq]

theorem arrived (t : p.turn = d.other) (ep : p.enPassant = none) (l : Legal p m)
    (n : near d m.dst) :
    ∃ pc, (play p m).board m.dst = some pc ∧ pc.color = d.other := by
  obtain ⟨a,hs,col,_⟩ := l.1
  rw [localEffect t ep l n,changed,Function.update_self,hs,Option.map_some]
  cases m.promotion <;> exact ⟨_,rfl,col.trans t⟩

theorem hits (t : p.turn = d.other) (ep : p.enPassant = none) (l : Legal p m) :
    FirstCapture.capture p m ↔ p.board m.dst ≠ none := by
  have noEP := excludesEP ep l
  unfold FirstCapture.capture
  rw [t] at noEP ⊢
  constructor
  · rintro (hit | ⟨pawn,diag⟩)
    · exact hit
    · exact fun unoccupied => noEP ⟨pawn,diag,unoccupied⟩
  · exact Or.inl

#print axioms persist
#print axioms empty
#print axioms arrived
#print axioms oldFriend
#print axioms hits
end TwoCapture
