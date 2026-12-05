import ChessHistorySignature
import ChessFourPlyMemory

namespace ChessSixPlySignature
open OMA.S_wp_first_move_advantage_in_chess ChessReachableHistory ChessHistorySignature

private theorem turns {p q : Position} (h : Next p q) : q.turn = p.turn.other := by
  obtain ⟨_,_,rfl⟩ := h; rfl

private theorem different {a b c : Position} (ab : Next a b) (bc : Next b c) :
    a.board ≠ c.board := by
  obtain ⟨x,hx,rfl⟩ := ab
  obtain ⟨y,hy,rfl⟩ := bc
  exact ChessFourPlyMemory.two_ply_changes_board hx hy

private theorem apart {q a b : Position} (different : a.board ≠ b.board) :
    ¬ (Same q a ∧ Same q b) := fun h => different (h.1.1.symm.trans h.2.1)

private theorem other {q a : Position} (different : q.turn ≠ a.turn) : ¬ Same q a :=
  fun same => different same.2.1

private theorem count_three (A B C : Prop) [Decidable A] [Decidable B] [Decidable C]
    (ab : ¬(A ∧ B)) (bc : ¬(B ∧ C)) :
    2 ≤ (if C then 1 else 0) + ((if B then 1 else 0) + (if A then 1 else 0)) ↔ A ∧ C := by
  by_cases a : A <;> by_cases b : B <;> by_cases c : C <;> simp_all

/-- Among the six earlier positions, only plies 0/4 or 1/5 can supply a twice-seen class. -/
theorem shape {a b c d e f : Position} (ab : Next a b) (bc : Next b c) (cd : Next c d)
    (de : Next d e) (ef : Next e f) (q : Position) :
    2 ≤ visits q [f,e,d,c,b,a] ↔ (Same q a ∧ Same q e) ∨ (Same q b ∧ Same q f) := by
  classical
  have two {x : Color} : x.other.other = x := by cases x <;> rfl
  have opposite {x : Color} : x ≠ x.other := by cases x <;> decide
  have bt := turns ab
  have ct : c.turn = a.turn := by rw [turns bc,bt,two]
  have dt : d.turn = a.turn.other := by rw [turns cd,ct]
  have et : e.turn = a.turn := by rw [turns de,dt,two]
  have ft : f.turn = a.turn.other := by rw [turns ef,et]
  have zero : visits q [] = 0 := rfl
  simp only [visits_cons,zero,Nat.add_zero]
  by_cases even : q.turn = a.turn
  · have hb := other (q := q) (a := b) (by rw [even,bt]; exact opposite)
    have hd := other (q := q) (a := d) (by rw [even,dt]; exact opposite)
    have hf := other (q := q) (a := f) (by rw [even,ft]; exact opposite)
    simp only [hb,hd,hf,if_false,Nat.zero_add,false_and,or_false]
    exact @count_three _ _ _ (Classical.propDecidable _) (Classical.propDecidable _) (Classical.propDecidable _) (apart (different ab bc)) (apart (different cd de))
  · have ha := other even
    have hc := other (q := q) (a := c) (by rwa [ct])
    have he := other (q := q) (a := e) (by rwa [et])
    simp only [ha,hc,he,if_false,Nat.zero_add,Nat.add_zero,false_and,false_or]
    exact @count_three _ _ _ (Classical.propDecidable _) (Classical.propDecidable _) (Classical.propDecidable _) (apart (different bc cd)) (apart (different de ef))

def sixth (a b c d e f z : Position) (k : Nat) : Game := ⟨z,k,[f,e,d,c,b,a]⟩

theorem exact_at (color : Color) {a b c d e f z : Position} (ab : Next a b) (bc : Next b c)
    (cd : Next c d) (de : Next d e) (ef : Next e f) (fz : Next f z) (clock : Nat) :
    ChessRestart.Safe color (sixth a b c d e f z clock) ↔
      ¬ ChessRepeatGuard.Attack (fun q => (Same q a ∧ Same q e) ∨ (Same q b ∧ Same q f)) color z clock := by
  let g := sixth a b c d e f z clock
  have eq : twice g = (fun q => (Same q a ∧ Same q e) ∨ (Same q b ∧ Same q f)) :=
    funext (fun q => propext (shape ab bc cd de ef q))
  have clear : ¬ twice g z := by
    rw [eq]
    rintro (⟨_,ze⟩ | ⟨_,zf⟩)
    · exact (different ef fz) ze.1.symm
    · have h := zf.2.1
      rw [turns fz] at h
      cases ht : f.turn <;> simp_all [Color.other]
  have livePast : PlayedPast g := by
    have movable {p r : Position} (h : Next p r) : ¬ Checkmate p := by
      obtain ⟨m,hm,_⟩ := h; exact fun mat => mat.2 ⟨m,hm⟩
    intro p mem
    change p ∈ [f,e,d,c,b,a] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact movable fz
    · exact movable ef
    · exact movable de
    · exact movable cd
    · exact movable bc
    · exact movable ab
  have evalue := ChessRepeatValue.outcome (B := twice g) color g
    (fun p h _ _ => Nat.le_of_lt_succ (Nat.lt_of_not_ge h)) (fun _ h => h) (twice_nonmate livePast) clear
  rw [eq] at evalue
  exact evalue

#print axioms shape
#print axioms exact_at
end ChessSixPlySignature
