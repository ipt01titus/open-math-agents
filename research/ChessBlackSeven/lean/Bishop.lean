import OMAStatements.S_wp_first_move_advantage_in_chess

/-! A sufficient test for the last Black reply using a single exterior
bishop. All squares are in the official (unreflected) coordinates. -/
namespace BlackBishop
open OMA.S_wp_first_move_advantage_in_chess

def Low (s : Square) : Prop := s.2.val < 4
def Light (s : Square) : Prop := (s.1.val + s.2.val) % 2 = 1

def Reserves (b : Board) : Prop :=
  (∀ a, Low a → b a ≠ some ⟨.white,.queen⟩) ∧
  ∀ a c, Low a → Low c → Light a → Light c →
    b a = some ⟨.white,.bishop⟩ → b c = some ⟨.white,.bishop⟩ → a = c

def Blocked (b : Board) (f : Fin 8) :=
  b (f,4) ≠ none ∨ b (f,5) ≠ none

def Local (b : Board) (f : Fin 8) :=
  ∀ a pc, b a = some pc → pc.color = .white →
    Reaches b pc a (f,6) → Low a

theorem rook_blocked {b : Board} {f : Fin 8} {a : Square}
    (block : Blocked b f) (lo : Low a) (line : RookLine a (f,6)) :
    ¬ Clear b a (f,6) := by
  intro clear
  have align : fileOf a = (f.val : ℤ) := by
    rcases line.2 with h|h
    · exact h
    · simp [rankOf] at h
      unfold Low at lo
      omega
  have h : ∀ i : Fin 8, 4 ≤ i.val → i.val ≤ 5 → b (f,i) = none := by
    intro i low high
    apply clear
    refine ⟨0,1,(i.val : ℤ) - rankOf a,6 - rankOf a,by decide,by decide,?_,?_,?_,?_,?_,?_⟩ <;>
      simp [rankOf,fileOf] at * <;> unfold Low at lo <;> omega
  rcases block with four|five
  · exact four (h 4 (by decide) (by decide))
  · exact five (h 5 (by decide) (by decide))

theorem source {b : Board} {f : Fin 8} {a : Square} {pc : Piece}
    (lo : Low a) (block : Blocked b f) (col : pc.color = .white)
    (nq : pc.kind ≠ .queen) (reach : Reaches b pc a (f,6)) :
    pc.kind = .bishop ∧ BishopLine a (f,6) := by
  have far : 2 < rankDist a (f,6) := by
    unfold Low at lo
    simp [rankDist,rankOf]
    omega
  cases k : pc.kind <;> simp only [Reaches,k] at reach
  · have := reach.2.2
    omega
  · contradiction
  · exact (rook_blocked block lo reach.1 reach.2).elim
  · exact ⟨rfl,reach.1⟩
  · rcases reach with ⟨_,h⟩|⟨_,h⟩ <;> omega
  · have h := reach.2
    simp [rankOf,forward,col] at h
    unfold Low at lo
    omega

theorem lightSource {a : Square} {f : Fin 8} (file : f = 3 ∨ f = 5)
    (line : BishopLine a (f,6)) : Light a := by
  have eq := line.2
  rcases file with rfl|rfl <;> simp [fileDist,fileOf,rankDist,rankOf,Light] at eq ⊢ <;> omega

theorem separate {a : Square} (lo : Low a)
    (d : BishopLine a (3,6)) (f : BishopLine a (5,6)) : False := by
  have h := d.2
  have i := f.2
  simp [fileDist,fileOf,rankDist,rankOf] at h i
  unfold Low at lo
  omega

def step (k : Square) (f : Fin 8) : Move := ⟨k,(f,6),none⟩
def Candidate (p : Position) (k : Square) (f : Fin 8) : Prop :=
  KingStep k (f,6) ∧ (∀ q, p.board (f,6) = some q → q.color ≠ .black) ∧
  Blocked (play p (step k f)).board f ∧ Local (play p (step k f)).board f

theorem kingBoard {p : Position} {k : Square}
    (turn : p.turn = .black) (src : p.board k = some ⟨.black,.king⟩) (f : Fin 8) :
    (play p (step k f)).board =
      Function.update (Function.update p.board k none) (f,6) (some ⟨.black,.king⟩) := by
  simp [play,step,src,turn,homeRank]

theorem blocked_step {p : Position} {k : Square} {f : Fin 8}
    (turn : p.turn = .black) (src : p.board k = some ⟨.black,.king⟩)
    (only : ∀ a, p.board a = some ⟨.black,.king⟩ → a = k)
    (res : Reserves p.board) (c : Candidate p k f)
    (bad : ¬ Legal p (step k f)) :
    ∃ a, Low a ∧ p.board a = some ⟨.white,.bishop⟩ ∧ BishopLine a (f,6) := by
  have pseudo : PseudoLegal p (step k f) := by
    refine ⟨⟨.black,.king⟩,src,turn.symm,?_,?_⟩
    · simpa only [step,turn] using c.2.1
    · exact ⟨rfl,.inl c.1⟩
  have check : InCheck (play p (step k f)).board p.turn := by
    by_contra safe
    exact bad ⟨pseudo,safe⟩
  rw [turn] at check
  obtain ⟨x,hx,a,pc,atA,col,reach⟩ := check
  have atDest : x = (f,6) := by
    by_contra notDst
    rw [kingBoard turn src,Function.update_of_ne notDst] at hx
    by_cases same : x = k
    · simp [same] at hx
    rw [Function.update_of_ne same] at hx
    exact same (only x hx)
  subst x
  have lo := c.2.2.2 a pc atA col reach
  have aNe : a ≠ (f,6) := by
    intro eq
    subst a
    exact (by simp [Low] : ¬ Low (f,6)) lo
  rw [kingBoard turn src,Function.update_of_ne aNe] at atA
  by_cases same : a = k
  · simp [same] at atA
  rw [Function.update_of_ne same] at atA
  change pc.color = .white at col
  have notQ : pc.kind ≠ .queen := by
    intro eq
    apply res.1 a lo
    rw [atA]
    cases pc
    simp_all only
  obtain ⟨kind,line⟩ := source lo c.2.2.1 col notQ reach
  refine ⟨a,lo,?_,line⟩
  rw [atA]
  cases pc
  simp_all only

/-- At least one of two candidate moves is legal. The only possible
remaining exterior attacks on d7 and f7 require two light-squared bishops. -/
theorem dual_exit {p : Position} {k : Square}
    (turn : p.turn = .black) (src : p.board k = some ⟨.black,.king⟩)
    (only : ∀ a, p.board a = some ⟨.black,.king⟩ → a = k)
    (res : Reserves p.board) (d : Candidate p k 3) (f : Candidate p k 5) :
    Legal p (step k 3) ∨ Legal p (step k 5) := by
  by_cases hd : Legal p (step k 3)
  · exact .inl hd
  right
  by_contra hf
  obtain ⟨a,la,pa,da⟩ := blocked_step turn src only res d hd
  obtain ⟨c,lc,pc,fc⟩ := blocked_step turn src only res f hf
  have same := res.2 a c la lc (lightSource (.inl rfl) da) (lightSource (.inr rfl) fc) pa pc
  subst c
  exact separate la da fc

theorem no_mate {p : Position} {k : Square}
    (turn : p.turn = .black) (src : p.board k = some ⟨.black,.king⟩)
    (only : ∀ a, p.board a = some ⟨.black,.king⟩ → a = k)
    (res : Reserves p.board) (d : Candidate p k 3) (f : Candidate p k 5) :
    ¬ Checkmate p := by
  intro mate
  rcases dual_exit turn src only res d f with h|h <;> exact mate.2 ⟨_,h⟩

#print axioms dual_exit
#print axioms no_mate
end BlackBishop
