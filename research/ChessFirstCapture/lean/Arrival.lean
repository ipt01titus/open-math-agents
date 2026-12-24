import Model

/-! What can change inside the first three ranks during an opponent move? -/
namespace FirstCapture
open OMA.S_wp_first_move_advantage_in_chess

def near (d : Color) (s : Square) :=
  s.2 = homeRank d ∨ s.2 = pawnRank d ∨ s.2 = passedRank d

theorem near_off {d : Color} {s : Square} {p : Position} (t : p.turn = d.other)
    (n : near d s) (f : Fin 8) : s ≠ (f,homeRank p.turn) := by
  rintro rfl
  rw [t] at n
  cases d <;> simp [near,Color.other,homeRank,pawnRank,passedRank] at n

def changed (p : Position) (m : Move) : Board :=
  Function.update (Function.update p.board m.src none) m.dst
    ((p.board m.src).map fun pc => match m.promotion with
    | some k => ⟨pc.color,k⟩
    | none => pc)

variable {d : Color} {i : Bool} {p : Position} {m : Move}

theorem noEP (w : Wall d i p) (l : Legal p m) :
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
    · rw [w.ep] at f; cases f

theorem local_change (w : Wall d i p) (l : Legal p m) {s : Square} (n : near d s) :
    (play p m).board s = changed p m s := by
  simp only [play, if_neg (noEP w l), changed]
  split
  · simp only [Function.update_of_ne (near_off w.turn n _)]; rfl
  · split
    · simp only [Function.update_of_ne (near_off w.turn n _)]; rfl
    · rfl

theorem oldFriend (w : Wall d i p) (l : Legal p m) {s : Square} {pc : Piece}
    (e : (play p m).board s = some pc) (c : pc.color = d) : p.board s = some pc := by
  have bad : p.turn ≠ pc.color := by rw [w.turn,c]; exact opp d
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
  simp only [play, if_neg (noEP w l)] at e
  split at e
  · exact castle (7,homeRank p.turn) (5,homeRank p.turn) e
  split at e
  · exact castle (0,homeRank p.turn) (3,homeRank p.turn) e
  exact base e

theorem stays (w : Wall d i p) (l : Legal p m) {s : Square} {k : Kind}
    (n : near d s) (e : p.board s = some ⟨d,k⟩) (ne : s ≠ m.dst) :
    (play p m).board s = some ⟨d,k⟩ := by
  have ns : s ≠ m.src := by
    intro eq
    obtain ⟨a,hs,col,_⟩ := l.1
    rw [← eq, e] at hs
    exact opp d (w.turn.symm.trans (col.symm.trans (congrArg Piece.color (Option.some.inj hs).symm)))
  rw [local_change w l n,changed,Function.update_of_ne ne,Function.update_of_ne ns,e]

theorem local_old (w : Wall d i p) (l : Legal p m) {s : Square} {pc : Piece}
    (n : near d s) (e : (play p m).board s = some pc) (ne : s ≠ m.dst) :
    p.board s = some pc := by
  rw [local_change w l n,changed,Function.update_of_ne ne] at e
  by_cases eq : s = m.src
  · rw [eq,Function.update_self] at e; cases e
  rwa [Function.update_of_ne eq] at e

theorem post_near {s : Square} {k : Kind} (h : post d s k) : near d s := by
  rcases h with ⟨a,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩
  · exact .inr (.inl a)
  · exact .inl rfl
  · exact .inl rfl
  · exact .inr (.inr rfl)

theorem crit_near {s : Square} (h : critical d s) : near d s :=
  .inr (h.imp And.left And.left)

structure Arrival (d : Color) (b : Board) (s : Square) : Prop where
  king : lone d b
  back : knightOnly d b
  guards : ∀ a k, post d a k → a ≠ s → b a = some ⟨d,k⟩
  zone : ∀ a pc, b a = some pc → pc.color = d.other → critical d a → a = s
  enemy : critical d s → ∃ pc, b s = some pc ∧ pc.color = d.other

theorem arrival (w : Wall d i p) (l : Legal p m) :
    Arrival d (play p m).board m.dst := by
  refine ⟨fun s e => w.rest.king s (oldFriend w l e rfl),?_,
    fun a k h => stays w l (post_near h) (w.rest.guards a k h),?_,?_⟩
  · intro s pc e c home
    by_cases ds : s = m.dst
    · subst s
      obtain ⟨hs,pr⟩ := noLanding d p w.turn
        (fun f => w.rest.guards (f,pawnRank d) .pawn (.inl ⟨rfl,rfl⟩)) w.rest.back m l home
      rw [local_change w l (.inl home), changed,Function.update_self,hs,Option.map_some,pr] at e
      rw [← Option.some.inj e]
    exact w.rest.back _ _ (local_old w l (.inl home) e ds) c home
  · intro s pc e c crit
    by_contra ne
    exact w.rest.zone s pc (local_old w l (crit_near crit) e ne) c crit
  · intro crit
    obtain ⟨a,hs,col,_⟩ := l.1
    rw [local_change w l (crit_near crit),changed,Function.update_self,hs,Option.map_some]
    cases m.promotion <;> exact ⟨_,rfl,col.trans w.turn⟩

theorem stable (w : Wall d i p) (l : Legal p m) (quiet : ¬ capture p m)
    (out : ¬ critical d m.dst) : Rest d i (play p m).board := by
  have a := arrival w l
  have avoid {s : Square} {k : Kind} (e : p.board s = some ⟨d,k⟩) : s ≠ m.dst := by
    rintro rfl
    exact quiet (.inl (by rw [e]; simp))
  refine ⟨a.king,a.back,fun s k h => a.guards s k h (avoid (w.rest.guards s k h)),?_,?_,?_⟩
  · intro s pc e col crit
    exact out ((a.zone s pc e col crit) ▸ crit)
  · apply stays w l _ w.rest.knight (avoid w.rest.knight)
    cases i
    · exact .inl rfl
    · exact .inr (.inr rfl)
  · intro pc e col
    exact w.rest.vacant pc (oldFriend w l e col) col
end FirstCapture
