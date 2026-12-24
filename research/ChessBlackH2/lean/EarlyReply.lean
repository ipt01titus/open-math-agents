import Strategy
namespace BlackH2
open OMA.S_wp_first_move_advantage_in_chess FirstCapture TwoCapture
open ChessExecutable ChessMoveDecisions

def noThirdCheck (p : Position) : Prop :=
  ∀ r, Legal p r → ¬ InCheck (play p r).board .black

instance (p : Position) : Decidable (noThirdCheck p) := by
  unfold noThirdCheck
  infer_instance

def early (p : Position) : Prop :=
  ∀ m, Legal p m → capture p m → noThirdCheck (play (play p m) (toH .black))

instance (p : Position) : Decidable (early p) := by
  unfold early
  infer_instance

set_option maxHeartbeats 48000000
set_option maxRecDepth 65536

private def group (i : Fin 8) :=
  ∀ m, Legal initial.pos m → m.src.1 = i →
    early (play (play initial.pos m) (first .black))

private instance (i : Fin 8) : Decidable (group i) := by unfold group; infer_instance

private theorem file0 : group 0 := by decide +kernel
private theorem file1 : group 1 := by decide +kernel
private theorem file2 : group 2 := by decide +kernel
private theorem file3 : group 3 := by decide +kernel
private theorem file4 : group 4 := by decide +kernel
private theorem file5 : group 5 := by decide +kernel
private theorem file6 : group 6 := by decide +kernel
private theorem file7 : group 7 := by decide +kernel

theorem early_cert : ∀ m, Legal initial.pos m →
    early (play (play initial.pos m) (first .black)) := by
  intro m lm
  have split : ∀ i : Fin 8, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by decide
  rcases split m.src.1 with h|h|h|h|h|h|h|h
  · exact file0 m lm h
  · exact file1 m lm h
  · exact file2 m lm h
  · exact file3 m lm h
  · exact file4 m lm h
  · exact file5 m lm h
  · exact file6 m lm h
  · exact file7 m lm h

#print axioms early_cert
end BlackH2
