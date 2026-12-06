import ChessPawnRepairs

/-! A loss on a single-step versus double-step opening produces two distinct winning openings. -/
namespace ChessPawnFork
open ChessPawnScores ChessPawnRepairs ChessPairIndex OMA.S_wp_first_move_advantage_in_chess
open scoped BigOperators

def middle (i j : File) := slow i (d j)
def singles (i j : File) := slow j (s i)
def doubles (i j : File) := direct i (d j)

private theorem align (i j : File) : middle i j = direct j (s i) := by
  change start (20 * singleIndex i + (singleIndex j+1)) = start (20 * singleIndex i + singleIndex j + 1)
  rw [Nat.add_assoc]

theorem fork (i j : File) :
    Guarantees .black (fun o => o = .blackWins) (middle i j) →
      Guarantees .white (fun o => o = .whiteWins) (singles i j) ∧
      Guarantees .white (fun o => o = .whiteWins) (doubles i j) := by
  intro h
  have zero := (pointsMeaning _).2.2.mpr h
  have z := zero
  rw [align] at z
  exact ⟨(pointsMeaning _).1.mp ((lossForcesWin j (s i)).1 z),
    (pointsMeaning _).1.mp ((lossForcesWin i (d j)).2 zero)⟩

/-- The identifiers refer to pairs of first moves in the 20 by 20 opening table. -/
def outerIndex (double : Bool) (p : File × File) : Nat :=
  20 * (singleIndex p.2 + double.toNat) + (singleIndex p.1 + double.toNat)

private theorem indexesUnique : Function.Injective (fun r : Bool × (File × File) => outerIndex r.1 r.2) := by decide +kernel
private theorem indexLegality : ∀ b : Bool, ∀ p : File × File, outerIndex b p < 400 := by decide +kernel

noncomputable def lost : Finset (File × File) := by
  classical
  exact Finset.univ.filter (fun p => Guarantees .black (fun o => o = .blackWins) (middle p.1 p.2))

theorem twiceAsMany : ∃ wins : Finset Nat, wins.card = 2 * lost.card ∧
    ∀ n ∈ wins, legalCode n ∧ Guarantees .white (fun o => o = .whiteWins) (start n) := by
  classical
  let index := fun r : Bool × (File × File) => outerIndex r.1 r.2
  refine ⟨(Finset.univ ×ˢ lost).image index,?_,?_⟩
  · rw [Finset.card_image_of_injective _ indexesUnique, Finset.card_product]; simp
  · intro n hn
    obtain ⟨⟨b,i,j⟩,mem,rfl⟩ := Finset.mem_image.mp hn
    have bad : (i,j) ∈ lost := (Finset.mem_product.mp mem).2
    have pair := fork i j (Finset.mem_filter.mp bad).2
    refine ⟨legalIndex _ (indexLegality b (i,j)),?_⟩
    cases b
    · exact pair.1
    · change Guarantees .white _ (start (20*(singleIndex j+1) + (singleIndex i+1)))
      rw [← Nat.add_assoc]; exact pair.2

#print axioms fork
#print axioms twiceAsMany
end ChessPawnFork
