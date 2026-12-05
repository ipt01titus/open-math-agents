import ChessMasterRoot
import ChessMasterNakaMate
import ChessMasterGrischukTree
import ChessNc6Index

namespace ChessMasterIndex
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions ChessExecutable ChessBoundedSearch
open ChessMateLookup ChessHistoryDominance
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private def whiteIndex : Index := (.split (5,5) none (.split (2,3) (some ⟨.white,.bishop⟩) (.split (4,3) none (.split (5,4) none (.split (4,4) none (.split (3,3) none (.split (5,2) none (.split (7,2) none (.split (7,4) none (.leaf (entry ChessMasterNakaMate.b70 6 (by decide) ChessMasterNakaMate.m70)) (.leaf (entry ChessMasterNakaMate.b67 5 (by decide) ChessMasterNakaMate.m67))) (.leaf (entry ChessMasterNakaMate.b72 7 (by decide) ChessMasterNakaMate.m72))) (.split (6,3) none (.leaf (entry ChessMasterNakaMate.b76 9 (by decide) ChessMasterNakaMate.m76)) (.leaf (entry ChessMasterNakaMate.b25 1 (by decide) ChessMasterNakaMate.m25)))) (.split (2,0) none (.split (6,2) none (.leaf (entry ChessMasterNakaMate.b2 0 (by decide) ChessMasterNakaMate.m2)) (.leaf (entry ChessMasterNakaMate.b47 2 (by decide) ChessMasterNakaMate.m47))) (.split (6,3) none (.split (6,2) none (.leaf (entry ChessMasterNakaMate.b19 1 (by decide) ChessMasterNakaMate.m19)) (.leaf (entry ChessMasterNakaMate.b59 3 (by decide) ChessMasterNakaMate.m59))) (.split (4,1) none (.leaf (entry ChessMasterNakaMate.b7 0 (by decide) ChessMasterNakaMate.m7)) (.leaf (entry ChessMasterNakaMate.b29 1 (by decide) ChessMasterNakaMate.m29)))))) (.split (5,2) none (.split (6,2) none (.split (3,0) none (.split (7,2) none (.split (5,3) none (.leaf (entry ChessMasterNakaMate.b40 2 (by decide) ChessMasterNakaMate.m40)) (.leaf (entry ChessMasterNakaMate.b13 0 (by decide) ChessMasterNakaMate.m13))) (.leaf (entry ChessMasterNakaMate.b53 3 (by decide) ChessMasterNakaMate.m53))) (.leaf (entry ChessMasterNakaMate.b65 4 (by decide) ChessMasterNakaMate.m65))) (.split (5,3) none (.leaf (entry ChessMasterNakaMate.b78 10 (by decide) ChessMasterNakaMate.m78)) (.leaf (entry ChessMasterNakaMate.b35 1 (by decide) ChessMasterNakaMate.m35)))) (.split (4,4) (some ⟨.white,.knight⟩) (.leaf (entry ChessMasterNakaMate.b5 0 (by decide) ChessMasterNakaMate.m5)) (.leaf (entry ChessMasterNakaMate.b79 11 (by decide) ChessMasterNakaMate.m79))))) (.split (6,3) none (.split (4,5) none (.split (4,2) none (.split (6,2) none (.leaf (entry ChessMasterNakaMate.b75 8 (by decide) ChessMasterNakaMate.m75)) (.leaf (entry ChessMasterNakaMate.b77 9 (by decide) ChessMasterNakaMate.m77))) (.leaf (entry ChessMasterNakaMate.b27 1 (by decide) ChessMasterNakaMate.m27))) (.split (5,4) (some ⟨.black,.rook⟩) (.split (7,4) none (.leaf (entry ChessMasterNakaMate.b71 6 (by decide) ChessMasterNakaMate.m71)) (.leaf (entry ChessMasterNakaMate.b69 5 (by decide) ChessMasterNakaMate.m69))) (.leaf (entry ChessMasterNakaMate.b1 0 (by decide) ChessMasterNakaMate.m1)))) (.split (3,0) none (.split (4,1) none (.split (5,2) none (.leaf (entry ChessMasterNakaMate.b0 0 (by decide) ChessMasterNakaMate.m0)) (.leaf (entry ChessMasterNakaMate.b43 2 (by decide) ChessMasterNakaMate.m43))) (.leaf (entry ChessMasterNakaMate.b26 1 (by decide) ChessMasterNakaMate.m26))) (.leaf (entry ChessMasterNakaMate.b54 3 (by decide) ChessMasterNakaMate.m54))))) (.split (4,3) (some ⟨.white,.queen⟩) (.split (5,4) none (.split (7,4) none (.leaf (entry ChessMasterNakaMate.b74 8 (by decide) ChessMasterNakaMate.m74)) (.leaf (entry ChessMasterNakaMate.b55 3 (by decide) ChessMasterNakaMate.m55))) (.leaf (entry ChessMasterNakaMate.b73 7 (by decide) ChessMasterNakaMate.m73))) (.split (2,0) none (.split (6,2) none (.leaf (entry ChessMasterNakaMate.b6 0 (by decide) ChessMasterNakaMate.m6)) (.leaf (entry ChessMasterNakaMate.b28 1 (by decide) ChessMasterNakaMate.m28))) (.split (6,3) none (.split (4,2) none (.split (6,2) none (.split (7,2) none (.leaf (entry ChessMasterNakaMate.b41 2 (by decide) ChessMasterNakaMate.m41)) (.leaf (entry ChessMasterNakaMate.b58 3 (by decide) ChessMasterNakaMate.m58))) (.leaf (entry ChessMasterNakaMate.b57 3 (by decide) ChessMasterNakaMate.m57))) (.leaf (entry ChessMasterNakaMate.b46 2 (by decide) ChessMasterNakaMate.m46))) (.split (3,0) none (.leaf (entry ChessMasterNakaMate.b45 2 (by decide) ChessMasterNakaMate.m45)) (.leaf (entry ChessMasterNakaMate.b56 3 (by decide) ChessMasterNakaMate.m56))))))) (.split (7,3) none (.split (4,1) none (.split (2,0) none (.split (1,2) none (.leaf (entry ChessMasterNakaMate.b30 1 (by decide) ChessMasterNakaMate.m30)) (.leaf (entry ChessMasterNakaMate.b8 0 (by decide) ChessMasterNakaMate.m8))) (.split (4,3) none (.leaf (entry ChessMasterNakaMate.b49 2 (by decide) ChessMasterNakaMate.m49)) (.leaf (entry ChessMasterNakaMate.b14 0 (by decide) ChessMasterNakaMate.m14)))) (.split (5,2) none (.split (4,3) none (.split (5,4) none (.leaf (entry ChessMasterNakaMate.b64 4 (by decide) ChessMasterNakaMate.m64)) (.leaf (entry ChessMasterNakaMate.b66 4 (by decide) ChessMasterNakaMate.m66))) (.leaf (entry ChessMasterNakaMate.b44 2 (by decide) ChessMasterNakaMate.m44))) (.split (4,3) none (.leaf (entry ChessMasterNakaMate.b62 3 (by decide) ChessMasterNakaMate.m62)) (.leaf (entry ChessMasterNakaMate.b36 1 (by decide) ChessMasterNakaMate.m36))))) (.split (4,5) none (.split (4,3) none (.split (4,1) none (.leaf (entry ChessMasterNakaMate.b16 0 (by decide) ChessMasterNakaMate.m16)) (.split (5,3) none (.leaf (entry ChessMasterNakaMate.b9 0 (by decide) ChessMasterNakaMate.m9)) (.leaf (entry ChessMasterNakaMate.b15 0 (by decide) ChessMasterNakaMate.m15)))) (.split (5,3) none (.leaf (entry ChessMasterNakaMate.b50 2 (by decide) ChessMasterNakaMate.m50)) (.leaf (entry ChessMasterNakaMate.b37 1 (by decide) ChessMasterNakaMate.m37)))) (.split (4,1) none (.leaf (entry ChessMasterNakaMate.b33 1 (by decide) ChessMasterNakaMate.m33)) (.split (5,4) none (.leaf (entry ChessMasterNakaMate.b20 1 (by decide) ChessMasterNakaMate.m20)) (.leaf (entry ChessMasterNakaMate.b61 3 (by decide) ChessMasterNakaMate.m61))))))) (.split (5,5) (some ⟨.black,.king⟩) (.split (4,5) none (.split (3,0) none (.split (5,2) none (.split (6,2) none (.split (7,2) none (.split (4,3) none (.split (3,4) none (.split (6,4) none (.leaf (entry ChessMasterNakaMate.b21 1 (by decide) ChessMasterNakaMate.m21)) (.leaf (entry ChessMasterNakaMate.b4 0 (by decide) ChessMasterNakaMate.m4))) (.leaf (entry ChessMasterNakaMate.b39 1 (by decide) ChessMasterNakaMate.m39))) (.leaf (entry ChessMasterNakaMate.b22 1 (by decide) ChessMasterNakaMate.m22))) (.leaf (entry ChessMasterNakaMate.b24 1 (by decide) ChessMasterNakaMate.m24))) (.leaf (entry ChessMasterNakaMate.b23 1 (by decide) ChessMasterNakaMate.m23))) (.leaf (entry ChessMasterNakaMate.b80 12 (by decide) ChessMasterNakaMate.m80))) (.leaf (entry ChessMasterNakaMate.b81 13 (by decide) ChessMasterNakaMate.m81))) (.split (3,7) (some ⟨.black,.queen⟩) (.leaf (entry ChessMasterNakaMate.b3 0 (by decide) ChessMasterNakaMate.m3)) (.leaf (entry ChessMasterNakaMate.b18 0 (by decide) ChessMasterNakaMate.m18)))) (.split (5,5) (some ⟨.white,.knight⟩) (.split (3,0) none (.split (6,4) none (.split (3,4) none (.leaf (entry ChessMasterNakaMate.b42 2 (by decide) ChessMasterNakaMate.m42)) (.leaf (entry ChessMasterNakaMate.b51 2 (by decide) ChessMasterNakaMate.m51))) (.split (6,4) (some ⟨.white,.queen⟩) (.leaf (entry ChessMasterNakaMate.b10 0 (by decide) ChessMasterNakaMate.m10)) (.leaf (entry ChessMasterNakaMate.b31 1 (by decide) ChessMasterNakaMate.m31)))) (.split (4,5) none (.split (4,4) none (.leaf (entry ChessMasterNakaMate.b52 3 (by decide) ChessMasterNakaMate.m52)) (.leaf (entry ChessMasterNakaMate.b68 5 (by decide) ChessMasterNakaMate.m68))) (.split (3,4) (some ⟨.black,.queen⟩) (.leaf (entry ChessMasterNakaMate.b63 3 (by decide) ChessMasterNakaMate.m63)) (.leaf (entry ChessMasterNakaMate.b82 14 (by decide) ChessMasterNakaMate.m82))))) (.split (4,5) none (.split (4,3) none (.split (6,3) none (.leaf (entry ChessMasterNakaMate.b17 0 (by decide) ChessMasterNakaMate.m17)) (.leaf (entry ChessMasterNakaMate.b12 0 (by decide) ChessMasterNakaMate.m12))) (.split (4,1) none (.split (7,4) none (.leaf (entry ChessMasterNakaMate.b48 2 (by decide) ChessMasterNakaMate.m48)) (.leaf (entry ChessMasterNakaMate.b32 1 (by decide) ChessMasterNakaMate.m32))) (.leaf (entry ChessMasterNakaMate.b11 0 (by decide) ChessMasterNakaMate.m11)))) (.split (5,5) (some ⟨.black,.bishop⟩) (.split (5,4) none (.leaf (entry ChessMasterNakaMate.b60 3 (by decide) ChessMasterNakaMate.m60)) (.leaf (entry ChessMasterNakaMate.b38 1 (by decide) ChessMasterNakaMate.m38))) (.split (3,0) none (.leaf (entry ChessMasterNakaMate.b34 1 (by decide) ChessMasterNakaMate.m34)) (.leaf (entry ChessMasterNakaMate.b83 15 (by decide) ChessMasterNakaMate.m83))))))))

structure BlackEntry where
  pos : Position
  safe : ChessRestart.Safe .black (fresh pos)

private def blackEntry {p k n} (pass : ChessClockSearch.test .white n p k = true) : BlackEntry := by
  refine ⟨p,?_⟩
  have freshPass := ChessClockBounded.monotone (Nat.le_refl _) (Nat.zero_le k) pass
  have attack := ChessClockSearch.sound freshPass
  apply ChessDrawSearch.goal_mono (ChessClockRepetition.fresh_win .white p attack)
  rintro o rfl
  simp [nonloss,winOf,Color.other]


def blackRows := [blackEntry ChessMasterGrischukTree.t4, blackEntry ChessMasterGrischukTree.t3, blackEntry ChessMasterGrischukTree.t6, blackEntry ChessMasterGrischukTree.t5, blackEntry ChessMasterGrischukTree.t2, blackEntry ChessMasterGrischukTree.t1, blackEntry ChessMasterGrischukTree.t10, blackEntry ChessMasterGrischukTree.t9, blackEntry ChessMasterGrischukTree.t14, blackEntry ChessMasterGrischukTree.t13, blackEntry ChessMasterGrischukTree.t12, blackEntry ChessMasterGrischukTree.t11, blackEntry ChessMasterGrischukTree.t8, blackEntry ChessMasterGrischukTree.t7, blackEntry ChessMasterGrischukTree.t0]

def tactical (c : Color) (p : Position) : Bool :=
  if c = .white then ChessMateLookup.hit p whiteIndex else blackRows.any (fun e => ChessSafetyGraph.posEq p e.pos)
theorem tactical_sound (c : Color) (p : Position) (yes : tactical c p = true) : ChessRestart.Safe c (fresh p) := by
  cases c with
  | white => exact hit_sound _ yes
  | black =>
    obtain ⟨e,_,found⟩ := List.any_eq_true.mp yes
    exact (ChessSafetyGraph.posEq_sound found) ▸ e.safe

def cache : ChessCachedSearch.Cache where
  hit c p := tactical c p || ChessMasterCornerCache.hit p || ChessNc6Index.cache.hit c p
  sound c p h := by
    rcases Bool.or_eq_true_iff.mp h with master | earlier
    · rcases Bool.or_eq_true_iff.mp master with tactic | shelter
      · exact tactical_sound c p tactic
      · exact ChessMasterCornerCache.cache.sound c p shelter
    · exact ChessNc6Index.cache.sound c p earlier

theorem tests : cache.hit .white ChessMasterNakaMate.b83 = true ∧
    cache.hit .black ChessMasterGrischukTree.b0 = true ∧ cache.hit .white initial.pos = false ∧
    cache.hit .black initial.pos = false := by decide +kernel

theorem root_sufficient (c : Color) (pass : ChessMasterRoot.solveWith cache c 7 [] initial = true) :
    ChessRestart.Safe c initial :=
  ChessMasterRoot.soundWith cache c 7 [] initial ChessIrreversible.initial_past pass

#print axioms tests
#print axioms root_sufficient
end ChessMasterIndex
