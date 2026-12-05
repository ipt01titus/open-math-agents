import ChessNinetySix
namespace ChessPawnPigeonhole
open ChessDisjointChoices ChessPairIndex
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def pairs : List (Nat × Nat) := [(1,0), (81,4), (121,6), (161,8), (201,10), (241,12), (321,16), (361,18), (5,80), (85,84), (125,86), (165,88), (205,90), (245,92), (325,96), (365,98), (7,120), (87,124), (127,126), (167,128), (207,130), (247,132), (327,136), (367,138), (9,160), (89,164), (129,166), (169,168), (209,170), (249,172), (329,176), (369,178), (11,200), (91,204), (131,206), (171,208), (211,210), (251,212), (331,216), (371,218), (13,240), (93,244), (133,246), (173,248), (213,250), (253,252), (333,256), (373,258), (17,320), (97,324), (137,326), (177,328), (217,330), (257,332), (337,336), (377,338), (19,360), (99,364), (139,366), (179,368), (219,370), (259,372), (339,376), (379,378)]
def singles : Finset Nat := {0,4,6,8,10,12,16,18}
def pawnReplies : Finset Nat := {0,1,4,5,6,7,8,9,10,11,12,13,16,17,18,19}
theorem allGood (p : Nat × Nat) (h : p ∈ pairs) : Viable p.1 ∨ Viable p.2 := by
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ChessOpeningPairsA.c1_0
  · exact ChessOpeningPairsA.c81_4
  · exact ChessOpeningPairsA.c121_6
  · exact ChessOpeningPairsA.c161_8
  · exact ChessOpeningPairsA.c201_10
  · exact ChessOpeningPairsA.c241_12
  · exact ChessOpeningPairsA.c321_16
  · exact ChessOpeningPairsA.c361_18
  · exact ChessOpeningPairsB.c5_80
  · exact ChessOpeningPairsB.c85_84
  · exact ChessOpeningPairsB.c125_86
  · exact ChessOpeningPairsB.c165_88
  · exact ChessOpeningPairsB.c205_90
  · exact ChessOpeningPairsB.c245_92
  · exact ChessOpeningPairsB.c325_96
  · exact ChessOpeningPairsB.c365_98
  · exact ChessOpeningPairsC.c7_120
  · exact ChessOpeningPairsC.c87_124
  · exact ChessOpeningPairsC.c127_126
  · exact ChessOpeningPairsC.c167_128
  · exact ChessOpeningPairsC.c207_130
  · exact ChessOpeningPairsC.c247_132
  · exact ChessOpeningPairsC.c327_136
  · exact ChessOpeningPairsC.c367_138
  · exact ChessOpeningPairsD.c9_160
  · exact ChessOpeningPairsD.c89_164
  · exact ChessOpeningPairsD.c129_166
  · exact ChessOpeningPairsD.c169_168
  · exact ChessOpeningPairsD.c209_170
  · exact ChessOpeningPairsD.c249_172
  · exact ChessOpeningPairsD.c329_176
  · exact ChessOpeningPairsD.c369_178
  · exact ChessOpeningPairsE.c11_200
  · exact ChessOpeningPairsE.c91_204
  · exact ChessOpeningPairsE.c131_206
  · exact ChessOpeningPairsE.c171_208
  · exact ChessOpeningPairsE.c211_210
  · exact ChessOpeningPairsE.c251_212
  · exact ChessOpeningPairsE.c331_216
  · exact ChessOpeningPairsE.c371_218
  · exact ChessOpeningPairsF.c13_240
  · exact ChessOpeningPairsF.c93_244
  · exact ChessOpeningPairsF.c133_246
  · exact ChessOpeningPairsF.c173_248
  · exact ChessOpeningPairsF.c213_250
  · exact ChessOpeningPairsF.c253_252
  · exact ChessOpeningPairsF.c333_256
  · exact ChessOpeningPairsF.c373_258
  · exact ChessOpeningPairsG.c17_320
  · exact ChessOpeningPairsG.c97_324
  · exact ChessOpeningPairsG.c137_326
  · exact ChessOpeningPairsG.c177_328
  · exact ChessOpeningPairsG.c217_330
  · exact ChessOpeningPairsG.c257_332
  · exact ChessOpeningPairsG.c337_336
  · exact ChessOpeningPairsG.c377_338
  · exact ChessOpeningPairsH.c19_360
  · exact ChessOpeningPairsH.c99_364
  · exact ChessOpeningPairsH.c139_366
  · exact ChessOpeningPairsH.c179_368
  · exact ChessOpeningPairsH.c219_370
  · exact ChessOpeningPairsH.c259_372
  · exact ChessOpeningPairsH.c339_376
  · exact ChessOpeningPairsH.c379_378
theorem eightReplies : ∃ w ∈ singles, ∃ replies : Finset Nat, 8 ≤ replies.card ∧
    ∀ j ∈ replies, j ∈ pawnReplies ∧ Viable (20*w+j) := by
  have nd : (ends pairs).Nodup := by decide +kernel
  obtain ⟨ys,len,uniq,good⟩ := choices Viable pairs nd allGood
  have indexOK : (ends pairs).all (fun n => decide (n/20 ∈ singles ∧ n%20 ∈ pawnReplies)) = true := by decide +kernel
  have info {n : Nat} (h : n ∈ ys.toFinset) : n/20 ∈ singles ∧ n%20 ∈ pawnReplies :=
    of_decide_eq_true (List.all_eq_true.mp indexOK n (good n (List.mem_toFinset.mp h)).1)
  have size : ys.toFinset.card = 64 := (List.toFinset_card_of_nodup uniq).trans (len.trans rfl)
  obtain ⟨w,hw,hc⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := fun n : Nat => n/20) (s := ys.toFinset) (t := singles) (n := 7) (fun _ h => (info h).1)
    (by rw [size]; decide +kernel)
  let fiber := ys.toFinset.filter (fun n => n/20 = w)
  let f := fun n : Nat => n%20
  have inj : Set.InjOn f (↑fiber : Set Nat) := by
    intro a ha b hb eq
    have ea := (Finset.mem_filter.mp (show a ∈ fiber from ha)).2
    have eb := (Finset.mem_filter.mp (show b ∈ fiber from hb)).2
    change a%20=b%20 at eq; omega
  refine ⟨w,hw,fiber.image f,?_,?_⟩
  · rw [Finset.card_image_of_injOn inj]; exact hc
  · intro j hj; obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨ay,aw⟩ := Finset.mem_filter.mp ha
    have eq : 20*w+f a=a := by dsimp [f]; omega
    exact ⟨(info ay).2,eq.symm ▸ (good a (List.mem_toFinset.mp ay)).2⟩
#print axioms eightReplies
end ChessPawnPigeonhole
