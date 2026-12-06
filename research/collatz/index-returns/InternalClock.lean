import ClockTree
namespace InternalClock
open NinthStep UniversalMeeting Separation ClockTree
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem both {a b : Bool} (h : a=true ∧ b=true) : (a && b)=true := by simp [h.1,h.2]

private def rows3 : List Row := [
  (post 21 1), (post 19 0), (post 20 1), (post 18 0), (post 19 1), (post 17 0), (post 20 2), (post 18 1), (post 16 0), (post 19 2), (post 17 1), (post 15 0), (post 18 2), (post 16 1), (post 19 3), (post 14 0), (post 17 2), (post 15 1), (post 18 3), (post 13 0), (post 16 2), (post 14 1), (post 17 3), (post 12 0), (post 15 2), (post 18 4), (post 13 1), (post 16 3), (post 11 0), (post 14 2), (post 17 4), (post 12 1), (post 15 3), (post 10 0)]

private theorem row_3_0 : (rows3).all (audit (post 21 1))=true := by decide +kernel
private theorem row_3_1 : (rows3).all (audit (post 19 0))=true := by decide +kernel
private theorem row_3_2 : (rows3).all (audit (post 20 1))=true := by decide +kernel
private theorem row_3_3 : (rows3).all (audit (post 18 0))=true := by decide +kernel
private theorem row_3_4 : (rows3).all (audit (post 19 1))=true := by decide +kernel
private theorem row_3_5 : (rows3).all (audit (post 17 0))=true := by decide +kernel
private theorem row_3_6 : (rows3).all (audit (post 20 2))=true := by decide +kernel
private theorem row_3_7 : (rows3).all (audit (post 18 1))=true := by decide +kernel
private theorem row_3_8 : (rows3).all (audit (post 16 0))=true := by decide +kernel
private theorem row_3_9 : (rows3).all (audit (post 19 2))=true := by decide +kernel
private theorem row_3_10 : (rows3).all (audit (post 17 1))=true := by decide +kernel
private theorem row_3_11 : (rows3).all (audit (post 15 0))=true := by decide +kernel
private theorem row_3_12 : (rows3).all (audit (post 18 2))=true := by decide +kernel
private theorem row_3_13 : (rows3).all (audit (post 16 1))=true := by decide +kernel
private theorem row_3_14 : (rows3).all (audit (post 19 3))=true := by decide +kernel
private theorem row_3_15 : (rows3).all (audit (post 14 0))=true := by decide +kernel
private theorem row_3_16 : (rows3).all (audit (post 17 2))=true := by decide +kernel
private theorem row_3_17 : (rows3).all (audit (post 15 1))=true := by decide +kernel
private theorem row_3_18 : (rows3).all (audit (post 18 3))=true := by decide +kernel
private theorem row_3_19 : (rows3).all (audit (post 13 0))=true := by decide +kernel
private theorem row_3_20 : (rows3).all (audit (post 16 2))=true := by decide +kernel
private theorem row_3_21 : (rows3).all (audit (post 14 1))=true := by decide +kernel
private theorem row_3_22 : (rows3).all (audit (post 17 3))=true := by decide +kernel
private theorem row_3_23 : (rows3).all (audit (post 12 0))=true := by decide +kernel
private theorem row_3_24 : (rows3).all (audit (post 15 2))=true := by decide +kernel
private theorem row_3_25 : (rows3).all (audit (post 18 4))=true := by decide +kernel
private theorem row_3_26 : (rows3).all (audit (post 13 1))=true := by decide +kernel
private theorem row_3_27 : (rows3).all (audit (post 16 3))=true := by decide +kernel
private theorem row_3_28 : (rows3).all (audit (post 11 0))=true := by decide +kernel
private theorem row_3_29 : (rows3).all (audit (post 14 2))=true := by decide +kernel
private theorem row_3_30 : (rows3).all (audit (post 17 4))=true := by decide +kernel
private theorem row_3_31 : (rows3).all (audit (post 12 1))=true := by decide +kernel
private theorem row_3_32 : (rows3).all (audit (post 15 3))=true := by decide +kernel
private theorem row_3_33 : (rows3).all (audit (post 10 0))=true := by decide +kernel
private def band3 := Tree.leaf rows3 (both ⟨row_3_0,(both ⟨row_3_1,(both ⟨row_3_2,(both ⟨row_3_3,(both ⟨row_3_4,(both ⟨row_3_5,(both ⟨row_3_6,(both ⟨row_3_7,(both ⟨row_3_8,(both ⟨row_3_9,(both ⟨row_3_10,(both ⟨row_3_11,(both ⟨row_3_12,(both ⟨row_3_13,(both ⟨row_3_14,(both ⟨row_3_15,(both ⟨row_3_16,(both ⟨row_3_17,(both ⟨row_3_18,(both ⟨row_3_19,(both ⟨row_3_20,(both ⟨row_3_21,(both ⟨row_3_22,(both ⟨row_3_23,(both ⟨row_3_24,(both ⟨row_3_25,(both ⟨row_3_26,(both ⟨row_3_27,(both ⟨row_3_28,(both ⟨row_3_29,(both ⟨row_3_30,(both ⟨row_3_31,(both ⟨row_3_32,(both ⟨row_3_33,rfl⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def rows5 : List Row := [
  (post 16 4), (post 11 1)]

private theorem row_5_0 : (rows5).all (audit (post 16 4))=true := by decide +kernel
private theorem row_5_1 : (rows5).all (audit (post 11 1))=true := by decide +kernel
private def band5 := Tree.leaf rows5 (both ⟨row_5_0,(both ⟨row_5_1,rfl⟩)⟩)

private def rows7 : List Row := [
  (post 17 5), (post 9 0), (post 12 2)]

private theorem row_7_0 : (rows7).all (audit (post 17 5))=true := by decide +kernel
private theorem row_7_1 : (rows7).all (audit (post 9 0))=true := by decide +kernel
private theorem row_7_2 : (rows7).all (audit (post 12 2))=true := by decide +kernel
private def band7 := Tree.leaf rows7 (both ⟨row_7_0,(both ⟨row_7_1,(both ⟨row_7_2,rfl⟩)⟩)⟩)

private def rows11 : List Row := [
  (post 16 5), (post 8 0)]

private theorem row_11_0 : (rows11).all (audit (post 16 5))=true := by decide +kernel
private theorem row_11_1 : (rows11).all (audit (post 8 0))=true := by decide +kernel
private def band11 := Tree.leaf rows11 (both ⟨row_11_0,(both ⟨row_11_1,rfl⟩)⟩)

private def rows16 : List Row := [
  (post 15 5), (post 7 0)]

private theorem row_16_0 : (rows16).all (audit (post 15 5))=true := by decide +kernel
private theorem row_16_1 : (rows16).all (audit (post 7 0))=true := by decide +kernel
private def band16 := Tree.leaf rows16 (both ⟨row_16_0,(both ⟨row_16_1,rfl⟩)⟩)

private def rows19 : List Row := [
  (post 16 6), (post 8 1)]

private theorem row_19_0 : (rows19).all (audit (post 16 6))=true := by decide +kernel
private theorem row_19_1 : (rows19).all (audit (post 8 1))=true := by decide +kernel
private def band19 := Tree.leaf rows19 (both ⟨row_19_0,(both ⟨row_19_1,rfl⟩)⟩)

private def rows71 : List Row := [
  (post 0 0), (pre 138)]

private theorem row_71_0 : (rows71).all (audit (post 0 0))=true := by decide +kernel
private theorem row_71_1 : (rows71).all (audit (pre 138))=true := by decide +kernel
private def band71 := Tree.leaf rows71 (both ⟨row_71_0,(both ⟨row_71_1,rfl⟩)⟩)

private def intervals : Tree :=
  (.fork 1026472755200
  (.fork 60076064768
  (.fork 4224139264
  (.fork 704020480
  (.fork 198007040
  (.fork 152780
  (.fork 50926
  (singleton (post 22 0))
  (.fork 101852
  (singleton (post 21 0))
  (singleton (post 20 0))))
  (.fork 132004352
  (.fork 117336064
  band3
  (singleton (post 13 2)))
  (.fork 176005120
  band5
  (singleton (post 14 3)))))
  (.fork 396014080
  (.fork 312893440
  (.fork 264008704
  band7
  (singleton (post 15 4)))
  (.fork 352010240
  (singleton (post 10 1))
  (singleton (post 13 3))))
  (.fork 528017408
  (.fork 469344256
  band11
  (singleton (post 11 2)))
  (.fork 625786880
  (singleton (post 14 4))
  (singleton (post 9 1))))))
  (.fork 1877377024
  (.fork 1188044288
  (.fork 938688512
  (.fork 792028160
  (singleton (post 12 3))
  band16)
  (.fork 1056034816
  (singleton (post 10 2))
  (singleton (post 13 4))))
  (.fork 1584056320
  (.fork 1408040960
  band19
  (singleton (post 11 3)))
  (.fork 1668743168
  (singleton (post 14 5))
  (singleton (post 6 0)))))
  (.fork 2816081920
  (.fork 2376088576
  (.fork 2112069632
  (singleton (post 9 2))
  (singleton (post 12 4)))
  (.fork 2503147520
  (singleton (post 15 6))
  (singleton (post 7 1))))
  (.fork 3337486336
  (.fork 3168112640
  (singleton (post 10 3))
  (singleton (post 13 5)))
  (.fork 3754754048
  (singleton (post 5 0))
  (singleton (post 8 2)))))))
  (.fork 16896557056
  (.fork 8448278528
  (.fork 6336225280
  (.fork 5006295040
  (.fork 4752177152
  (singleton (post 11 4))
  (singleton (post 14 6)))
  (.fork 5632163840
  (singleton (post 6 1))
  (singleton (post 9 3))))
  (.fork 7128273920
  (.fork 6674972672
  (singleton (post 12 5))
  (singleton (post 4 0)))
  (.fork 7509508096
  (singleton (post 15 7))
  (singleton (post 7 2)))))
  (.fork 12672450560
  (.fork 10012590080
  (.fork 9504354304
  (singleton (post 10 4))
  (singleton (post 13 6)))
  (.fork 11264327680
  (singleton (post 5 1))
  (singleton (post 8 3))))
  (.fork 14256547840
  (.fork 13349945344
  (singleton (post 11 5))
  (singleton (post 3 0)))
  (.fork 15019016192
  (singleton (post 14 7))
  (singleton (post 6 2))))))
  (.fork 33793114112
  (.fork 25344901120
  (.fork 20025180160
  (.fork 19008708608
  (singleton (post 9 4))
  (singleton (post 12 6)))
  (.fork 22528655360
  (singleton (post 4 1))
  (singleton (post 7 3))))
  (.fork 28513095680
  (.fork 26699890688
  (singleton (post 10 5))
  (singleton (post 2 0)))
  (.fork 30038032384
  (singleton (post 13 7))
  (singleton (post 5 2)))))
  (.fork 45057310720
  (.fork 40050360320
  (.fork 38017417216
  (singleton (post 8 4))
  (singleton (post 11 6)))
  (.fork 42769676288
  (singleton (post 3 1))
  (singleton (post 14 8))))
  (.fork 53399781376
  (.fork 50689802240
  (singleton (post 6 3))
  (singleton (post 9 5)))
  (.fork 57026191360
  (singleton (post 1 0))
  (singleton (post 12 7))))))))
  (.fork 360458485760
  (.fork 180229242880
  (.fork 106799562752
  (.fork 80100720640
  (.fork 71198310400
  (.fork 67586228224
  (singleton (post 4 2))
  (singleton (post 7 4)))
  (.fork 76034834432
  (singleton (pre 136))
  (singleton (post 10 6))))
  (.fork 90114621440
  (.fork 85539352576
  (singleton (post 2 1))
  (singleton (post 13 8)))
  (.fork 101379604480
  (singleton (post 5 3))
  (singleton (post 8 5)))))
  (.fork 142396620800
  (.fork 120152129536
  (.fork 114052382720
  band71
  (singleton (post 11 7)))
  (.fork 135172456448
  (singleton (post 3 2))
  (singleton (post 6 4))))
  (.fork 160201441280
  (.fork 152069668864
  (singleton (pre 135))
  (singleton (post 9 6)))
  (.fork 171078705152
  (singleton (post 1 1))
  (singleton (post 12 8))))))
  (.fork 266686431232
  (.fork 228104765440
  (.fork 213133557760
  (.fork 202759208960
  (singleton (post 4 3))
  (singleton (post 7 5)))
  (.fork 213599125504
  (singleton (pre 0))
  (singleton (pre 137))))
  (.fork 253147217920
  (.fork 240304259072
  (singleton (post 10 7))
  (singleton (post 2 2)))
  (.fork 256618188800
  (singleton (pre 129))
  (singleton (post 13 9)))))
  (.fork 319702433792
  (.fork 284793241600
  (.fork 270344912896
  (singleton (pre 116))
  (singleton (post 5 4)))
  (.fork 304139337728
  (singleton (pre 134))
  (singleton (post 8 6))))
  (.fork 328493694976
  (.fork 320402882560
  (singleton (pre 2))
  (singleton (post 0 1)))
  (.fork 342157410304
  (singleton (pre 64))
  (singleton (post 11 8)))))))
  (.fork 639404867584
  (.fork 492742639616
  (.fork 437990195200
  (.fork 400031744000
  (.fork 379722924032
  (singleton (post 3 3))
  (singleton (pre 131)))
  (.fork 405518417920
  (singleton (pre 118))
  (singleton (post 6 5))))
  (.fork 479555747840
  (.fork 456209530880
  (singleton (pre 61))
  (singleton (post 9 7)))
  (.fork 480608518144
  (singleton (pre 4))
  (singleton (post 1 2)))))
  (.fork 540689825792
  (.fork 513236377600
  (.fork 506294435840
  (singleton (pre 66))
  (singleton (pre 128)))
  (.fork 533372862464
  (singleton (post 12 9))
  (singleton (pre 115))))
  (.fork 600049713152
  (.fork 569586483200
  (singleton (post 4 4))
  (singleton (pre 133)))
  (.fork 608278675456
  (singleton (pre 120))
  (singleton (post 7 6))))))
  (.fork 811036835840
  (.fork 720916971520
  (.fork 684314820608
  (.fork 656987389952
  (singleton (pre 1))
  (singleton (pre 63)))
  (.fork 719335718912
  (singleton (post 10 8))
  (singleton (pre 6))))
  (.fork 759445848064
  (.fork 739116056576
  (singleton (post 2 3))
  (singleton (pre 68)))
  (.fork 800063488000
  (singleton (pre 130))
  (singleton (pre 117)))))
  (.fork 912419061760
  (.fork 875980390400
  (.fork 831508185088
  (singleton (post 5 5))
  (singleton (pre 73)))
  (.fork 900076666880
  (singleton (pre 60))
  (singleton (pre 122))))
  (.fork 985485279232
  (.fork 959111495680
  (singleton (post 8 7))
  (singleton (pre 3)))
  (.fork 1012588871680
  (singleton (pre 65))
  (singleton (pre 127)))))))))
  (.fork 3741797318656
  (.fork 2025177743360
  (.fork 1438671437824
  (.fork 1200099426304
  (.fork 1081379651584
  (.fork 1066745724928
  (singleton (post 11 9))
  (.fork 1079005675520
  (singleton (pre 114))
  (singleton (pre 8))))
  (.fork 1108676182016
  (.fork 1093736071168
  (singleton (post 3 4))
  (singleton (pre 39)))
  (.fork 1139172966400
  (singleton (pre 70))
  (singleton (pre 132)))))
  (.fork 1350117097472
  (.fork 1247264374784
  (.fork 1216557350912
  (singleton (pre 119))
  (singleton (post 6 6)))
  (.fork 1313974779904
  (singleton (pre 75))
  (singleton (pre 62))))
  (.fork 1403175043072
  (.fork 1368629641216
  (singleton (pre 124))
  (singleton (post 9 8)))
  (.fork 1422326235136
  (singleton (pre 80))
  (singleton (pre 111))))))
  (.fork 1728367820800
  (.fork 1618510610432
  (.fork 1478232113152
  (.fork 1458313363456
  (singleton (pre 5))
  (singleton (pre 36)))
  (.fork 1539709657088
  (singleton (pre 67))
  (singleton (post 12 10))))
  (.fork 1640606203904
  (.fork 1622073671680
  (singleton (pre 10))
  (singleton (post 4 5)))
  (.fork 1663016370176
  (singleton (pre 41))
  (singleton (pre 72)))))
  (.fork 1820827058176
  (.fork 1775897673728
  (.fork 1751960780800
  (singleton (pre 28))
  (singleton (pre 59)))
  (.fork 1800153333760
  (singleton (pre 90))
  (singleton (pre 121))))
  (.fork 1870898659328
  (.fork 1824838123520
  (singleton (pre 15))
  (singleton (post 7 7)))
  (.fork 1944416419840
  (singleton (pre 77))
  (singleton (pre 33)))))))
  (.fork 2737259282432
  (.fork 2427768012800
  (.fork 2158011351040
  (.fork 2104764661760
  (.fork 2052945510400
  (singleton (pre 126))
  (singleton (post 10 9)))
  (.fork 2133491449856
  (singleton (pre 82))
  (singleton (pre 113))))
  (.fork 2217352364032
  (.fork 2187472142336
  (singleton (pre 7))
  (singleton (pre 38)))
  (.fork 2304489029632
  (singleton (pre 69))
  (singleton (pre 25)))))
  (.fork 2592553828352
  (.fork 2460911403008
  (.fork 2433114701824
  (singleton (pre 12))
  (singleton (post 5 6)))
  (.fork 2494528749568
  (singleton (pre 43))
  (singleton (pre 74))))
  (.fork 2700234194944
  (.fork 2663848607744
  (singleton (pre 30))
  (singleton (pre 92)))
  (.fork 2731242684416
  (singleton (pre 123))
  (singleton (pre 17))))))
  (.fork 3281212407808
  (.fork 3072650641408
  (.fork 2844652470272
  (.fork 2806350086144
  (singleton (post 8 8))
  (singleton (pre 79)))
  (.fork 2916626726912
  (singleton (pre 110))
  (singleton (pre 35))))
  (.fork 3157149089792
  (.fork 3079419314176
  (singleton (pre 22))
  (singleton (post 11 10)))
  (.fork 3237021220864
  (singleton (pre 84))
  (singleton (pre 9)))))
  (.fork 3551795347456
  (.fork 3456735641600
  (.fork 3326032740352
  (singleton (pre 40))
  (singleton (pre 71)))
  (.fork 3503921561600
  (singleton (pre 27))
  (singleton (pre 58))))
  (.fork 3649676247040
  (.fork 3641654116352
  (singleton (pre 89))
  (singleton (pre 14)))
  (.fork 3691369201664
  (singleton (post 6 7))
  (singleton (pre 45))))))))
  (.fork 7283308232704
  (.fork 5327697215488
  (.fork 4266982899712
  (.fork 4096866123776
  (.fork 3995775008768
  (.fork 3888832839680
  (singleton (pre 76))
  (singleton (pre 32)))
  (.fork 4050355486720
  (singleton (pre 94))
  (singleton (pre 125))))
  (.fork 4152792973312
  (.fork 4105891020800
  (singleton (pre 19))
  (singleton (post 9 9)))
  (.fork 4209529323520
  (singleton (pre 50))
  (singleton (pre 81)))))
  (.fork 4735725731840
  (.fork 4495249506304
  (.fork 4374944284672
  (singleton (pre 112))
  (singleton (pre 37)))
  (.fork 4608978059264
  (singleton (pre 99))
  (singleton (pre 24))))
  (.fork 4921822806016
  (.fork 4855536025600
  (singleton (pre 86))
  (singleton (pre 11)))
  (.fork 5185107656704
  (singleton (pre 42))
  (singleton (pre 29))))))
  (.fork 6145301282816
  (.fork 5612700172288
  (.fork 5474518564864
  (.fork 5462485368832
  (singleton (pre 91))
  (singleton (pre 16)))
  (.fork 5537055899648
  (singleton (post 7 8))
  (singleton (pre 47))))
  (.fork 5833253453824
  (.fork 5689304940544
  (singleton (pre 78))
  (singleton (pre 109)))
  (.fork 5993664610304
  (singleton (pre 34))
  (singleton (pre 96)))))
  (.fork 6742876356608
  (.fork 6229191557120
  (.fork 6158838628352
  (singleton (pre 21))
  (singleton (post 10 10)))
  (.fork 6314298179584
  (singleton (pre 52))
  (singleton (pre 83))))
  (.fork 7007843123200
  (.fork 6913471283200
  (singleton (pre 101))
  (singleton (pre 26)))
  (.fork 7103590694912
  (singleton (pre 57))
  (singleton (pre 88)))))))
  (.fork 11987329220608
  (.fork 8990499012608
  (.fork 7991550017536
  (.fork 7585738522624
  (.fork 7382738403328
  (singleton (pre 13))
  (singleton (pre 44)))
  (.fork 7777665679360
  (singleton (pre 106))
  (singleton (pre 31))))
  (.fork 8211782041600
  (.fork 8193732247552
  (singleton (pre 93))
  (singleton (pre 18)))
  (.fork 8305585946624
  (singleton (post 8 9))
  (singleton (pre 49)))))
  (.fork 9471451463680
  (.fork 9238260039680
  (.fork 9217956118528
  (singleton (pre 98))
  (singleton (pre 23)))
  (.fork 9343789432832
  (singleton (post 11 11))
  (singleton (pre 54))))
  (.fork 11074111799296
  (.fork 10114316632064
  (singleton (pre 85))
  (singleton (pre 103)))
  (.fork 11378609881088
  (singleton (pre 46))
  (singleton (pre 108))))))
  (.fork 16611171893248
  (.fork 13485752713216
  (.fork 12317677256704
  (.fork 12290602565632
  (singleton (pre 95))
  (singleton (pre 20)))
  (.fork 12458383114240
  (singleton (post 9 10))
  (singleton (pre 51))))
  (.fork 14207181389824
  (.fork 14015686246400
  (singleton (pre 100))
  (singleton (pre 56)))
  (.fork 15171477045248
  (singleton (pre 87))
  (singleton (pre 105)))))
  (.fork 20228633264128
  (.fork 18476520079360
  (.fork 17980998025216
  (singleton (pre 48))
  (singleton (pre 97)))
  (.fork 18687578865664
  (singleton (post 10 11))
  (singleton (pre 53))))
  (.fork 28031372492800
  (.fork 22757219762176
  (singleton (pre 102))
  (singleton (pre 107)))
  (.fork 30342954090496
  (singleton (pre 55))
  (singleton (pre 104))))))))))

private theorem accepts_all : forms.all (accepts intervals)=true := by decide +kernel

theorem table (g h : Row) (gm : g∈forms) (hm : h∈forms) : audit g h=true := by
  have pos (r : Row) (rm : r∈forms) : 0<r.den := by
    have hs : forms.all (fun v=>decide (0<v.den))=true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp hs r rm)
  exact sound intervals g h (pos _ gm) (pos _ hm)
    (List.all_eq_true.mp accepts_all _ gm) (List.all_eq_true.mp accepts_all _ hm)

theorem disjoint (k l t s : Nat) (ct : t≤160) (cs : s≤160)
    (meet : F t (family k)=F s (family l)) : k=l := by
  obtain ⟨g,gm,c,ok,eq⟩ := describes k t ct
  obtain ⟨h,hm,v,vok,eq2⟩ := describes l s cs
  rw [←meet] at eq2
  exact audit_sound g h gm hm (table _ _ gm hm) k l _ c v ok vok eq eq2

#print axioms disjoint
end InternalClock
