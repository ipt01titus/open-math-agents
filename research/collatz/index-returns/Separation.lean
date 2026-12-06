import WordOffsets
namespace Separation
open NinthStep UniversalMeeting WordOffsets

structure Row where
  den : Nat
  rate : Nat
  base : Nat
  slots : Nat
  pop : Nat
  deriving Repr, DecidableEq

def M := 3^63

/-- Values of the fixed 138-step prefix, checked below against the affine recursion. -/
def pairAt : Nat → Nat × Nat
  | 0 => (38685626227668133590597632,50815)
  | 1 => (116056878683004400771792896,152446)
  | 2 => (58028439341502200385896448,76223)
  | 3 => (174085318024506601157689344,228670)
  | 4 => (87042659012253300578844672,114335)
  | 5 => (261127977036759901736534016,343006)
  | 6 => (130563988518379950868267008,171503)
  | 7 => (391691965555139852604801024,514510)
  | 8 => (195845982777569926302400512,257255)
  | 9 => (587537948332709778907201536,771766)
  | 10 => (293768974166354889453600768,385883)
  | 11 => (881306922499064668360802304,1157650)
  | 12 => (440653461249532334180401152,578825)
  | 13 => (1321960383748597002541203456,1736476)
  | 14 => (660980191874298501270601728,868238)
  | 15 => (330490095937149250635300864,434119)
  | 16 => (991470287811447751905902592,1302358)
  | 17 => (495735143905723875952951296,651179)
  | 18 => (1487205431717171627858853888,1953538)
  | 19 => (743602715858585813929426944,976769)
  | 20 => (2230808147575757441788280832,2930308)
  | 21 => (1115404073787878720894140416,1465154)
  | 22 => (557702036893939360447070208,732577)
  | 23 => (1673106110681818081341210624,2197732)
  | 24 => (836553055340909040670605312,1098866)
  | 25 => (418276527670454520335302656,549433)
  | 26 => (1254829583011363561005907968,1648300)
  | 27 => (627414791505681780502953984,824150)
  | 28 => (313707395752840890251476992,412075)
  | 29 => (941122187258522670754430976,1236226)
  | 30 => (470561093629261335377215488,618113)
  | 31 => (1411683280887784006131646464,1854340)
  | 32 => (705841640443892003065823232,927170)
  | 33 => (352920820221946001532911616,463585)
  | 34 => (1058762460665838004598734848,1390756)
  | 35 => (529381230332919002299367424,695378)
  | 36 => (264690615166459501149683712,347689)
  | 37 => (794071845499378503449051136,1043068)
  | 38 => (397035922749689251724525568,521534)
  | 39 => (198517961374844625862262784,260767)
  | 40 => (595553884124533877586788352,782302)
  | 41 => (297776942062266938793394176,391151)
  | 42 => (893330826186800816380182528,1173454)
  | 43 => (446665413093400408190091264,586727)
  | 44 => (1339996239280201224570273792,1760182)
  | 45 => (669998119640100612285136896,880091)
  | 46 => (2009994358920301836855410688,2640274)
  | 47 => (1004997179460150918427705344,1320137)
  | 48 => (3014991538380452755283116032,3960412)
  | 49 => (1507495769190226377641558016,1980206)
  | 50 => (753747884595113188820779008,990103)
  | 51 => (2261243653785339566462337024,2970310)
  | 52 => (1130621826892669783231168512,1485155)
  | 53 => (3391865480678009349693505536,4455466)
  | 54 => (1695932740339004674846752768,2227733)
  | 55 => (5087798221017014024540258304,6683200)
  | 56 => (2543899110508507012270129152,3341600)
  | 57 => (1271949555254253506135064576,1670800)
  | 58 => (635974777627126753067532288,835400)
  | 59 => (317987388813563376533766144,417700)
  | 60 => (158993694406781688266883072,208850)
  | 61 => (79496847203390844133441536,104425)
  | 62 => (238490541610172532400324608,313276)
  | 63 => (119245270805086266200162304,156638)
  | 64 => (59622635402543133100081152,78319)
  | 65 => (178867906207629399300243456,234958)
  | 66 => (89433953103814699650121728,117479)
  | 67 => (268301859311444098950365184,352438)
  | 68 => (134150929655722049475182592,176219)
  | 69 => (402452788967166148425547776,528658)
  | 70 => (201226394483583074212773888,264329)
  | 71 => (603679183450749222638321664,792988)
  | 72 => (301839591725374611319160832,396494)
  | 73 => (150919795862687305659580416,198247)
  | 74 => (452759387588061916978741248,594742)
  | 75 => (226379693794030958489370624,297371)
  | 76 => (679139081382092875468111872,892114)
  | 77 => (339569540691046437734055936,446057)
  | 78 => (1018708622073139313202167808,1338172)
  | 79 => (509354311036569656601083904,669086)
  | 80 => (254677155518284828300541952,334543)
  | 81 => (764031466554854484901625856,1003630)
  | 82 => (382015733277427242450812928,501815)
  | 83 => (1146047199832281727352438784,1505446)
  | 84 => (573023599916140863676219392,752723)
  | 85 => (1719070799748422591028658176,2258170)
  | 86 => (859535399874211295514329088,1129085)
  | 87 => (2578606199622633886542987264,3387256)
  | 88 => (1289303099811316943271493632,1693628)
  | 89 => (644651549905658471635746816,846814)
  | 90 => (322325774952829235817873408,423407)
  | 91 => (966977324858487707453620224,1270222)
  | 92 => (483488662429243853726810112,635111)
  | 93 => (1450465987287731561180430336,1905334)
  | 94 => (725232993643865780590215168,952667)
  | 95 => (2175698980931597341770645504,2858002)
  | 96 => (1087849490465798670885322752,1429001)
  | 97 => (3263548471397396012655968256,4287004)
  | 98 => (1631774235698698006327984128,2143502)
  | 99 => (815887117849349003163992064,1071751)
  | 100 => (2447661353548047009491976192,3215254)
  | 101 => (1223830676774023504745988096,1607627)
  | 102 => (3671492030322070514237964288,4822882)
  | 103 => (1835746015161035257118982144,2411441)
  | 104 => (5507238045483105771356946432,7234324)
  | 105 => (2753619022741552885678473216,3617162)
  | 106 => (1376809511370776442839236608,1808581)
  | 107 => (4130428534112329328517709824,5425744)
  | 108 => (2065214267056164664258854912,2712872)
  | 109 => (1032607133528082332129427456,1356436)
  | 110 => (516303566764041166064713728,678218)
  | 111 => (258151783382020583032356864,339109)
  | 112 => (774455350146061749097070592,1017328)
  | 113 => (387227675073030874548535296,508664)
  | 114 => (193613837536515437274267648,254332)
  | 115 => (96806918768257718637133824,127166)
  | 116 => (48403459384128859318566912,63583)
  | 117 => (145210378152386577955700736,190750)
  | 118 => (72605189076193288977850368,95375)
  | 119 => (217815567228579866933551104,286126)
  | 120 => (108907783614289933466775552,143063)
  | 121 => (326723350842869800400326656,429190)
  | 122 => (163361675421434900200163328,214595)
  | 123 => (490085026264304700600489984,643786)
  | 124 => (245042513132152350300244992,321893)
  | 125 => (735127539396457050900734976,965680)
  | 126 => (367563769698228525450367488,482840)
  | 127 => (183781884849114262725183744,241420)
  | 128 => (91890942424557131362591872,120710)
  | 129 => (45945471212278565681295936,60355)
  | 130 => (137836413636835697043887808,181066)
  | 131 => (68918206818417848521943904,90533)
  | 132 => (206754620455253545565831712,271600)
  | 133 => (103377310227626772782915856,135800)
  | 134 => (51688655113813386391457928,67900)
  | 135 => (25844327556906693195728964,33950)
  | 136 => (12922163778453346597864482,16975)
  | 137 => (38766491335360039793593446,50926)
  | 138 => (19383245667680019896796723,25463)
  | _ => (0,0)

def pre (t : Nat) : Row := ⟨1,(pairAt t).1,(pairAt t).2,0,0⟩
def post (e p : Nat) : Row := ⟨2^e,3^p*3^53,3^p*25463,e+1,p⟩
def posts (e : Nat) := (List.range (min (22-e) (e+1)+1)).map (post e)
def forms := (List.range 139).map pre ++ (List.range 23).flatMap posts

set_option maxRecDepth 8192 in
private theorem prefix_ok : ∀ t : Fin 139,
    EveryCell.pair t.val (2^85) 50815=some (pairAt t.val) := by decide +kernel

theorem describes (k t : Nat) (ct : t≤160) : ∃ r∈forms, ∃ c,
    valid r.slots r.pop c=true ∧ r.den*F t (family k)=r.rate*(M*k)+r.base+c := by
  by_cases early : t<139
  · have eq := prefix_ok ⟨t,early⟩
    have path := EveryCell.sound _ _ _ (pairAt t).1 (pairAt t).2 (M*k) eq
    refine ⟨pre t,List.mem_append_left _ (List.mem_map.mpr ⟨t,List.mem_range.mpr early,rfl⟩),0,rfl,?_⟩
    have ff : family k=2^85*(M*k)+50815 := by change 50815+2^85*3^63*k=_; dsimp [M]; ac_rfl
    simp [pre,ff,path]
  · let d := t-138
    obtain ⟨e,p,c,len,ok,eq⟩ := path d (anchor k)
    have cap := (bounds _ _ _ ok).1
    have h : p<min (22-e) (e+1)+1 := by dsimp [d] at len; omega
    have hp : post e p∈posts e := List.mem_map.mpr ⟨p,List.mem_range.mpr h,rfl⟩
    have he : e∈List.range 23 := List.mem_range.mpr (by dsimp [d] at len; omega)
    refine ⟨post e p,List.mem_append_right _ (List.mem_flatMap.mpr ⟨e,he,hp⟩),c,ok,?_⟩
    rw [show t=138+d by dsimp [d]; omega,compose,affine]
    change 2^e*F d (anchor k)=3^p*3^53*(M*k)+3^p*25463+c
    rw [eq]; change 3^p*(25463+3^116*k)+c=_
    rw [show 3^116=3^53*M by decide +kernel]; grind only

def safeSize (r : Row) : Bool :=
  decide (0<r.den ∧ r.den≤2^22 ∧ 0<r.rate ∧ 2^22*(r.base+maxC r.slots r.pop)<M)

set_option maxRecDepth 8192 in
private theorem sizes_ok : forms.all safeSize=true := by decide +kernel

def search (g h : Row) : Bool :=
  every g.slots g.pop (fun c=>
    let v := h.den*(g.base+c)
    let z := v/g.den
    !(decide (v%g.den=0 ∧ h.base≤z) && valid h.slots h.pop (z-h.base)))

def audit (g h : Row) : Bool :=
  if g.rate*h.den=h.rate*g.den then true
  else if h.den*(g.base+maxC g.slots g.pop)<g.den*(h.base+minC h.pop) then true
  else if g.den*(h.base+maxC h.slots h.pop)<h.den*(g.base+minC g.pop) then true
  else if g.pop<h.pop ∨ (g.pop=h.pop ∧ g.slots≤h.slots) then search g h
  else search h g

private theorem search_excludes {g h : Row} {c v : Nat}
    (gp : 0<g.den) (a : valid g.slots g.pop c=true) (b : valid h.slots h.pop v=true)
    (test : search g h=true) (eq : h.den*(g.base+c)=g.den*(h.base+v)) : False := by
  have res := every_sound _ _ c _ a test
  simp only [eq,Nat.mul_div_cancel_left _ gp,Nat.mul_mod_right,Nat.add_sub_cancel_left,
    Nat.le_add_right,b] at res
  contradiction

theorem audit_sound (g h : Row) (gm : g∈forms) (hm : h∈forms) (test : audit g h=true)
    (k l y c v : Nat) (gc : valid g.slots g.pop c=true) (hv : valid h.slots h.pop v=true)
    (gx : g.den*y=g.rate*(M*k)+g.base+c) (hy : h.den*y=h.rate*(M*l)+h.base+v) : k=l := by
  have size (r : Row) (hr : r∈forms) :
      0<r.den ∧ r.den≤2^22 ∧ 0<r.rate ∧ 2^22*(r.base+maxC r.slots r.pop)<M :=
    of_decide_eq_true (List.all_eq_true.mp sizes_ok _ hr)
  have gs := size g gm
  have hs := size h hm
  obtain ⟨_,cg,cl⟩ := bounds _ _ _ gc
  obtain ⟨_,vh,vl⟩ := bounds _ _ _ hv
  have sm1 : h.den*(g.base+c)<M := Nat.lt_of_le_of_lt
    (Nat.mul_le_mul hs.2.1 (Nat.add_le_add_left cl _)) gs.2.2.2
  have sm2 : g.den*(h.base+v)<M := Nat.lt_of_le_of_lt
    (Nat.mul_le_mul gs.2.1 (Nat.add_le_add_left vl _)) hs.2.2.2
  have rel : M*(g.rate*h.den*k)+h.den*(g.base+c)=M*(h.rate*g.den*l)+g.den*(h.base+v) := calc
    _ = h.den*(g.rate*(M*k)+g.base+c) := by grind only
    _ = g.den*(h.den*y) := by rw [←gx]; ac_rfl
    _ = _ := by rw [hy]; grind only
  have same := congrArg (·%M) rel
  simp only [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt sm1,Nat.mod_eq_of_lt sm2] at same
  have rate : g.rate*h.den=h.rate*g.den := by
    unfold audit at test
    split at test
    next yes => exact yes
    next =>
      split at test
      next low =>
        have a := Nat.mul_le_mul_left h.den (Nat.add_le_add_left cl g.base)
        have b := Nat.mul_le_mul_left g.den (Nat.add_le_add_left vh h.base); omega
      next =>
        split at test
        next low =>
          have a := Nat.mul_le_mul_left g.den (Nat.add_le_add_left vl h.base)
          have b := Nat.mul_le_mul_left h.den (Nat.add_le_add_left cg g.base); omega
        next =>
          split at test
          next => exact False.elim (search_excludes gs.1 gc hv test same)
          next => exact False.elim (search_excludes hs.1 hv gc test same.symm)
  rw [same,rate] at rel
  have pos : 0<M*(h.rate*g.den) := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos hs.2.2.1 gs.1)
  have product := Nat.add_right_cancel rel
  simp only [←Nat.mul_assoc] at product
  exact Nat.eq_of_mul_eq_mul_left (by simpa only [Nat.mul_assoc] using pos : 0 < M*h.rate*g.den) product

end Separation
