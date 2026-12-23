import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace DiceAudit
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

-- Order UJ UQ UR UD US PJ PQ PR PD PS.
structure Row where
  o : ℤ
  j : ℤ
  r : ℤ
  h : ℤ
  s : ℤ
  i : ℤ
  k : ℤ
  l : ℤ
  g : ℤ
  p : ℤ
  deriving DecidableEq, Repr

def Row.Valid (z : Row) : Prop :=
  0 ≤ z.o ∧ 0 ≤ z.j ∧ 0 ≤ z.r ∧ 0 ≤ z.h ∧ 0 ≤ z.s ∧ 0 ≤ z.i ∧
  0 ≤ z.k ∧ 0 ≤ z.l ∧ 0 ≤ z.g ∧ 0 ≤ z.p ∧
  z.o + z.j - z.r + z.h + z.l - 2*z.g + 2*z.p = 1 ∧
  z.i - z.j + z.r - z.s + z.k - 2*z.l + 3*z.g - 2*z.p = 0 ∧
  z.r - 2*z.h + 2*z.s - z.k + z.l - z.p = 0

def budget (x : ℤ) := (List.range (x+1).toNat).map (fun n : ℕ => (n : ℤ))
theorem fits (x k : ℤ) (l : 0 ≤ k) (u : k ≤ x) : k ∈ budget x := by
  simp only [budget, List.mem_map, List.mem_range]
  exact ⟨k.toNat, by omega, by omega⟩
theorem nonneg {x k : ℤ} (h : k ∈ budget x) : 0 ≤ k := by
  simp only [budget, List.mem_map] at h
  obtain ⟨v, _, rfl⟩ := h
  omega

def materialize (o i j s r k p : ℤ) : List Row :=
  let x : ℤ := 1 - (o:ℤ) - j + r - 2*(p:ℤ)
  let y : ℤ := (j:ℤ) - i - r + s - k + 2*(p:ℤ)
  let z : ℤ := (k:ℤ) + p - r - 2*(s:ℤ)
  let h := 3*x+2*y+z
  let g := 4*x+3*y+2*z
  let l := 6*x+4*y+3*z
  if 0 ≤ h ∧ 0 ≤ g ∧ 0 ≤ l then [⟨o,j,r,h,s,i,k,l,g,p⟩] else []

def rows : List Row :=
  (budget 1).flatMap fun o =>
  (budget 1).flatMap fun i =>
  (budget 3).flatMap fun j =>
  (budget 3).flatMap fun s =>
  (budget (6-6*o-4*i-2*j-2*s)).flatMap fun r =>
  (budget (6-6*o-4*i-2*j-2*s-r)).flatMap fun k =>
  (budget (6-6*o-4*i-2*j-2*s-r-k)).flatMap fun p =>
  materialize o i j s r k p

theorem rowComplete (z : Row) (hz : z.Valid) : z ∈ rows := by
  rcases z with ⟨o,j,r,h,s,i,k,l,g,p⟩
  simp only [Row.Valid] at hz
  have bound : 6*o+4*i+2*j+2*s+r+k+l+p = 6 := by omega
  simp only [rows, List.mem_flatMap]
  refine ⟨o, ?_, i, ?_, j, ?_, s, ?_, r, ?_, k, ?_, p, ?_, ?_⟩
  all_goals try (apply fits <;> omega)
  dsimp only [materialize]
  split
  · simp only [List.mem_singleton, Row.mk.injEq, true_and, and_true]
    omega
  · omega

theorem rowSound (z : Row) (hz : z ∈ rows) : z.Valid := by
  simp only [rows, List.mem_flatMap] at hz
  rcases hz with ⟨o,ho,i,hi,j,hj,s,hs,r,hr,k,hk,p,hp,hz⟩
  have no := nonneg ho
  have ni := nonneg hi
  have nj := nonneg hj
  have ns := nonneg hs
  have nr := nonneg hr
  have nk := nonneg hk
  have np := nonneg hp
  dsimp only [materialize] at hz
  split at hz
  · simp only [List.mem_singleton] at hz
    subst z
    simp only [Row.Valid]
    omega
  · simp at hz

theorem rowCount : rows.length = 123 := by decide +kernel

def forced : Row := ⟨0,1,0,0,0,1,0,0,0,0⟩
theorem forcedMembership : forced ∈ rows := by
  apply rowComplete
  unfold Row.Valid forced
  decide



-- Gamma of each supplied score, expanded by the (i,j) -> (i',j') rule.
-- Each mixed term is counted once. The endpoint arguments are tenths.
def Test (v : Row → ℤ) : Bool :=
  rows.all (fun z => decide (v z ≤ 0)) && decide (v forced < 0)

theorem testSound {v : Row → ℤ} (h : Test v = true) :
    (∀ z : Row, z.Valid → v z ≤ 0) ∧ v forced < 0 := by
  simp only [Test, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨fun z hz => h.1 z (rowComplete z hz), h.2⟩

def gamma00 (z : Row) : ℤ :=
    (-2374560000000000)*z.o +
    (-289654364008000)*z.j +
    (184357543439980)*z.r +
    (-15329637810400)*z.h +
    (-279362520975680)*z.s +
    (-2374560000000000)*z.i +
    (7953600592800)*z.k +
    (180664351349760)*z.l +
    (-540739340984160)*z.g +
    (528853146486960)*z.p +
    (2374560000000000)*z.o*z.o +
    (-380587521713760)*z.j*z.i +
    (164398000548240)*z.r*z.i +
    (583522047684280)*z.h*z.i +
    (-953335618804840)*z.s*z.i +
    (300428316933080)*z.j*z.j +
    (-664828460872560)*z.r*z.j +
    (398778973788640)*z.h*z.j +
    (196341501930520)*z.s*z.j +
    (-180621706626720)*z.j*z.k +
    (-228656026431000)*z.r*z.k +
    (1075059138457140)*z.h*z.k +
    (-1212487220657400)*z.s*z.k +
    (605984572686180)*z.r*z.r +
    (-1400020841357760)*z.h*z.r +
    (710157624508600)*z.s*z.r +
    (782439898895220)*z.j*z.l +
    (-397809445792580)*z.r*z.l +
    (-571261099904780)*z.h*z.l +
    (1306419973604320)*z.s*z.l +
    (1262069299097880)*z.h*z.h +
    (-2058780001381840)*z.s*z.h +
    (-1369057136346920)*z.j*z.g +
    (1542597437684360)*z.r*z.g +
    (-854436829192760)*z.h*z.g +
    (-492374037935080)*z.s*z.g +
    (1091402861070040)*z.s*z.s +
    (1156794375585340)*z.j*z.p +
    (-1688163730018000)*z.r*z.p +
    (1849735917570460)*z.h*z.p +
    (-673642944155520)*z.s*z.p +
    (2374560000000000)*z.i*z.i +
    (748240689255840)*z.k*z.i +
    (-897663961499040)*z.l*z.i +
    (980233790767200)*z.g*z.i +
    (-222374877369120)*z.p*z.i +
    (378370081599840)*z.k*z.k +
    (-835842441496320)*z.l*z.k +
    (502562233856160)*z.g*z.k +
    (256666945510080)*z.p*z.k +
    (716999610149280)*z.l*z.l +
    (-1660739201449920)*z.g*z.l +
    (793616647829760)*z.p*z.l +
    (1482543010506240)*z.g*z.g +
    (-2374560000000000)*z.p*z.g +
    (1273716755111520)*z.p*z.p

def moment00 (t : ℤ) (z : Row) : ℤ :=
    (366516059620320)*((10-t)*z.i - t*z.o) +
    (117188508638880)*((10-t)*z.k - t*z.j) +
    (-782426498211360)*((10-t)*z.l - t*z.r) +
    (1330475979144960)*((10-t)*z.g - t*z.h) +
    (-1213287470506080)*((10-t)*z.p - t*z.s)

def gamma01 (z : Row) : ℤ :=
    (-2264605182113904)*z.o +
    (-210754993569759)*z.j +
    (34212245083776)*z.r +
    (104410444031460)*z.h +
    (-316814196715299)*z.s +
    (-2329525022476428)*z.i +
    (-83224993215978)*z.k +
    (230467560415452)*z.l +
    (-453202967960406)*z.g +
    (361734179174028)*z.p +
    (2374560000000000)*z.o*z.o +
    (-315542577505554)*z.j*z.i +
    (1010646492744960)*z.r*z.i +
    (-1049119004416410)*z.h*z.i +
    (738522722737332)*z.s*z.i +
    (256560302815911)*z.j*z.j +
    (-560316936748716)*z.r*z.j +
    (351123689037267)*z.h*z.j +
    (158699398366395)*z.s*z.j +
    (-153452658760011)*z.j*z.k +
    (-205227473146002)*z.r*z.k +
    (936938966292342)*z.h*z.k +
    (-1083053263457313)*z.s*z.k +
    (533544857922636)*z.r*z.r +
    (-1277132844623616)*z.h*z.r +
    (719370100964340)*z.s*z.r +
    (676999894443282)*z.j*z.l +
    (-384397184297304)*z.r*z.l +
    (-478838134857114)*z.h*z.l +
    (1146850908591276)*z.s*z.l +
    (1181540468153880)*z.h*z.h +
    (-2008821837878973)*z.s*z.h +
    (-1147268486263572)*z.j*z.g +
    (1436155665912900)*z.r*z.g +
    (-839687965725384)*z.h*z.g +
    (-296039206739628)*z.s*z.g +
    (1080544154312844)*z.s*z.s +
    (994721261478921)*z.j*z.p +
    (-1630003934096982)*z.r*z.p +
    (1763598967941726)*z.h*z.p +
    (-774729417780405)*z.s*z.p +
    (2374560000000000)*z.i*z.i +
    (80046047802672)*z.k*z.i +
    (-540959284507158)*z.l*z.i +
    (1979210774264544)*z.g*z.i +
    (-1681072254786240)*z.p*z.i +
    (293759011693440)*z.k*z.k +
    (-661652501329440)*z.l*z.k +
    (399700537994880)*z.g*z.k +
    (186168726277920)*z.p*z.k +
    (636529181617440)*z.l*z.l +
    (-1510682712415200)*z.g*z.l +
    (849935645061120)*z.p*z.l +
    (1392367154490720)*z.g*z.g +
    (-2374560000000000)*z.p*z.g +
    (1274303098088640)*z.p*z.p

def moment01 (t : ℤ) (z : Row) : ℤ :=
    (366516059620320)*((10-t)*z.i - t*z.o) +
    (117188508638880)*((10-t)*z.k - t*z.j) +
    (-782426498211360)*((10-t)*z.l - t*z.r) +
    (1330475979144960)*((10-t)*z.g - t*z.h) +
    (-1213287470506080)*((10-t)*z.p - t*z.s)

def left0 (z : Row) := 10 * gamma00 z + moment00 0 z
def middle0 (z : Row) := 10 * (gamma00 z + gamma01 z) + moment00 3 z + moment01 0 z
def right0 (z : Row) := 10 * gamma01 z + moment01 3 z

theorem interval0 : Test left0 && Test middle0 && Test right0 := by decide +kernel

def gamma10 (z : Row) : ℤ :=
    (-819120392884602600)*z.o +
    (-40691238717243675)*z.j +
    (21714911812073700)*z.r +
    (11690617080093600)*z.h +
    (-56326296938250075)*z.s +
    (-826386000000000000)*z.i +
    (-17033031348776850)*z.k +
    (51466082557371900)*z.l +
    (-113234589618372750)*z.g +
    (89617902288047100)*z.p +
    (826386000000000000)*z.o*z.o +
    (-45445943496619050)*z.j*z.i +
    (318769190254416000)*z.r*z.i +
    (-415436818094464650)*z.h*z.i +
    (371361941462622000)*z.s*z.i +
    (74687082068454075)*z.j*z.j +
    (-211163118737132100)*z.r*z.j +
    (156592587934852575)*z.h*z.j +
    (-4898622708197625)*z.s*z.j +
    (-42132531766111875)*z.j*z.k +
    (-47421394440170850)*z.r*z.k +
    (286380029822249550)*z.h*z.k +
    (-325275824515442625)*z.s*z.k +
    (199746007388928000)*z.r*z.r +
    (-466044137840740800)*z.h*z.r +
    (250949122870099500)*z.s*z.r +
    (186991766858963550)*z.j*z.l +
    (-124349210055005100)*z.r*z.l +
    (-211672424228207250)*z.h*z.l +
    (400301946192891600)*z.s*z.l +
    (413321588454069900)*z.h*z.h +
    (-663135528800079225)*z.s*z.h +
    (-379343426177948100)*z.j*z.g +
    (510454099468589100)*z.r*z.g +
    (-258207750581520300)*z.h*z.g +
    (-124404208979985000)*z.s*z.g +
    (326820823504210200)*z.s*z.s +
    (335580116133999825)*z.j*z.p +
    (-552162739162582350)*z.r*z.p +
    (544106295977278650)*z.h*z.p +
    (-202274482520022825)*z.s*z.p +
    (826386000000000000)*z.i*z.i +
    (-26528678341712800)*z.k*z.i +
    (-44633257937758600)*z.l*z.i +
    (468472608121321100)*z.g*z.i +
    (-491764549390115100)*z.p*z.i +
    (91935177379821600)*z.k*z.k +
    (-268241781491389200)*z.l*z.k +
    (203597224717959600)*z.g*z.k +
    (-14495599638630000)*z.p*z.k +
    (249033448224858000)*z.l*z.l +
    (-584080366797642000)*z.g*z.l +
    (308722963575510000)*z.p*z.l +
    (521405800597440000)*z.g*z.g +
    (-826386000000000000)*z.p*z.g +
    (402146647102068000)*z.p*z.p

def moment10 (t : ℤ) (z : Row) : ℤ :=
    (24218690384658000)*((10-t)*z.i - t*z.o) +
    (20033743590828000)*((10-t)*z.k - t*z.j) +
    (-125910862499202000)*((10-t)*z.l - t*z.r) +
    (282542020460238000)*((10-t)*z.g - t*z.h) +
    (-263353514386842000)*((10-t)*z.p - t*z.s)

def gamma11 (z : Row) : ℤ :=
    (-811854785769205200)*z.o +
    (-5841763305985388)*z.j +
    (-39421610821629960)*z.r +
    (85566098182312200)*z.h +
    (-95634299943121560)*z.s +
    (-826386000000000000)*z.i +
    (-57093913755954208)*z.k +
    (70523167816281840)*z.l +
    (-82722676869556080)*z.g +
    (19946005152152880)*z.p +
    (826386000000000000)*z.o*z.o +
    (-63448813970890152)*z.j*z.i +
    (393505160492943080)*z.r*z.i +
    (-452622197681466720)*z.h*z.i +
    (390929217637857120)*z.s*z.i +
    (71116207091369300)*z.j*z.j +
    (-182766123349447820)*z.r*z.j +
    (131869960542383108)*z.h*z.j +
    (12325915657439712)*z.s*z.j +
    (-40098886165429512)*z.j*z.k +
    (-69618971472047112)*z.r*z.k +
    (299209028776778632)*z.h*z.k +
    (-333540633229015952)*z.s*z.k +
    (173045034692511960)*z.r*z.r +
    (-412420584279657480)*z.h*z.r +
    (223933122382443400)*z.s*z.r +
    (188655264078665732)*z.j*z.l +
    (-99589656856518000)*z.r*z.l +
    (-196549544205075600)*z.h*z.l +
    (381654559842862960)*z.s*z.l +
    (362954093395827480)*z.h*z.h +
    (-582803177243543000)*z.s*z.h +
    (-379189209025214752)*z.j*z.g +
    (447349977793015800)*z.r*z.g +
    (-218003947436576160)*z.h*z.g +
    (-163356351695526480)*z.s*z.g +
    (292928752956169040)*z.s*z.s +
    (335416970080846400)*z.j*z.p +
    (-507021172262472680)*z.r*z.p +
    (511192123244933000)*z.h*z.p +
    (-168090352599236120)*z.s*z.p +
    (826386000000000000)*z.i*z.i +
    (-26082675289584472)*z.k*z.i +
    (-32376949438353280)*z.l*z.i +
    (415056865034007400)*z.g*z.i +
    (-435456782362142880)*z.p*z.i +
    (106011513496049560)*z.k*z.k +
    (-267521322852096400)*z.l*z.k +
    (197439695569528888)*z.g*z.k +
    (18510255456738672)*z.p*z.k +
    (239203551433143360)*z.l*z.l +
    (-585301925509385520)*z.g*z.l +
    (309926754588952240)*z.p*z.l +
    (520813660320228000)*z.g*z.g +
    (-826386000000000000)*z.p*z.g +
    (415510777209990000)*z.p*z.p

def moment11 (t : ℤ) (z : Row) : ℤ :=
    (24218690384658000)*((10-t)*z.i - t*z.o) +
    (20033743590828000)*((10-t)*z.k - t*z.j) +
    (-125910862499202000)*((10-t)*z.l - t*z.r) +
    (282542020460238000)*((10-t)*z.g - t*z.h) +
    (-263353514386842000)*((10-t)*z.p - t*z.s)

def left1 (z : Row) := 10 * gamma10 z + moment10 3 z
def middle1 (z : Row) := 10 * (gamma10 z + gamma11 z) + moment10 6 z + moment11 3 z
def right1 (z : Row) := 10 * gamma11 z + moment11 6 z

theorem interval1 : Test left1 && Test middle1 && Test right1 := by decide +kernel

def gamma20 (z : Row) : ℤ :=
    (-413353392011587862226)*z.o +
    (-2907048673894360464)*z.j +
    (-16830801711131393664)*z.r +
    (32989351775700383280)*z.h +
    (-37034670446084021256)*z.s +
    (-413743181040000000000)*z.i +
    (-26347439463087957480)*z.k +
    (25379655890168391840)*z.l +
    (-27662448300144112224)*z.g +
    (176738840566877232)*z.p +
    (413743181040000000000)*z.o*z.o +
    (-30044416622461925040)*z.j*z.i +
    (188067464872318881360)*z.r*z.i +
    (-59916005873112434472)*z.h*z.i +
    (30440722597136994240)*z.s*z.i +
    (37481276137963355460)*z.j*z.j +
    (-95398790854191106842)*z.r*z.j +
    (68022365468444482788)*z.h*z.j +
    (7509321805726866888)*z.s*z.j +
    (-17259056758784414259)*z.j*z.k +
    (-36451450093676993802)*z.r*z.k +
    (156804735605382102924)*z.h*z.k +
    (-173067806117238399360)*z.s*z.k +
    (86470412709843518832)*z.r*z.r +
    (-200372736264673383432)*z.h*z.r +
    (104120242913115318456)*z.s*z.r +
    (91601851359695719266)*z.j*z.l +
    (-43169892788757059136)*z.r*z.l +
    (-116738355185933923008)*z.h*z.l +
    (208055639046507322896)*z.s*z.l +
    (178253542009397228976)*z.h*z.h +
    (-286777313555616058896)*z.s*z.h +
    (-191278141543736338140)*z.j*z.g +
    (222191734884555155328)*z.r*z.g +
    (-92878549337907338040)*z.h*z.g +
    (-98968727204073638856)*z.s*z.g +
    (146574182682426824136)*z.s*z.s +
    (173592233536268444814)*z.j*z.p +
    (-257220347482620552240)*z.r*z.p +
    (249114149945044802208)*z.h*z.p +
    (-74099078913164760504)*z.s*z.p +
    (413743181040000000000)*z.i*z.i +
    (121042420729609548708)*z.k*z.i +
    (-147680835246277749360)*z.l*z.i +
    (324991061758880015184)*z.g*z.i +
    (-211638840157457893152)*z.p*z.i +
    (56002067057137744746)*z.k*z.k +
    (-141299444200737993030)*z.l*z.k +
    (101684842524004180140)*z.g*z.k +
    (11172994087638267486)*z.p*z.k +
    (122301179356109357520)*z.l*z.l +
    (-288886599247768467120)*z.g*z.l +
    (146164317551418877200)*z.p*z.l +
    (259136849277613686960)*z.g*z.g +
    (-413743181040000000000)*z.p*z.g +
    (211462101316891015920)*z.p*z.p

def moment20 (t : ℤ) (z : Row) : ℤ :=
    (11969395354448930160)*((10-t)*z.i - t*z.o) +
    (16003556866861346160)*((10-t)*z.k - t*z.j) +
    (-51466962528613633680)*((10-t)*z.l - t*z.r) +
    (106390216985256862560)*((10-t)*z.g - t*z.h) +
    (-90386660118395516400)*((10-t)*z.p - t*z.s)

def gamma21 (z : Row) : ℤ :=
    (-402970725220995962856)*z.o +
    (5653740264368005096)*z.j +
    (-29735428547002431768)*z.r +
    (49742139104711561544)*z.h +
    (-46619755215171763152)*z.s +
    (-413743181040000000000)*z.i +
    (-35683421349241335904)*z.k +
    (30708647644883013936)*z.l +
    (-20433628639090765152)*z.g +
    (-18331812213648370704)*z.p +
    (413743181040000000000)*z.o*z.o +
    (-35068406614890062424)*z.j*z.i +
    (27246688239733117824)*z.r*z.i +
    (101664438672406323936)*z.h*z.i +
    (-134387907562828317276)*z.s*z.i +
    (42336361754250119768)*z.j*z.j +
    (-101149450421241564664)*z.r*z.j +
    (72959362865347251960)*z.h*z.j +
    (11899778886889650200)*z.s*z.j +
    (-16363477763959603296)*z.j*z.k +
    (-50918035580691250592)*z.r*z.k +
    (174844852625172741960)*z.h*z.k +
    (-186952499115314814560)*z.s*z.k +
    (91331655374635961112)*z.r*z.r +
    (-218270479529856387288)*z.h*z.r +
    (115166001312026953776)*z.s*z.r +
    (98480154141315915888)*z.j*z.l +
    (-38264542362854155392)*z.r*z.l +
    (-121220054277953169984)*z.h*z.l +
    (215773078979062998192)*z.s*z.l +
    (190886269054574556360)*z.h*z.h +
    (-302744599763271241608)*z.s*z.h +
    (-202714861646335348984)*z.j*z.g +
    (217209548544871663752)*z.r*z.g +
    (-82625808672545385840)*z.h*z.g +
    (-118116951330171744312)*z.s*z.g +
    (154381110706683467640)*z.s*z.s +
    (184440490739649759072)*z.j*z.p +
    (-261960859709019397032)*z.r*z.p +
    (252325585433330427144)*z.h*z.p +
    (-65743648653356136600)*z.s*z.p +
    (413743181040000000000)*z.i*z.i +
    (121601080739615377032)*z.k*z.i +
    (-154199504217507692544)*z.l*z.i +
    (185348942818311945672)*z.g*z.i +
    (-58612665842598001680)*z.p*z.i +
    (59979372145127361184)*z.k*z.k +
    (-143547630504771066576)*z.l*z.k +
    (103335906936183233584)*z.g*z.k +
    (17644485906227305440)*z.p*z.k +
    (123490856572624678608)*z.l*z.l +
    (-299037824603984798640)*z.g*z.l +
    (152415368814457148400)*z.p*z.l +
    (263160318838741667280)*z.g*z.g +
    (-413743181040000000000)*z.p*z.g +
    (211583882898541510560)*z.p*z.p

def moment21 (t : ℤ) (z : Row) : ℤ :=
    (11969395354448930160)*((10-t)*z.i - t*z.o) +
    (16003556866861346160)*((10-t)*z.k - t*z.j) +
    (-51466962528613633680)*((10-t)*z.l - t*z.r) +
    (106390216985256862560)*((10-t)*z.g - t*z.h) +
    (-90386660118395516400)*((10-t)*z.p - t*z.s)

def left2 (z : Row) := 10 * gamma20 z + moment20 6 z
def middle2 (z : Row) := 10 * (gamma20 z + gamma21 z) + moment20 9 z + moment21 6 z
def right2 (z : Row) := 10 * gamma21 z + moment21 9 z

theorem interval2 : Test left2 && Test middle2 && Test right2 := by decide +kernel

def gamma30 (z : Row) : ℤ :=
    (-12803508093323455200)*z.o +
    (496205914682808688)*z.j +
    (-657116445310927074)*z.r +
    (36105795906235922)*z.h +
    (313604944849528366)*z.s +
    (-12841761240000000000)*z.i +
    (-117123867542637224)*z.k +
    (-731140211440276248)*z.l +
    (1326041054795170284)*z.g +
    (-1581076656962466224)*z.p +
    (12841761240000000000)*z.o*z.o +
    (-437666836808954651)*z.j*z.i +
    (2427376099404148200)*z.r*z.i +
    (-4368343597431009430)*z.h*z.i +
    (4024827014537470680)*z.s*z.i +
    (1132884723330524472)*z.j*z.j +
    (-3142174637323149120)*z.r*z.j +
    (2207332631093922128)*z.h*z.j +
    (114500651819872136)*z.s*z.j +
    (-631799202405258120)*z.j*z.k +
    (-1073559514936504680)*z.r*z.k +
    (4603403445442159240)*z.h*z.k +
    (-5164222807223108776)*z.s*z.k +
    (3074282008423767086)*z.r*z.r +
    (-7102437363496101044)*z.h*z.r +
    (3950200830360209040)*z.s*z.r +
    (3127044094531722168)*z.j*z.l +
    (-1805681026578734758)*z.r*z.l +
    (-3186585354010374308)*z.h*z.l +
    (6294994388243646912)*z.s*z.l +
    (6093456417685716658)*z.h*z.h +
    (-9890583304084879280)*z.s*z.h +
    (-5817074349002609112)*z.j*z.g +
    (7547836441310821284)*z.r*z.g +
    (-3613243715571405142)*z.h*z.g +
    (-2206931688627964030)*z.s*z.g +
    (4982356390055546114)*z.s*z.s +
    (5203201552533193056)*z.j*z.p +
    (-8563098374517824712)*z.r*z.p +
    (8216318270316492230)*z.h*z.p +
    (-2939035821962230530)*z.s*z.p +
    (12841761240000000000)*z.i*z.i +
    (-223120325608740076)*z.k*z.i +
    (-261826630516207608)*z.l*z.i +
    (4753704675164437884)*z.g*z.i +
    (-4851595525043326576)*z.p*z.i +
    (1468261923819158160)*z.k*z.k +
    (-4098934859035210332)*z.l*z.k +
    (2921575035897579600)*z.g*z.k +
    (69198446846279520)*z.p*z.k +
    (3998277251053026480)*z.l*z.l +
    (-9262004461663615200)*z.g*z.l +
    (5121502226417669400)*z.p*z.l +
    (7931600616918908160)*z.g*z.g +
    (-12841761240000000000)*z.p*z.g +
    (6432672182005792800)*z.p*z.p

def moment30 (t : ℤ) (z : Row) : ℤ :=
    (42503496307272000)*((10-t)*z.i - t*z.o) +
    (1344164483470457880)*((10-t)*z.k - t*z.j) +
    (-1730600787068861400)*((10-t)*z.l - t*z.r) +
    (1159308910795210560)*((10-t)*z.g - t*z.h) +
    (184855572675247320)*((10-t)*z.p - t*z.s)

def gamma31 (z : Row) : ℤ :=
    (-12841761240000000000)*z.o +
    (635618117231642160)*z.j +
    (-716873890520590110)*z.r +
    (23918938245334440)*z.h +
    (425590726098772080)*z.s +
    (-12841761240000000000)*z.i +
    (-127289168314557480)*z.k +
    (-902465789372143920)*z.l +
    (1490455042752364920)*z.g +
    (-1691392585018086720)*z.p +
    (12841761240000000000)*z.o*z.o +
    (-488604294791613000)*z.j*z.i +
    (94694627392408890)*z.r*z.i +
    (3210531504034474620)*z.h*z.i +
    (-3459986764536695085)*z.s*z.i +
    (1225580248813716180)*z.j*z.j +
    (-3254081815606822200)*z.r*z.j +
    (2069539468695273960)*z.h*z.j +
    (294038372483038260)*z.s*z.j +
    (-629135604778111200)*z.j*z.k +
    (-1457796646605693240)*z.r*z.k +
    (5063459358439597500)*z.h*z.k +
    (-5419058011426368540)*z.s*z.k +
    (3242284389015286230)*z.r*z.r +
    (-7348997115842174100)*z.h*z.r +
    (4132544652887791140)*z.s*z.r +
    (3427241388125108400)*z.j*z.l +
    (-1764080542364422590)*z.r*z.l +
    (-3425278834788162660)*z.h*z.l +
    (6536966383617030900)*z.s*z.l +
    (6133760796707830440)*z.h*z.h +
    (-9923164958488389300)*z.s*z.h +
    (-6085351197208386180)*z.j*z.g +
    (7633974574856640780)*z.r*z.g +
    (-3360990316710119940)*z.h*z.g +
    (-2386568842798999320)*z.s*z.g +
    (4961943845039107080)*z.s*z.s +
    (5349934078721943480)*z.j*z.p +
    (-8714432126580586560)*z.r*z.p +
    (7969352445691851060)*z.h*z.p +
    (-2694697130928102300)*z.s*z.p +
    (12841761240000000000)*z.i*z.i +
    (2776822356472746120)*z.k*z.i +
    (-3326897555442707400)*z.l*z.i +
    (3341130092266760640)*z.g*z.i +
    (-377073226011137040)*z.p*z.i +
    (1577994799298480640)*z.k*z.k +
    (-4227527987456669280)*z.l*z.k +
    (2720883772928918520)*z.g*z.k +
    (359827061709848040)*z.p*z.k +
    (4229363344814851320)*z.l*z.l +
    (-9590279598525530520)*z.g*z.l +
    (5324444239195342800)*z.p*z.l +
    (7988525897187611160)*z.g*z.g +
    (-12841761240000000000)*z.p*z.g +
    (6355951378152674760)*z.p*z.p

def moment31 (t : ℤ) (z : Row) : ℤ :=
    (1386667979777729880)*((10-t)*z.k - t*z.j) +
    (-1804981905606587400)*((10-t)*z.l - t*z.r) +
    (1254941777486572560)*((10-t)*z.g - t*z.h) +
    (131726202291157320)*((10-t)*z.p - t*z.s)

def left3 (z : Row) := 10 * gamma30 z + moment30 9 z
def middle3 (z : Row) := 10 * (gamma30 z + gamma31 z) + moment30 10 z + moment31 9 z
def right3 (z : Row) := 10 * gamma31 z + moment31 10 z

theorem interval3 : Test left3 && Test middle3 && Test right3 := by decide +kernel


-- Finite algebraic identities used to pass from local to aggregated inequalities.
theorem crossing (x y u v : ℤ) : x - u = y - v ↔ x + v = y + u := by omega

theorem jump (a : ℤ) (h : 2 ≤ a) (x y k : ℤ)
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) (e : y = x + a*k) : k = 0 := by
  rcases lt_trichotomy k 0 with l|l|l
  · have := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) (show 0 ≤ a by omega)
    nlinarith
  · exact l
  · have := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) (show 0 ≤ a by omega)
    nlinarith

theorem cubicTrace (tr b n i : ℤ) (t : tr = 0 ∨ tr = 1)
    (hn : 1 ≤ n) (hb : n ≤ b-tr) (hi : 0 ≤ i)
    (hv : b + i*tr = 0 ∨ b + i*tr = 1) :
    tr = 0 ∧ b = 1 ∧ n = 1 := by
  rcases t with h|h <;> subst tr <;> omega

theorem scaledMoment (units light count : ℤ) :
    units*(light*count)-light*(units*count) = 0 := by ring

def mix (x y L M R : ℤ) := x*x*L + x*y*M + y*y*R

theorem interpolation (x y l r a b c d : ℤ) :
    mix x y (10*l+a) (10*(l+r)+b+c) (10*r+d) =
    10*(x+y)*(x*l+y*r)+x*(x*a+y*b)+y*(x*c+y*d) := by
  unfold mix
  ring

theorem cover (p u : ℤ) (hp : 0 ≤ p) (hu : 0 ≤ u) :
    let n := p+u
    (0 ≤ 10*p ∧ 10*p ≤ 3*n) ∨ (3*n ≤ 10*p ∧ 10*p ≤ 6*n) ∨
    (6*n ≤ 10*p ∧ 10*p ≤ 9*n) ∨ (9*n ≤ 10*p ∧ 10*p ≤ 10*n) := by
  dsimp
  omega

theorem strictMix (x y L M R : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 < x+y)
    (hl : L < 0) (hm : M < 0) (hr : R < 0) : mix x y L M R < 0 := by
  have a := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hx hy) hm.le
  have b := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hx hx) hl.le
  have c := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hy hy) hr.le
  unfold mix
  by_cases h : 0 < x
  · have := mul_neg_of_pos_of_neg (mul_pos h h) hl
    omega
  · have q : 0 < y := by omega
    have := mul_neg_of_pos_of_neg (mul_pos q q) hr
    omega

theorem scoreExclusion {ι : Type} (s : Finset ι) (z : ι → Row) (x y : ℤ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 < x+y)
    (L M R : Row → ℤ) (hl : Test L) (hm : Test M) (hr : Test R)
    (hv : ∀ i ∈ s, (z i).Valid) (hf : ∃ i ∈ s, z i = forced)
    (hn : 0 ≤ ∑ i ∈ s, mix x y (L (z i)) (M (z i)) (R (z i))) : False := by
  apply (not_lt_of_ge hn)
  apply Finset.sum_neg'
  · intro i hi
    have h := hv i hi
    exact add_nonpos (add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hx hx) ((testSound hl).1 _ h))
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hx hy) ((testSound hm).1 _ h)))
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hy hy) ((testSound hr).1 _ h))
  · obtain ⟨i, hi, he⟩ := hf
    refine ⟨i, hi, ?_⟩
    rw [he]
    exact strictMix _ _ _ _ _ hx hy hp (testSound hl).2 (testSound hm).2 (testSound hr).2

-- Turn a weight equation into a member of the finite domain.
theorem rowFromField {K : Type} [CommRing K] (a : K) (ha : a^3+a=1)
    (ind : ∀ x y w : ℤ, (x:K) + (y:K)*a + (w:K)*a^2 = 0 →
      x = 0 ∧ y = 0 ∧ w = 0)
    (z : Row) (pos : 0 ≤ z.o ∧ 0 ≤ z.j ∧ 0 ≤ z.r ∧ 0 ≤ z.h ∧ 0 ≤ z.s ∧ 0 ≤ z.i ∧
      0 ≤ z.k ∧ 0 ≤ z.l ∧ 0 ≤ z.g ∧ 0 ≤ z.p)
    (eq : (z.o:K) + z.j*(1-a) + z.r*(a^2-1+a) + z.h*(1-2*a^2) + z.s*(2*a^2-a) +
      z.i*a + z.k*a*(1-a) + z.l*a*(a^2-1+a) + z.g*a*(1-2*a^2) + z.p*a*(2*a^2-a) = 1) :
    z ∈ rows := by
  apply rowComplete
  have E := ind (z.o + z.j - z.r + z.h + z.l - 2*z.g + 2*z.p - 1)
    (z.i - z.j + z.r - z.s + z.k - 2*z.l + 3*z.g - 2*z.p)
    (z.r - 2*z.h + 2*z.s - z.k + z.l - z.p) (by
      push_cast
      linear_combination eq - ((z.l:K) - 2*z.g + 2*z.p)*ha)
  unfold Row.Valid
  omega

theorem formalInverse {K : Type} [CommRing K] (a t : K) (ha : a^3+a=1) :
    (1+a*t)*(1-a*t+(1+a^2)*t^2)=1+t^2+t^3 := by
  linear_combination t^3 * ha

-- The two children of a branch cover its nonnegative integer domain.
theorem latticeSplit {ι : Type} [DecidableEq ι] (F : (ι → ℕ) → ℤ)
    (m : ι → ℕ) (E : Finset ι) (j : ι)
    (left : ∀ y : ι → ℕ, (∀ i, i ∉ E.erase j → y i = 0) →
      0 ≤ F (fun i => m i + y i))
    (right : ∀ y : ι → ℕ, (∀ i, i ∉ E → y i = 0) →
      0 ≤ F (fun i => (m i + if i = j then 1 else 0) + y i))
    (y : ι → ℕ) (hy : ∀ i, i ∉ E → y i = 0) :
    0 ≤ F (fun i => m i + y i) := by
  by_cases h : y j = 0
  · apply left
    intro i hi
    by_cases q : i = j
    · exact q.symm ▸ h
    · exact hy i (fun he => hi (Finset.mem_erase.mpr ⟨q, he⟩))
  · let z := fun i => y i - (if i = j then 1 else 0)
    have hz : ∀ i, i ∉ E → z i = 0 := by
      intro i hi
      simp [z, hy i hi]
    have eq : (fun i => m i + y i) =
        (fun i => (m i + if i = j then 1 else 0) + z i) := by
      funext i
      by_cases q : i = j
      · subst i
        simp [z]
        omega
      · simp [z, q]
    rw [eq]
    exact right z hz

theorem energyContradiction {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] {ι : Type} (s : Finset ι) (w r l : ι → K) (N : K)
    (hw : ∑ i ∈ s, w i = N) (hr : ∑ i ∈ s, r i = N) (hl : ∑ i ∈ s, l i = N)
    (he : ∀ i ∈ s, 25*l i ≤ 18*w i + 7*r i)
    (hs : ∃ i ∈ s, 25*l i < 18*w i + 7*r i) : False := by
  have h := Finset.sum_lt_sum he hs
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hw, hr, hl] at h
  linarith

end DiceAudit

#print axioms DiceAudit.rowFromField
#print axioms DiceAudit.rowComplete
#print axioms DiceAudit.rowSound
#print axioms DiceAudit.rowCount
#print axioms DiceAudit.interval0
#print axioms DiceAudit.interval1
#print axioms DiceAudit.interval2
#print axioms DiceAudit.interval3
#print axioms DiceAudit.testSound
#print axioms DiceAudit.scoreExclusion
#print axioms DiceAudit.formalInverse
#print axioms DiceAudit.crossing
#print axioms DiceAudit.cubicTrace
#print axioms DiceAudit.interpolation
#print axioms DiceAudit.energyContradiction
#print axioms DiceAudit.latticeSplit

