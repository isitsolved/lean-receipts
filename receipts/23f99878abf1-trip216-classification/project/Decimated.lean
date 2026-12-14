import LongGF
set_option autoImplicit false
set_option maxHeartbeats 12800000
set_option maxRecDepth 18000
open GF
namespace Trip.Result.A486
def mixed1 : P := [1]
def mixed2 : P := [1, 0, -83, 0, 103, 0, -1]
def mixed3 : P := [1, 0, 0, -8547, 0, 0, 1630321, 0, 0, -71429435, 0, 0, 71429435, 0, 0, -1630321, 0, 0, 8547, 0, 0, -1]
def mixed4 : P := [1, 0, 0, 0, -873452, 0, 0, 0, 17070083806, 0, 0, 0, -77111596182680, 0, 0, 0, 11775780739990735, 0, 0, 0, -425605685184085352, 0, 0, 0, 962632064684318644, 0, 0, 0, -515397763297536032, 0, 0, 0, 9419829768521455, 0, 0, 0, -40750446256460, 0, 0, 0, 11004478126, 0, 0, 0, -698792, 0, 0, 0, 1]
def cubic : P := [1, -103, 83, -1]
theorem factors : eqP den (times cubic (times mixed3 mixed4)) = true := by decide +kernel
namespace R0
def shortP : P := [1, 59, -125, -4263, 3620, 9157, -7533, 13, 72, -1]
def shortQ : P := [1, -103, 0, 8548, -6786, -10526, 8548, 0, -83, 1]
def w1 : P := [10, 0, 5, 1, 16, 8, 14, 2, 8]
def w2 : P := [8, 13, 0, 11, 5, 12, 11, 5, 8]
def w3 : P := [1, -13, -152, 1533, 5374, -5991, -2274, 3485, -3171, 9449, -7130, 3628, -4131, 969, 485, -10, -5]
theorem factors : eqP shortQ (times cubic mixed2) = true := by decide +kernel
theorem reduced : act shortQ (pick 0 seq) = cf shortP := by
  refine transport shortP shortQ _ 1 [0, -10526, 0, 873555, 0, -1630320, 0, 698875, 0, -6786, 0, 1] num rfl first ?_
  change act h (cf shortP) = act shortQ (cf num)
  rw [← cfTimes,← cfTimes]
  exact eqProof _ _ (by decide +kernel)
theorem least : Minimal (pick 0 seq) 9 := by
  have b : Bez shortP shortQ w1 w2 w3 := packedBez _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  exact byCert shortP shortQ w1 w2 w3 [1, -103, 0, 8548, -6786, -10526, 8548, 0, -83] (1) (by decide) (by decide +kernel) b _ reduced
end R0
namespace R1
def shortP : P := [2, 18, 27, 10]
def shortQ : P := [1, -103, 83, -1]
def w1 : P := [8, 15, 5]
def w2 : P := [2, 15, 16]
def w3 : P := [1, -1, -51, 10, 94, 2]
theorem factors : eqP shortQ (times cubic mixed1) = true := by decide +kernel
theorem reduced : act shortQ (pick 1 seq) = cf shortP := by
  refine transport shortP shortQ _ 1 [-103, 83, -1] num rfl first ?_
  change act h (cf shortP) = act shortQ (cf num)
  rw [← cfTimes,← cfTimes]
  exact eqProof _ _ (by decide +kernel)
theorem least : Minimal (pick 1 seq) 3 := by
  have b : Bez shortP shortQ w1 w2 w3 := packedBez _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  exact byCert shortP shortQ w1 w2 w3 [1, -103, 83] (-1) (by decide) (by decide +kernel) b _ reduced
end R1
namespace R2
def shortP : P := [3, -3, 292, 6195, 468744, -495854, -154793, 267320, -986, -2222, 24]
def shortQ : P := [1, -103, 0, 8548, -6786, -10526, 8548, 0, -83, 1]
def w1 : P := [0, 2, 8, 3, 14, 15, 9, 8, 7]
def w2 : P := [1, 12, 11, 6, 8, 6, 6, 2, 7, 2]
def w3 : P := [0, -5, -71, 470, 6467, 58187, 155245, -162661, 264370, 105613, -268499, 44967, 112349, -142348, 61849, 109450, -1473, -913, 10]
theorem factors : eqP shortQ (times cubic mixed2) = true := by decide +kernel
theorem reduced : act shortQ (pick 2 seq) = cf shortP := by
  refine transport shortP shortQ _ 1 [0, -10526, 0, 873555, 0, -1630320, 0, 698875, 0, -6786, 0, 1] num rfl first ?_
  change act h (cf shortP) = act shortQ (cf num)
  rw [← cfTimes,← cfTimes]
  exact eqProof _ _ (by decide +kernel)
theorem least : Minimal (pick 2 seq) 9 := by
  have b : Bez shortP shortQ w1 w2 w3 := packedBez _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  exact byCert shortP shortQ w1 w2 w3 [1, -103, 0, 8548, -6786, -10526, 8548, 0, -83] (1) (by decide) (by decide +kernel) b _ reduced
end R2
namespace R3
def shortP : P := [4, 23, -5, 1]
def shortQ : P := [1, -103, 83, -1]
def w1 : P := [6, 3, 13]
def w2 : P := [11, 14, 13]
def w3 : P := [2, -57, -25, 6, 59]
theorem factors : eqP shortQ (times cubic mixed1) = true := by decide +kernel
theorem reduced : act shortQ (pick 3 seq) = cf shortP := by
  refine transport shortP shortQ _ 1 [-103, 83, -1] num rfl first ?_
  change act h (cf shortP) = act shortQ (cf num)
  rw [← cfTimes,← cfTimes]
  exact eqProof _ _ (by decide +kernel)
theorem least : Minimal (pick 3 seq) 3 := by
  have b : Bez shortP shortQ w1 w2 w3 := packedBez _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  exact byCert shortP shortQ w1 w2 w3 [1, -103, 83] (-1) (by decide) (by decide +kernel) b _ reduced
end R3
namespace R4
def shortP : P := [6, -8, 3]
def shortQ : P := [1, -103, 83, -1]
def w1 : P := [15, 6, 4]
def w2 : P := [13, 12]
def w3 : P := [6, -83, -8, 57]
theorem factors : eqP shortQ (times cubic mixed1) = true := by decide +kernel
theorem reduced : act shortQ (pick 4 seq) = cf shortP := by
  refine transport shortP shortQ _ 1 [-103, 83, -1] num rfl first ?_
  change act h (cf shortP) = act shortQ (cf num)
  rw [← cfTimes,← cfTimes]
  exact eqProof _ _ (by decide +kernel)
theorem least : Minimal (pick 4 seq) 3 := by
  have b : Bez shortP shortQ w1 w2 w3 := packedBez _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  exact byCert shortP shortQ w1 w2 w3 [1, -103, 83] (-1) (by decide) (by decide +kernel) b _ reduced
end R4
namespace R5
def shortP : P := [8, 12, -469, 12484, -9032, -8003, 7908, 681, -67, -2]
def shortQ : P := [1, -103, 0, 8548, -6786, -10526, 8548, 0, -83, 1]
def w1 : P := [7, 13, 1, 7, 4, 5, 4, 10, 11]
def w2 : P := [13, 12, 3, 11, 5, 0, 6, 16, 5]
def w3 : P := [4, -67, -256, 11305, 6585, -21017, 5081, 7209, -8347, 6738, 12847, -4301, -17417, 4563, 7986, 323, -68, -1]
theorem factors : eqP shortQ (times cubic mixed2) = true := by decide +kernel
theorem reduced : act shortQ (pick 5 seq) = cf shortP := by
  refine transport shortP shortQ _ 1 [0, -10526, 0, 873555, 0, -1630320, 0, 698875, 0, -6786, 0, 1] num rfl first ?_
  change act h (cf shortP) = act shortQ (cf num)
  rw [← cfTimes,← cfTimes]
  exact eqProof _ _ (by decide +kernel)
theorem least : Minimal (pick 5 seq) 9 := by
  have b : Bez shortP shortQ w1 w2 w3 := packedBez _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  exact byCert shortP shortQ w1 w2 w3 [1, -103, 0, 8548, -6786, -10526, 8548, 0, -83] (1) (by decide) (by decide +kernel) b _ reduced
end R5
namespace R6
def shortP : P := [11, 35, 61, 4684, -9125062, -7303306, 2277190402, -1766496370, 195097609267, -445318765859, -44804780986860, 36752544776919, -829207313054991, 7004580856693297, 208708583522369415, -174497580137897495, 45971370195986272, -1124768300627994359, -31986162589528168866, 26747559465701744302, 919474333470067545, 42772381608949152694, 1157544012358216347782, -968665718309267550138, 22891078619245633830, -97294478622592586622, -2598438402322151211284, 2167995561856501583654, -29160162918149933700, 46702155231438041580, 1385654836492208486912, -1154297759648694645114, 13421116547817717313, -417677142621751567, -25315034864857946735, 21098393334402992210, -251627566256126372, 1299915860633244, 109499799625065216, -91278561717313792, 1103320828855299, -3278151976839, -29606536808248, 24649625586759, -297444841233, 305130123, 1881280897, -1565291859, 18867848, -421, -2692, 2240, -27]
def shortQ : P := [1, -103, 83, -1, -873452, 89965556, -72496516, 873452, 17070083806, -1758218632018, 1416816955898, -17070083806, -77111596182680, 7942494406816040, -6400262483162440, 77111596182680, 11775780739990735, -1212905416219045705, 977389801419231005, -11775780739990735, -425605685184085352, 43837385573960791256, -35325271870279084216, 425605685184085352, 962632064684318644, -99151102662484820332, 79898461368798447452, -962632064684318644, -515397763297536032, 53085969619646211296, -42778014353695490656, 515397763297536032, 9419829768521455, -970242466157709865, 781845870787280765, -9419829768521455, -40750446256460, 4197295964415380, -3382287039286180, 40750446256460, 11004478126, -1133461246978, 913371684458, -11004478126, -698792, 71975576, -57999736, 698792, 1, -103, 83, -1]
def w1 : P := [14, 6, 1, 4, 0, 10, 10, 2, 14, 16, 13, 6, 14, 3, 7, 1, 8, 16, 14, 4, 13, 9, 6, 15, 16, 13, 8, 12, 2, 1, 10, 11, 2, 13, 0, 8, 11, 3, 6, 1, 0, 5, 6, 14, 11, 13, 13, 3, 16, 12, 2]
def w2 : P := [0, 5, 1, 1, 7, 5, 7, 16, 4, 14, 12, 3, 10, 0, 4, 1, 15, 7, 8, 7, 2, 16, 9, 8, 1, 7, 8, 0, 14, 16, 12, 12, 9, 6, 6, 16, 7, 3, 0, 13, 13, 9, 3, 15, 1, 0, 12, 10, 9, 10, 14, 14]
def w3 : P := [9, 33, 33, 3902, -7513093, -9491736, 1898629078, -669705889, 160178311614, -292395400921, -37560297942712, 14788699350663, -672663207891812, 5444233996075681, 176641151392764682, -71271762811427917, -9727546724373105, -865342653010663428, -27129648938449460422, 11027762391199051050, 8063981200150714077, 28981481873975790961, 987161241903732135712, -413902732165573857417, -248346733351266137670, 171710459239338307275, -2430893913225424428792, 1590235893100785763666, 708913663610443537680, -891279115145177644064, 2533651758954139721132, -1732606102242153926868, -645643343038469266200, 958462753175653293589, -1721424735634565317177, -454742411163265211057, 533288283439123618036, -169607874888150448965, 233829547435815685372, 2310508992816053102747, -659872253003069265101, -202285532037197830286, 266970270889824842523, -2314303883917368254727, 193584401522938521932, 1482260573487994844887, -725212805721095493893, 1105744802639819616342, 5191474674958129844, -1769803989370685165801, -304687832785123421901, -215824237935484195970, 987757815461645362962, 100791328115966210929, 1052577827177544980197, 847539750541504644574, -2381163240037209852481, 645798776766741101570, 674254194653186275227, -2189767972863565970985, 2617140361050391217385, -1340875941648749201259, -1235068354581546874496, 2184969222021204364542, -1284933811641838285787, 1894925169995797094676, 425164125218689274442, -936913316834756601225, 102199979809961514573, -2181327729428093906199, 937034473329128912014, -401830571469281932434, -664044919641913906285, 1692500430893831012829, -2181571417469141123765, 544592792132539935380, 1371619504724920632666, -294610037728263255632, 1148536784954231305813, -88904542693748444475, -633815363439096276695, -150047791683946120881, -18744242815170022993, 1587495150787714870, 11532157358457670283, 2892469591143188138, 52018576336880675, -6822828690430909, -49820599490843081, -12701443960319915, 137124714180787, 1470561039659, 13449250915305, 3432561501907, -42320350282, -81075640, -853906631, -218021700, 2792750, 118, 1222, 312, -4]
theorem factors : eqP shortQ (times cubic mixed4) = true := by decide +kernel
theorem reduced : act shortQ (pick 6 seq) = cf shortP := by
  refine transport shortP shortQ _ 1 [0, 0, 0, -109916335, 0, 0, 0, 95260838967525, 0, 0, 0, -1861487255151458935, 0, 0, 0, 8409244572176406911645, 0, 0, 0, -1287507892333648907894203, 0, 0, 0, 46934961625181941396199345, 0, 0, 0, -123967896161125054072036675, 0, 0, 0, 99173896903448103909213395, 0, 0, 0, -24035348694218191649869165, 0, 0, 0, 424960362395031948880703, 0, 0, 0, -1820374623704262202885, 0, 0, 0, 491374492463629775, 0, 0, 0, -31206308564585, 0, 0, 0, 45340395, 0, 0, 0, -1] num rfl first ?_
  change act h (cf shortP) = act shortQ (cf num)
  rw [← cfTimes,← cfTimes]
  exact eqProof _ _ (by decide +kernel)
theorem least : Minimal (pick 6 seq) 51 := by
  have b : Bez shortP shortQ w1 w2 w3 := packedBez _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  exact byCert shortP shortQ w1 w2 w3 [1, -103, 83, -1, -873452, 89965556, -72496516, 873452, 17070083806, -1758218632018, 1416816955898, -17070083806, -77111596182680, 7942494406816040, -6400262483162440, 77111596182680, 11775780739990735, -1212905416219045705, 977389801419231005, -11775780739990735, -425605685184085352, 43837385573960791256, -35325271870279084216, 425605685184085352, 962632064684318644, -99151102662484820332, 79898461368798447452, -962632064684318644, -515397763297536032, 53085969619646211296, -42778014353695490656, 515397763297536032, 9419829768521455, -970242466157709865, 781845870787280765, -9419829768521455, -40750446256460, 4197295964415380, -3382287039286180, 40750446256460, 11004478126, -1133461246978, 913371684458, -11004478126, -698792, 71975576, -57999736, 698792, 1, -103, 83] (-1) (by decide) (by decide +kernel) b _ reduced
end R6
namespace R7
def shortP : P := [16, -11, -2]
def shortQ : P := [1, -103, 83, -1]
def w1 : P := [10, 14, 9]
def w2 : P := [11, 16]
def w3 : P := [10, -59, -45, 70, -2]
theorem factors : eqP shortQ (times cubic mixed1) = true := by decide +kernel
theorem reduced : act shortQ (pick 7 seq) = cf shortP := by
  refine transport shortP shortQ _ 1 [-103, 83, -1] num rfl first ?_
  change act h (cf shortP) = act shortQ (cf num)
  rw [← cfTimes,← cfTimes]
  exact eqProof _ _ (by decide +kernel)
theorem least : Minimal (pick 7 seq) 3 := by
  have b : Bez shortP shortQ w1 w2 w3 := packedBez _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  exact byCert shortP shortQ w1 w2 w3 [1, -103, 83] (-1) (by decide) (by decide +kernel) b _ reduced
end R7
namespace R8
def shortP : P := [22, 16, -51]
def shortQ : P := [1, -103, 83, -1]
def w1 : P := [4, 14, 2]
def w2 : P := [15]
def w3 : P := [6, -69, 77, -41, -6]
theorem factors : eqP shortQ (times cubic mixed1) = true := by decide +kernel
theorem reduced : act shortQ (pick 8 seq) = cf shortP := by
  refine transport shortP shortQ _ 1 [-103, 83, -1] num rfl first ?_
  change act h (cf shortP) = act shortQ (cf num)
  rw [← cfTimes,← cfTimes]
  exact eqProof _ _ (by decide +kernel)
theorem least : Minimal (pick 8 seq) 3 := by
  have b : Bez shortP shortQ w1 w2 w3 := packedBez _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  exact byCert shortP shortQ w1 w2 w3 [1, -103, 83] (-1) (by decide) (by decide +kernel) b _ reduced
end R8
namespace R9
def shortP : P := [30, 30, 1877, -245184, 354174, 43139507, 15672898, -213453049, -8063565398, 4568134378, 21416292048, 347248265400, -294821112613, -18375884746, -346664900577, 296052057038, -3063637590, 7952800179, -6759536412, 79079387, -41806258, 35444352, -427264, 4890, -4147, 50]
def shortQ : P := [1, -103, 83, -8548, 880341, -709401, 1638868, -167923063, 135316643, -73059756, 7357231805, -5928643105, 142858870, -7357231805, 5928643105, -73059756, 167923063, -135316643, 1638868, -880341, 709401, -8548, 103, -83, 1]
def w1 : P := [2, 0, 15, 4, 0, 8, 7, 2, 0, 16, 15, 8, 14, 15, 3, 13, 8, 7, 12, 5, 13, 13, 8, 3]
def w2 : P := [9, 0, 13, 14, 12, 4, 5, 8, 2, 2, 10, 12, 16, 5, 7, 8, 6, 12, 5, 4, 13, 5, 5, 16, 3]
def w3 : P := [4, -51, 292, -33415, 509373, 4477247, 3632546, -75687604, -851863213, 186803456, -763715377, 39810247553, -9104562336, 302954125613, -216866726813, -47668793591, -138568299746, 180843182433, -25301190640, -179499514072, 333336811978, 117271512094, -54026018404, -188968343304, 28880403856, -106170993793, 65434415055, -116856958240, 192806624831, -93446219367, -32276554618, 172469075440, -73288899276, 33050972883, -273452406063, -98825141669, 50197947668, 84154697561, 52711717592, -1788859128, -1835856512, -1183028179, 20724806, 9487714, 6171553, -77667, -1110, -722, 9]
theorem factors : eqP shortQ (times cubic mixed3) = true := by decide +kernel
theorem reduced : act shortQ (pick 9 seq) = cf shortP := by
  refine transport shortP shortQ _ 1 [0, 0, -1075630, 0, 0, 9122534865, 0, 0, -1744427137300, 0, 0, 77111595627990, 0, 0, -115231824967952, 0, 0, 40750445180830, 0, 0, -899580189740, 0, 0, 4670581625, 0, 0, -554690, 0, 0, 1] num rfl first ?_
  change act h (cf shortP) = act shortQ (cf num)
  rw [← cfTimes,← cfTimes]
  exact eqProof _ _ (by decide +kernel)
theorem least : Minimal (pick 9 seq) 24 := by
  have b : Bez shortP shortQ w1 w2 w3 := packedBez _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  exact byCert shortP shortQ w1 w2 w3 [1, -103, 83, -8548, 880341, -709401, 1638868, -167923063, 135316643, -73059756, 7357231805, -5928643105, 142858870, -7357231805, 5928643105, -73059756, 167923063, -135316643, 1638868, -880341, 709401, -8548, 103, -83] (1) (by decide) (by decide +kernel) b _ reduced
end R9
namespace R10
def shortP : P := [43, -30, 172, -349754, 1088735, -632551, 72868986, -217442853, 130248829, -3026979580, 9922207237, -6137524280, 1417971818, -8629223861, 6170830351, -258233358, 317437616, -139308660, 3039536, -1984492, 726064, -8712, 228, -85, 1]
def shortQ : P := [1, -103, 83, -8548, 880341, -709401, 1638868, -167923063, 135316643, -73059756, 7357231805, -5928643105, 142858870, -7357231805, 5928643105, -73059756, 167923063, -135316643, 1638868, -880341, 709401, -8548, 103, -83, 1]
def w1 : P := [4, 7, 2, 14, 12, 5, 1, 3, 2, 4, 13, 15, 15, 12, 13, 8, 13, 9, 2, 4, 5, 16, 10, 13]
def w2 : P := [16, 5, 0, 2, 9, 13, 6, 7, 5, 14, 0, 11, 0, 11, 13, 4, 2, 3, 11, 7, 15, 10, 16, 4]
def w3 : P := [11, -86, 81, -90213, 938213, -150339, 18058127, -178046933, 28172807, -652792883, 7859581629, -1226928910, -5160950193, -2105923586, 5639161468, 5216945595, -9866191998, -1699999125, -1916208230, 7273212730, -3384394901, 6886943108, -7239492380, 5021776419, -2934463276, -2451872987, -1829404841, -2574845216, 5191320822, -2606702064, 2487254878, 3617332244, 1228320952, -3591270053, -10563130706, -1686998566, 747727569, 6131442755, -78552852, 75875398, -136590585, 1804640, -643047, 709151, -8570, 72, -83, 1]
theorem factors : eqP shortQ (times cubic mixed3) = true := by decide +kernel
theorem reduced : act shortQ (pick 10 seq) = cf shortP := by
  refine transport shortP shortQ _ 1 [0, 0, -1075630, 0, 0, 9122534865, 0, 0, -1744427137300, 0, 0, 77111595627990, 0, 0, -115231824967952, 0, 0, 40750445180830, 0, 0, -899580189740, 0, 0, 4670581625, 0, 0, -554690, 0, 0, 1] num rfl first ?_
  change act h (cf shortP) = act shortQ (cf num)
  rw [← cfTimes,← cfTimes]
  exact eqProof _ _ (by decide +kernel)
theorem least : Minimal (pick 10 seq) 24 := by
  have b : Bez shortP shortQ w1 w2 w3 := packedBez _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  exact byCert shortP shortQ w1 w2 w3 [1, -103, 83, -8548, 880341, -709401, 1638868, -167923063, 135316643, -73059756, 7357231805, -5928643105, 142858870, -7357231805, 5928643105, -73059756, 167923063, -135316643, 1638868, -880341, 709401, -8548, 103, -83] (1) (by decide) (by decide +kernel) b _ reduced
end R10
namespace R11
def shortP : P := [60, -49]
def shortQ : P := [1, -103, 83, -1]
def w1 : P := [7, 1, 3]
def w2 : P := [6]
def w3 : P := [25, -53, 37, -9]
theorem factors : eqP shortQ (times cubic mixed1) = true := by decide +kernel
theorem reduced : act shortQ (pick 11 seq) = cf shortP := by
  refine transport shortP shortQ _ 1 [-103, 83, -1] num rfl first ?_
  change act h (cf shortP) = act shortQ (cf num)
  rw [← cfTimes,← cfTimes]
  exact eqProof _ _ (by decide +kernel)
theorem least : Minimal (pick 11 seq) 3 := by
  have b : Bez shortP shortQ w1 w2 w3 := packedBez _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  exact byCert shortP shortQ w1 w2 w3 [1, -103, 83] (-1) (by decide) (by decide +kernel) b _ reduced
end R11
namespace R12
def shortP : P := [82, 76, 1215, -4]
def shortQ : P := [1, -103, 83, -1]
def w1 : P := [6, 15, 9]
def w2 : P := [2, 16, 15]
def w3 : P := [29, 88, 453, 1098, 712, -3]
theorem factors : eqP shortQ (times cubic mixed1) = true := by decide +kernel
theorem reduced : act shortQ (pick 12 seq) = cf shortP := by
  refine transport shortP shortQ _ 1 [-103, 83, -1] num rfl first ?_
  change act h (cf shortP) = act shortQ (cf num)
  rw [← cfTimes,← cfTimes]
  exact eqProof _ _ (by decide +kernel)
theorem least : Minimal (pick 12 seq) 3 := by
  have b : Bez shortP shortQ w1 w2 w3 := packedBez _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  exact byCert shortP shortQ w1 w2 w3 [1, -103, 83] (-1) (by decide) (by decide +kernel) b _ reduced
end R12
namespace R13
def shortP : P := [113, 173, -9123, 6774, 12984, -9763, 305, 41, -4]
def shortQ : P := [1, -103, 0, 8548, -6786, -10526, 8548, 0, -83, 1]
def w1 : P := [1, 8, 7, 0, 16, 4, 8, 5, 10]
def w2 : P := [7, 1, 13, 8, 9, 12, 6, 6]
def w3 : P := [7, 21, -414, -382, -2038, 10264, -6061, -5781, 13737, -8840, -1622, 3205, 4174, -2676, 161, -6, -2]
theorem factors : eqP shortQ (times cubic mixed2) = true := by decide +kernel
theorem reduced : act shortQ (pick 13 seq) = cf shortP := by
  refine transport shortP shortQ _ 1 [0, -10526, 0, 873555, 0, -1630320, 0, 698875, 0, -6786, 0, 1] num rfl first ?_
  change act h (cf shortP) = act shortQ (cf num)
  rw [← cfTimes,← cfTimes]
  exact eqProof _ _ (by decide +kernel)
theorem least : Minimal (pick 13 seq) 9 := by
  have b : Bez shortP shortQ w1 w2 w3 := packedBez _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  exact byCert shortP shortQ w1 w2 w3 [1, -103, 0, 8548, -6786, -10526, 8548, 0, -83] (1) (by decide) (by decide +kernel) b _ reduced
end R13
def phaseOrder (r : Nat) : Nat :=
  match r with
  | 0 => 9
  | 1 => 3
  | 2 => 9
  | 3 => 3
  | 4 => 3
  | 5 => 9
  | 6 => 51
  | 7 => 3
  | 8 => 3
  | 9 => 24
  | 10 => 24
  | 11 => 3
  | 12 => 3
  | 13 => 9
  | _ => 0
theorem phaseMinimal (r : Nat) (hr : r < 14) : Minimal (pick r seq) (phaseOrder r) := by
  have e : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact R0.least
  · exact R1.least
  · exact R2.least
  · exact R3.least
  · exact R4.least
  · exact R5.least
  · exact R6.least
  · exact R7.least
  · exact R8.least
  · exact R9.least
  · exact R10.least
  · exact R11.least
  · exact R12.least
  · exact R13.least
#print axioms phaseMinimal
end Trip.Result.A486
