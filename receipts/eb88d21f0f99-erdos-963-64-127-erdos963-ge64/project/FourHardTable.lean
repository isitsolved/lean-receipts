import FourBlock0
import FourBlock10
import FourBlock20
import FourBlock30
import FourBlock40
import FourBlock50
import FourBlock60
import FourBlock70
import FourBlock80
open Finset
namespace H17Proof
set_option maxHeartbeats 0
set_option maxRecDepth 16384
def hardSupports : List FourNat := [fourS0,fourS1,fourS2,fourS3,fourS4,fourS5,fourS6,fourS7,fourS8,fourS9,fourS10,fourS11,fourS12,fourS13,fourS14,fourS15,fourS16,fourS17,fourS18,fourS19,fourS20,fourS21,fourS22,fourS23,fourS24,fourS25,fourS26,fourS27,fourS28,fourS29,fourS30,fourS31,fourS32,fourS33,fourS34,fourS35,fourS36,fourS37,fourS38,fourS39,fourS40,fourS41,fourS42,fourS43,fourS44,fourS45,fourS46,fourS47,fourS48,fourS49,fourS50,fourS51,fourS52,fourS53,fourS54,fourS55,fourS56,fourS57,fourS58,fourS59,fourS60,fourS61,fourS62,fourS63,fourS64,fourS65,fourS66,fourS67,fourS68,fourS69,fourS70,fourS71,fourS72,fourS73,fourS74,fourS75,fourS76,fourS77,fourS78,fourS79,fourS80,fourS81,fourS82,fourS83,fourS84]
theorem hardSupports_size : hardSupports.length = 85 := by decide +kernel
def Handles4 (s : FourNat) : Prop := ∀ m : FourNat,
  m 0 + m 1 + m 2 + m 3 = 17 → (∀ i, 0 < m i) → (∀ i, m i ≤ m 0) →
    m 0 ≤ 8 → Solved (shape4 s m)
theorem hardSupportsOK : ∀ s ∈ hardSupports, Handles4 s := by
  intro s hs
  simp only [hardSupports,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fourCovered fourB0 fourTest0
  · exact fourCovered fourB1 fourTest1
  · exact fourCovered fourB2 fourTest2
  · exact fourCovered fourB3 fourTest3
  · exact fourCovered fourB4 fourTest4
  · exact fourCovered fourB5 fourTest5
  · exact fourCovered fourB6 fourTest6
  · exact fourCovered fourB7 fourTest7
  · exact fourCovered fourB8 fourTest8
  · exact fourCovered fourB9 fourTest9
  · exact fourCovered fourB10 fourTest10
  · exact fourCovered fourB11 fourTest11
  · exact fourCovered fourB12 fourTest12
  · exact fourCovered fourB13 fourTest13
  · exact fourCovered fourB14 fourTest14
  · exact fourCovered fourB15 fourTest15
  · exact fourCovered fourB16 fourTest16
  · exact fourCovered fourB17 fourTest17
  · exact fourCovered fourB18 fourTest18
  · exact fourCovered fourB19 fourTest19
  · exact fourCovered fourB20 fourTest20
  · exact fourCovered fourB21 fourTest21
  · exact fourCovered fourB22 fourTest22
  · exact fourCovered fourB23 fourTest23
  · exact fourCovered fourB24 fourTest24
  · exact fourCovered fourB25 fourTest25
  · exact fourCovered fourB26 fourTest26
  · exact fourCovered fourB27 fourTest27
  · exact fourCovered fourB28 fourTest28
  · exact fourCovered fourB29 fourTest29
  · exact fourCovered fourB30 fourTest30
  · exact fourCovered fourB31 fourTest31
  · exact fourCovered fourB32 fourTest32
  · exact fourCovered fourB33 fourTest33
  · exact fourCovered fourB34 fourTest34
  · exact fourCovered fourB35 fourTest35
  · exact fourCovered fourB36 fourTest36
  · exact fourCovered fourB37 fourTest37
  · exact fourCovered fourB38 fourTest38
  · exact fourCovered fourB39 fourTest39
  · exact fourCovered fourB40 fourTest40
  · exact fourCovered fourB41 fourTest41
  · exact fourCovered fourB42 fourTest42
  · exact fourCovered fourB43 fourTest43
  · exact fourCovered fourB44 fourTest44
  · exact fourCovered fourB45 fourTest45
  · exact fourCovered fourB46 fourTest46
  · exact fourCovered fourB47 fourTest47
  · exact fourCovered fourB48 fourTest48
  · exact fourCovered fourB49 fourTest49
  · exact fourCovered fourB50 fourTest50
  · exact fourCovered fourB51 fourTest51
  · exact fourCovered fourB52 fourTest52
  · exact fourCovered fourB53 fourTest53
  · exact fourCovered fourB54 fourTest54
  · exact fourCovered fourB55 fourTest55
  · exact fourCovered fourB56 fourTest56
  · exact fourCovered fourB57 fourTest57
  · exact fourCovered fourB58 fourTest58
  · exact fourCovered fourB59 fourTest59
  · exact fourCovered fourB60 fourTest60
  · exact fourCovered fourB61 fourTest61
  · exact fourCovered fourB62 fourTest62
  · exact fourCovered fourB63 fourTest63
  · exact fourCovered fourB64 fourTest64
  · exact fourCovered fourB65 fourTest65
  · exact fourCovered fourB66 fourTest66
  · exact fourCovered fourB67 fourTest67
  · exact fourCovered fourB68 fourTest68
  · exact fourCovered fourB69 fourTest69
  · exact fourCovered fourB70 fourTest70
  · exact fourCovered fourB71 fourTest71
  · exact fourCovered fourB72 fourTest72
  · exact fourCovered fourB73 fourTest73
  · exact fourCovered fourB74 fourTest74
  · exact fourCovered fourB75 fourTest75
  · exact fourCovered fourB76 fourTest76
  · exact fourCovered fourB77 fourTest77
  · exact fourCovered fourB78 fourTest78
  · exact fourCovered fourB79 fourTest79
  · exact fourCovered fourB80 fourTest80
  · exact fourCovered fourB81 fourTest81
  · exact fourCovered fourB82 fourTest82
  · exact fourCovered fourB83 fourTest83
  · exact fourCovered fourB84 fourTest84
#print axioms hardSupportsOK
end H17Proof
