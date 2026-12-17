import LowRelations
import LowCoeff
open H17Proof
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem lowW0 : Sufficient (asInt ![1,43,43,43,43,43]) ![0,15,13,11,1,0] :=
  useNat rel0 nd0 _ (by decide +kernel) (by rw [lowC0]; decide)
theorem lowW1 : Sufficient (asInt ![1,51,51,51,51,51]) ![0,15,8,2,1,0] :=
  useNat rel1 nd1 _ (by decide +kernel) (by rw [lowC1]; decide)
theorem lowW2 : Sufficient (asInt ![1,1,43,43,43,43]) ![1,0,14,13,7,1] :=
  useNat rel2 nd2 _ (by decide +kernel) (by rw [lowC2]; decide)
theorem lowW3 : Sufficient (asInt ![1,1,51,51,51,51]) ![1,0,14,10,3,0] :=
  useNat rel3 nd3 _ (by decide +kernel) (by rw [lowC3]; decide)
theorem lowW4 : Sufficient (asInt ![1,1,1,43,43,43]) ![2,1,0,13,12,2] :=
  useNat rel4 nd4 _ (by decide +kernel) (by rw [lowC4]; decide)
theorem lowW5 : Sufficient (asInt ![1,1,1,51,51,51]) ![2,1,0,13,7,1] :=
  useNat rel5 nd5 _ (by decide +kernel) (by rw [lowC5]; decide)
theorem lowW6 : Sufficient (asInt ![1,1,1,43,43,43]) ![2,3,1,12,11,1] :=
  useNat rel4 nd4 _ (by decide +kernel) (by rw [lowC6]; decide)
theorem lowW7 : Sufficient (asInt ![1,1,1,51,51,51]) ![2,3,0,12,6,1] :=
  useNat rel5 nd5 _ (by decide +kernel) (by rw [lowC7]; decide)
theorem lowW8 : Sufficient (asInt ![1,1,1,1,43,43]) ![4,3,2,0,11,8] :=
  useNat rel6 nd6 _ (by decide +kernel) (by rw [lowC8]; decide)
theorem lowW9 : Sufficient (asInt ![1,1,1,1,51,51]) ![4,3,2,0,11,8] :=
  useNat rel7 nd6 _ (by decide +kernel) (by rw [lowC8]; decide)
theorem lowW10 : Sufficient (asInt ![1,1,1,1,43,43]) ![4,5,3,1,10,5] :=
  useNat rel6 nd6 _ (by decide +kernel) (by rw [lowC9]; decide)
theorem lowW11 : Sufficient (asInt ![1,1,1,1,51,51]) ![4,5,3,1,10,5] :=
  useNat rel7 nd6 _ (by decide +kernel) (by rw [lowC9]; decide)
theorem lowW12 : Sufficient (asInt ![1,1,1,1,43,43]) ![5,6,4,2,9,2] :=
  useNat rel6 nd6 _ (by decide +kernel) (by rw [lowC10]; decide)
theorem lowW13 : Sufficient (asInt ![1,1,1,1,51,51]) ![5,6,4,2,9,2] :=
  useNat rel7 nd6 _ (by decide +kernel) (by rw [lowC10]; decide)
theorem lowW14 : Sufficient (asInt ![1,1,1,1,1,43]) ![7,6,5,4,3,0] :=
  useNat rel8 nd7 _ (by decide +kernel) (by rw [lowC11]; decide)
theorem lowW15 : Sufficient (asInt ![1,1,1,1,1,51]) ![7,6,5,4,3,0] :=
  useNat rel9 nd7 _ (by decide +kernel) (by rw [lowC11]; decide)
theorem lowW16 : Sufficient (asInt ![1,11,11,11,11,11]) ![0,7,6,5,4,3] :=
  useNat rel10 nd8 _ (by decide +kernel) (by rw [lowC12]; decide)
theorem lowW17 : Sufficient (asInt ![1,19,19,19,19,19]) ![0,7,6,5,4,3] :=
  useNat rel11 nd8 _ (by decide +kernel) (by rw [lowC12]; decide)
theorem lowW18 : Sufficient (asInt ![1,21,21,21,21,21]) ![0,7,6,5,4,3] :=
  useNat rel12 nd8 _ (by decide +kernel) (by rw [lowC12]; decide)
theorem lowW19 : Sufficient (asInt ![1,23,23,23,23,23]) ![0,7,6,5,4,3] :=
  useNat rel13 nd8 _ (by decide +kernel) (by rw [lowC12]; decide)
theorem lowW20 : Sufficient (asInt ![1,25,51,51,51,51]) ![0,0,14,6,2,1] :=
  useNat rel14 nd9 _ (by decide +kernel) (by rw [lowC13]; decide)
theorem lowW21 : Sufficient (asInt ![1,25,25,51,51,51]) ![0,1,0,13,8,2] :=
  useNat rel15 nd10 _ (by decide +kernel) (by rw [lowC14]; decide)
theorem lowW22 : Sufficient (asInt ![1,25,25,25,51,51]) ![0,2,1,0,12,7] :=
  useNat rel16 nd11 _ (by decide +kernel) (by rw [lowC15]; decide)
theorem lowW23 : Sufficient (asInt ![1,25,25,25,51,51]) ![0,2,3,1,11,5] :=
  useNat rel16 nd11 _ (by decide +kernel) (by rw [lowC16]; decide)
theorem lowW24 : Sufficient (asInt ![1,25,25,25,25,51]) ![0,4,3,2,1,9] :=
  useNat rel17 nd12 _ (by decide +kernel) (by rw [lowC17]; decide)
theorem lowW25 : Sufficient (asInt ![1,25,25,25,25,51]) ![0,5,4,3,2,5] :=
  useNat rel17 nd12 _ (by decide +kernel) (by rw [lowC18]; decide)
theorem lowW26 : Sufficient (asInt ![1,25,25,25,25,51]) ![0,6,5,4,3,1] :=
  useNat rel17 nd12 _ (by decide +kernel) (by rw [lowC19]; decide)
theorem lowW27 : Sufficient (asInt ![1,25,25,25,25,25]) ![0,7,6,5,4,3] :=
  useNat rel18 nd8 _ (by decide +kernel) (by rw [lowC12]; decide)
theorem lowW28 : Sufficient (asInt ![1,29,29,29,29,29]) ![0,7,6,5,4,3] :=
  useNat rel19 nd8 _ (by decide +kernel) (by rw [lowC12]; decide)
theorem lowW29 : Sufficient (asInt ![1,37,37,37,37,37]) ![0,7,6,5,4,3] :=
  useNat rel20 nd8 _ (by decide +kernel) (by rw [lowC12]; decide)
theorem lowW30 : Sufficient (asInt ![1,41,41,43,43,43]) ![0,1,0,13,5,0] :=
  useNat rel21 nd13 _ (by decide +kernel) (by rw [lowC20]; decide)
theorem lowW31 : Sufficient (asInt ![1,41,41,41,43,43]) ![0,2,1,0,12,1] :=
  useNat rel22 nd14 _ (by decide +kernel) (by rw [lowC21]; decide)
theorem lowW32 : Sufficient (asInt ![1,41,41,41,43,43]) ![0,3,2,1,10,0] :=
  useNat rel22 nd14 _ (by decide +kernel) (by rw [lowC22]; decide)
theorem lowW33 : Sufficient (asInt ![1,43,43,43,43,53]) ![0,7,5,1,0,0] :=
  useNat rel23 nd15 _ (by decide +kernel) (by rw [lowC23]; decide)
theorem lowW34 : Sufficient (asInt ![1,43,43,43,43,57]) ![0,7,5,1,0,0] :=
  useNat rel24 nd15 _ (by decide +kernel) (by rw [lowC23]; decide)
theorem lowW35 : Sufficient (asInt ![1,45,45,45,45,45]) ![0,7,6,5,4,3] :=
  useNat rel25 nd8 _ (by decide +kernel) (by rw [lowC12]; decide)
theorem lowW36 : Sufficient (asInt ![1,49,49,49,49,49]) ![0,7,6,5,4,3] :=
  useNat rel26 nd8 _ (by decide +kernel) (by rw [lowC12]; decide)
theorem lowW37 : Sufficient (asInt ![1,1,11,11,11,43]) ![1,0,6,3,0,0] :=
  useNat rel27 nd16 _ (by decide +kernel) (by rw [lowC24]; decide)
theorem lowW38 : Sufficient (asInt ![1,1,19,19,19,37]) ![1,0,6,5,3,1] :=
  useNat rel28 nd17 _ (by decide +kernel) (by rw [lowC25]; decide)
theorem lowW39 : Sufficient (asInt ![1,1,19,19,19,37]) ![1,0,7,6,2,0] :=
  useNat rel28 nd17 _ (by decide +kernel) (by rw [lowC26]; decide)
theorem lowW40 : Sufficient (asInt ![1,1,21,21,21,43]) ![1,0,6,5,3,1] :=
  useNat rel29 nd18 _ (by decide +kernel) (by rw [lowC27]; decide)
theorem lowW41 : Sufficient (asInt ![1,1,21,21,21,43]) ![1,0,7,4,3,1] :=
  useNat rel29 nd18 _ (by decide +kernel) (by rw [lowC28]; decide)
theorem lowW42 : Sufficient (asInt ![1,1,23,23,23,35]) ![1,0,6,3,0,0] :=
  useNat rel30 nd16 _ (by decide +kernel) (by rw [lowC24]; decide)
theorem lowW43 : Sufficient (asInt ![1,1,25,51,51,51]) ![1,0,1,12,5,0] :=
  useNat rel31 nd19 _ (by decide +kernel) (by rw [lowC29]; decide)
theorem lowW44 : Sufficient (asInt ![1,1,25,25,51,51]) ![1,0,2,1,11,6] :=
  useNat rel32 nd20 _ (by decide +kernel) (by rw [lowC30]; decide)
theorem lowW45 : Sufficient (asInt ![1,1,25,25,51,51]) ![1,0,3,2,10,5] :=
  useNat rel32 nd20 _ (by decide +kernel) (by rw [lowC31]; decide)
theorem lowW46 : Sufficient (asInt ![1,1,25,25,25,51]) ![1,0,4,3,2,7] :=
  useNat rel33 nd21 _ (by decide +kernel) (by rw [lowC32]; decide)
theorem lowW47 : Sufficient (asInt ![1,1,25,25,25,51]) ![1,0,5,4,3,4] :=
  useNat rel33 nd21 _ (by decide +kernel) (by rw [lowC33]; decide)
theorem lowW48 : Sufficient (asInt ![1,1,25,25,25,51]) ![1,0,6,5,4,1] :=
  useNat rel33 nd21 _ (by decide +kernel) (by rw [lowC34]; decide)
theorem lowW49 : Sufficient (asInt ![1,1,25,25,25,51]) ![1,0,7,5,3,1] :=
  useNat rel33 nd21 _ (by decide +kernel) (by rw [lowC35]; decide)
theorem lowW50 : Sufficient (asInt ![1,1,29,29,29,57]) ![1,0,6,5,3,1] :=
  useNat rel34 nd17 _ (by decide +kernel) (by rw [lowC25]; decide)
theorem lowW51 : Sufficient (asInt ![1,1,29,29,29,57]) ![1,0,7,6,2,0] :=
  useNat rel34 nd17 _ (by decide +kernel) (by rw [lowC26]; decide)
theorem lowW52 : Sufficient (asInt ![1,1,37,37,37,55]) ![1,0,6,5,3,1] :=
  useNat rel35 nd22 _ (by decide +kernel) (by rw [lowC36]; decide)
theorem lowW53 : Sufficient (asInt ![1,1,37,37,37,55]) ![1,0,7,6,2,0] :=
  useNat rel35 nd22 _ (by decide +kernel) (by rw [lowC37]; decide)
theorem lowW54 : Sufficient (asInt ![1,1,41,41,43,43]) ![1,0,2,1,11,6] :=
  useNat rel36 nd23 _ (by decide +kernel) (by rw [lowC38]; decide)
theorem lowW55 : Sufficient (asInt ![1,1,41,41,43,43]) ![1,0,3,2,10,5] :=
  useNat rel36 nd23 _ (by decide +kernel) (by rw [lowC39]; decide)
theorem lowW56 : Sufficient (asInt ![1,1,43,43,43,53]) ![1,0,6,4,1,0] :=
  useNat rel37 nd24 _ (by decide +kernel) (by rw [lowC40]; decide)
theorem lowW57 : Sufficient (asInt ![1,1,43,43,43,57]) ![1,0,6,4,1,0] :=
  useNat rel38 nd24 _ (by decide +kernel) (by rw [lowC40]; decide)
theorem lowW58 : Sufficient (asInt ![1,1,43,43,43,53]) ![1,0,7,4,0,0] :=
  useNat rel37 nd24 _ (by decide +kernel) (by rw [lowC41]; decide)
theorem lowW59 : Sufficient (asInt ![1,1,43,43,43,57]) ![1,0,7,4,0,0] :=
  useNat rel38 nd24 _ (by decide +kernel) (by rw [lowC41]; decide)
theorem lowW60 : Sufficient (asInt ![1,1,45,45,45,53]) ![1,0,6,3,0,0] :=
  useNat rel39 nd16 _ (by decide +kernel) (by rw [lowC24]; decide)
theorem lowW61 : Sufficient (asInt ![1,1,49,49,49,59]) ![1,0,6,3,0,0] :=
  useNat rel40 nd16 _ (by decide +kernel) (by rw [lowC24]; decide)
theorem lowW62 : Sufficient (asInt ![1,1,1,11,11,43]) ![2,1,0,5,2,0] :=
  useNat rel41 nd25 _ (by decide +kernel) (by rw [lowC42]; decide)
theorem lowW63 : Sufficient (asInt ![1,1,1,11,11,43]) ![2,1,0,6,1,0] :=
  useNat rel41 nd25 _ (by decide +kernel) (by rw [lowC43]; decide)
theorem lowW64 : Sufficient (asInt ![1,1,1,11,11,43]) ![2,1,0,7,0,0] :=
  useNat rel41 nd25 _ (by decide +kernel) (by rw [lowC44]; decide)
theorem lowW65 : Sufficient (asInt ![1,1,1,19,19,37]) ![2,1,0,5,4,4] :=
  useNat rel42 nd26 _ (by decide +kernel) (by rw [lowC45]; decide)
theorem lowW66 : Sufficient (asInt ![1,1,1,19,19,37]) ![2,1,0,6,5,2] :=
  useNat rel42 nd26 _ (by decide +kernel) (by rw [lowC46]; decide)
theorem lowW67 : Sufficient (asInt ![1,1,1,19,19,37]) ![2,1,0,7,6,0] :=
  useNat rel42 nd26 _ (by decide +kernel) (by rw [lowC47]; decide)
theorem lowW68 : Sufficient (asInt ![1,1,1,21,21,43]) ![2,1,0,5,4,4] :=
  useNat rel43 nd27 _ (by decide +kernel) (by rw [lowC48]; decide)
theorem lowW69 : Sufficient (asInt ![1,1,1,21,21,43]) ![2,1,0,6,5,2] :=
  useNat rel43 nd27 _ (by decide +kernel) (by rw [lowC49]; decide)
theorem lowW70 : Sufficient (asInt ![1,1,1,21,21,43]) ![2,1,0,7,6,0] :=
  useNat rel43 nd27 _ (by decide +kernel) (by rw [lowC50]; decide)
theorem lowW71 : Sufficient (asInt ![1,1,1,23,23,35]) ![2,1,0,5,2,0] :=
  useNat rel44 nd25 _ (by decide +kernel) (by rw [lowC42]; decide)
theorem lowW72 : Sufficient (asInt ![1,1,1,23,23,35]) ![2,1,0,6,1,0] :=
  useNat rel44 nd25 _ (by decide +kernel) (by rw [lowC43]; decide)
theorem lowW73 : Sufficient (asInt ![1,1,1,23,23,35]) ![2,1,0,7,0,0] :=
  useNat rel44 nd25 _ (by decide +kernel) (by rw [lowC44]; decide)
theorem lowW74 : Sufficient (asInt ![1,1,1,25,51,51]) ![2,1,0,2,10,1] :=
  useNat rel45 nd28 _ (by decide +kernel) (by rw [lowC51]; decide)
theorem lowW75 : Sufficient (asInt ![1,1,1,25,51,51]) ![2,1,0,3,9,1] :=
  useNat rel45 nd28 _ (by decide +kernel) (by rw [lowC52]; decide)
theorem lowW76 : Sufficient (asInt ![1,1,1,25,25,51]) ![2,1,0,4,3,6] :=
  useNat rel46 nd27 _ (by decide +kernel) (by rw [lowC53]; decide)
theorem lowW77 : Sufficient (asInt ![1,1,1,25,25,51]) ![2,1,0,5,4,4] :=
  useNat rel46 nd27 _ (by decide +kernel) (by rw [lowC48]; decide)
theorem lowW78 : Sufficient (asInt ![1,1,1,25,25,51]) ![2,1,0,6,5,2] :=
  useNat rel46 nd27 _ (by decide +kernel) (by rw [lowC49]; decide)
theorem lowW79 : Sufficient (asInt ![1,1,1,25,25,51]) ![2,1,0,7,6,0] :=
  useNat rel46 nd27 _ (by decide +kernel) (by rw [lowC50]; decide)
theorem lowW80 : Sufficient (asInt ![1,1,1,29,29,57]) ![2,1,0,5,4,4] :=
  useNat rel47 nd26 _ (by decide +kernel) (by rw [lowC45]; decide)
theorem lowW81 : Sufficient (asInt ![1,1,1,29,29,57]) ![2,1,0,6,5,2] :=
  useNat rel47 nd26 _ (by decide +kernel) (by rw [lowC46]; decide)
theorem lowW82 : Sufficient (asInt ![1,1,1,29,29,57]) ![2,1,0,7,6,0] :=
  useNat rel47 nd26 _ (by decide +kernel) (by rw [lowC47]; decide)
theorem lowW83 : Sufficient (asInt ![1,1,1,37,37,55]) ![2,1,0,5,4,4] :=
  useNat rel48 nd29 _ (by decide +kernel) (by rw [lowC54]; decide)
theorem lowW84 : Sufficient (asInt ![1,1,1,37,37,55]) ![2,1,0,6,5,2] :=
  useNat rel48 nd29 _ (by decide +kernel) (by rw [lowC55]; decide)
theorem lowW85 : Sufficient (asInt ![1,1,1,37,37,55]) ![2,1,0,7,6,0] :=
  useNat rel48 nd29 _ (by decide +kernel) (by rw [lowC56]; decide)
theorem lowW86 : Sufficient (asInt ![1,1,1,41,43,43]) ![2,1,0,3,9,7] :=
  useNat rel49 nd30 _ (by decide +kernel) (by rw [lowC57]; decide)
theorem lowW87 : Sufficient (asInt ![1,1,1,43,43,53]) ![2,1,0,5,2,0] :=
  useNat rel50 nd25 _ (by decide +kernel) (by rw [lowC42]; decide)
theorem lowW88 : Sufficient (asInt ![1,1,1,43,43,57]) ![2,1,0,5,2,0] :=
  useNat rel51 nd25 _ (by decide +kernel) (by rw [lowC42]; decide)
theorem lowW89 : Sufficient (asInt ![1,1,1,43,43,53]) ![2,1,0,6,1,0] :=
  useNat rel50 nd25 _ (by decide +kernel) (by rw [lowC43]; decide)
theorem lowW90 : Sufficient (asInt ![1,1,1,43,43,57]) ![2,1,0,6,1,0] :=
  useNat rel51 nd25 _ (by decide +kernel) (by rw [lowC43]; decide)
theorem lowW91 : Sufficient (asInt ![1,1,1,43,43,53]) ![2,1,0,7,0,0] :=
  useNat rel50 nd25 _ (by decide +kernel) (by rw [lowC44]; decide)
theorem lowW92 : Sufficient (asInt ![1,1,1,43,43,57]) ![2,1,0,7,0,0] :=
  useNat rel51 nd25 _ (by decide +kernel) (by rw [lowC44]; decide)
theorem lowW93 : Sufficient (asInt ![1,1,1,45,45,53]) ![2,1,0,5,2,0] :=
  useNat rel52 nd25 _ (by decide +kernel) (by rw [lowC42]; decide)
theorem lowW94 : Sufficient (asInt ![1,1,1,45,45,53]) ![2,1,0,6,1,0] :=
  useNat rel52 nd25 _ (by decide +kernel) (by rw [lowC43]; decide)
theorem lowW95 : Sufficient (asInt ![1,1,1,45,45,53]) ![2,1,0,7,0,0] :=
  useNat rel52 nd25 _ (by decide +kernel) (by rw [lowC44]; decide)
theorem lowW96 : Sufficient (asInt ![1,1,1,49,49,59]) ![2,1,0,5,2,0] :=
  useNat rel53 nd25 _ (by decide +kernel) (by rw [lowC42]; decide)
theorem lowW97 : Sufficient (asInt ![1,1,1,49,49,59]) ![2,1,0,6,1,0] :=
  useNat rel53 nd25 _ (by decide +kernel) (by rw [lowC43]; decide)
theorem lowW98 : Sufficient (asInt ![1,1,1,49,49,59]) ![2,1,0,7,0,0] :=
  useNat rel53 nd25 _ (by decide +kernel) (by rw [lowC44]; decide)
theorem lowW99 : Sufficient (asInt ![1,1,1,11,11,43]) ![2,3,0,4,1,0] :=
  useNat rel41 nd25 _ (by decide +kernel) (by rw [lowC58]; decide)
theorem lowW100 : Sufficient (asInt ![1,1,1,11,11,43]) ![2,3,0,5,0,0] :=
  useNat rel41 nd25 _ (by decide +kernel) (by rw [lowC59]; decide)
theorem lowW101 : Sufficient (asInt ![1,1,1,19,19,37]) ![2,3,1,4,3,3] :=
  useNat rel42 nd26 _ (by decide +kernel) (by rw [lowC60]; decide)
theorem lowW102 : Sufficient (asInt ![1,1,1,19,19,37]) ![2,3,1,5,4,1] :=
  useNat rel42 nd26 _ (by decide +kernel) (by rw [lowC61]; decide)
theorem lowW103 : Sufficient (asInt ![1,1,1,19,19,37]) ![2,3,1,6,4,0] :=
  useNat rel42 nd26 _ (by decide +kernel) (by rw [lowC62]; decide)
theorem lowW104 : Sufficient (asInt ![1,1,1,19,19,37]) ![2,3,1,7,2,1] :=
  useNat rel42 nd26 _ (by decide +kernel) (by rw [lowC63]; decide)
theorem lowW105 : Sufficient (asInt ![1,1,1,21,21,43]) ![2,3,1,4,3,3] :=
  useNat rel43 nd27 _ (by decide +kernel) (by rw [lowC64]; decide)
theorem lowW106 : Sufficient (asInt ![1,1,1,21,21,43]) ![2,3,1,5,4,1] :=
  useNat rel43 nd27 _ (by decide +kernel) (by rw [lowC65]; decide)
theorem lowW107 : Sufficient (asInt ![1,1,1,21,21,43]) ![2,3,1,6,4,0] :=
  useNat rel43 nd27 _ (by decide +kernel) (by rw [lowC66]; decide)
theorem lowW108 : Sufficient (asInt ![1,1,1,21,21,43]) ![2,3,1,7,2,1] :=
  useNat rel43 nd27 _ (by decide +kernel) (by rw [lowC67]; decide)
theorem lowW109 : Sufficient (asInt ![1,1,1,23,23,35]) ![2,3,0,4,1,0] :=
  useNat rel44 nd25 _ (by decide +kernel) (by rw [lowC58]; decide)
theorem lowW110 : Sufficient (asInt ![1,1,1,23,23,35]) ![2,3,0,5,0,0] :=
  useNat rel44 nd25 _ (by decide +kernel) (by rw [lowC59]; decide)
theorem lowW111 : Sufficient (asInt ![1,1,1,25,25,51]) ![2,3,1,3,2,5] :=
  useNat rel46 nd27 _ (by decide +kernel) (by rw [lowC68]; decide)
theorem lowW112 : Sufficient (asInt ![1,1,1,25,25,51]) ![2,3,1,4,3,3] :=
  useNat rel46 nd27 _ (by decide +kernel) (by rw [lowC64]; decide)
theorem lowW113 : Sufficient (asInt ![1,1,1,25,25,51]) ![2,3,1,5,4,1] :=
  useNat rel46 nd27 _ (by decide +kernel) (by rw [lowC65]; decide)
theorem lowW114 : Sufficient (asInt ![1,1,1,25,25,51]) ![2,3,1,6,4,0] :=
  useNat rel46 nd27 _ (by decide +kernel) (by rw [lowC66]; decide)
theorem lowW115 : Sufficient (asInt ![1,1,1,25,25,51]) ![2,3,1,7,2,1] :=
  useNat rel46 nd27 _ (by decide +kernel) (by rw [lowC67]; decide)
theorem lowW116 : Sufficient (asInt ![1,1,1,29,29,57]) ![2,3,1,4,3,3] :=
  useNat rel47 nd26 _ (by decide +kernel) (by rw [lowC60]; decide)
theorem lowW117 : Sufficient (asInt ![1,1,1,29,29,57]) ![2,3,1,5,4,1] :=
  useNat rel47 nd26 _ (by decide +kernel) (by rw [lowC61]; decide)
theorem lowW118 : Sufficient (asInt ![1,1,1,29,29,57]) ![2,3,1,6,4,0] :=
  useNat rel47 nd26 _ (by decide +kernel) (by rw [lowC62]; decide)
theorem lowW119 : Sufficient (asInt ![1,1,1,29,29,57]) ![2,3,1,7,2,1] :=
  useNat rel47 nd26 _ (by decide +kernel) (by rw [lowC63]; decide)
theorem lowW120 : Sufficient (asInt ![1,1,1,37,37,55]) ![2,3,1,4,3,3] :=
  useNat rel48 nd29 _ (by decide +kernel) (by rw [lowC69]; decide)
theorem lowW121 : Sufficient (asInt ![1,1,1,37,37,55]) ![2,3,1,5,4,1] :=
  useNat rel48 nd29 _ (by decide +kernel) (by rw [lowC70]; decide)
theorem lowW122 : Sufficient (asInt ![1,1,1,37,37,55]) ![2,3,1,6,4,0] :=
  useNat rel48 nd29 _ (by decide +kernel) (by rw [lowC71]; decide)
theorem lowW123 : Sufficient (asInt ![1,1,1,37,37,55]) ![2,3,1,7,2,1] :=
  useNat rel48 nd29 _ (by decide +kernel) (by rw [lowC72]; decide)
theorem lowW124 : Sufficient (asInt ![1,1,1,43,43,53]) ![2,3,0,4,1,0] :=
  useNat rel50 nd25 _ (by decide +kernel) (by rw [lowC58]; decide)
theorem lowW125 : Sufficient (asInt ![1,1,1,43,43,57]) ![2,3,0,4,1,0] :=
  useNat rel51 nd25 _ (by decide +kernel) (by rw [lowC58]; decide)
theorem lowW126 : Sufficient (asInt ![1,1,1,43,43,53]) ![2,3,0,5,0,0] :=
  useNat rel50 nd25 _ (by decide +kernel) (by rw [lowC59]; decide)
theorem lowW127 : Sufficient (asInt ![1,1,1,43,43,57]) ![2,3,0,5,0,0] :=
  useNat rel51 nd25 _ (by decide +kernel) (by rw [lowC59]; decide)
theorem lowW128 : Sufficient (asInt ![1,1,1,45,45,53]) ![2,3,0,4,1,0] :=
  useNat rel52 nd25 _ (by decide +kernel) (by rw [lowC58]; decide)
theorem lowW129 : Sufficient (asInt ![1,1,1,45,45,53]) ![2,3,0,5,0,0] :=
  useNat rel52 nd25 _ (by decide +kernel) (by rw [lowC59]; decide)
theorem lowW130 : Sufficient (asInt ![1,1,1,49,49,59]) ![2,3,0,4,1,0] :=
  useNat rel53 nd25 _ (by decide +kernel) (by rw [lowC58]; decide)
theorem lowW131 : Sufficient (asInt ![1,1,1,49,49,59]) ![2,3,0,5,0,0] :=
  useNat rel53 nd25 _ (by decide +kernel) (by rw [lowC59]; decide)
theorem lowW132 : Sufficient (asInt ![1,3,3,3,29,29]) ![0,2,3,0,3,2] :=
  useNat rel54 nd31 _ (by decide +kernel) (by rw [lowC73]; decide)
theorem lowW133 : Sufficient (asInt ![1,3,3,3,31,31]) ![0,2,3,0,5,0] :=
  useNat rel55 nd31 _ (by decide +kernel) (by rw [lowC74]; decide)
theorem lowW134 : Sufficient (asInt ![1,3,3,3,39,39]) ![0,2,3,0,3,2] :=
  useNat rel56 nd31 _ (by decide +kernel) (by rw [lowC73]; decide)
theorem lowW135 : Sufficient (asInt ![1,3,3,3,41,41]) ![0,2,3,0,3,2] :=
  useNat rel57 nd31 _ (by decide +kernel) (by rw [lowC73]; decide)
theorem lowW136 : Sufficient (asInt ![1,3,3,3,43,43]) ![0,2,3,0,5,0] :=
  useNat rel58 nd31 _ (by decide +kernel) (by rw [lowC74]; decide)
theorem lowW137 : Sufficient (asInt ![1,3,3,3,61,63]) ![0,3,2,1,3,6] :=
  useNat rel59 nd32 _ (by decide +kernel) (by rw [lowC75]; decide)
theorem lowW138 : Sufficient (asInt ![1,3,3,3,3,3]) ![0,7,6,5,4,3] :=
  useNat rel60 nd8 _ (by decide +kernel) (by rw [lowC12]; decide)
theorem lowW139 : Sufficient (asInt ![1,5,5,5,29,29]) ![0,2,3,0,3,2] :=
  useNat rel61 nd31 _ (by decide +kernel) (by rw [lowC73]; decide)
theorem lowW140 : Sufficient (asInt ![1,5,5,5,31,31]) ![0,2,3,0,5,0] :=
  useNat rel62 nd31 _ (by decide +kernel) (by rw [lowC74]; decide)
theorem lowW141 : Sufficient (asInt ![1,5,5,5,35,35]) ![0,2,3,0,3,2] :=
  useNat rel63 nd31 _ (by decide +kernel) (by rw [lowC73]; decide)
theorem lowW142 : Sufficient (asInt ![1,5,5,5,37,37]) ![0,2,3,0,3,2] :=
  useNat rel64 nd31 _ (by decide +kernel) (by rw [lowC73]; decide)
theorem lowW143 : Sufficient (asInt ![1,5,5,5,39,39]) ![0,2,3,0,3,2] :=
  useNat rel65 nd31 _ (by decide +kernel) (by rw [lowC73]; decide)
theorem lowW144 : Sufficient (asInt ![1,5,5,5,41,41]) ![0,2,3,0,5,0] :=
  useNat rel66 nd31 _ (by decide +kernel) (by rw [lowC74]; decide)
theorem lowW145 : Sufficient (asInt ![1,5,5,5,43,43]) ![0,2,3,0,5,0] :=
  useNat rel67 nd31 _ (by decide +kernel) (by rw [lowC74]; decide)
theorem lowW146 : Sufficient (asInt ![1,5,5,5,55,55]) ![0,2,3,0,3,2] :=
  useNat rel68 nd31 _ (by decide +kernel) (by rw [lowC73]; decide)
theorem lowW147 : Sufficient (asInt ![1,5,5,5,61,63]) ![0,3,2,0,3,1] :=
  useNat rel69 nd33 _ (by decide +kernel) (by rw [lowC76]; decide)
theorem lowW148 : Sufficient (asInt ![1,5,5,5,5,5]) ![0,7,6,5,4,3] :=
  useNat rel70 nd8 _ (by decide +kernel) (by rw [lowC12]; decide)
theorem lowW149 : Sufficient (asInt ![1,7,7,7,35,35]) ![0,2,3,0,3,2] :=
  useNat rel71 nd31 _ (by decide +kernel) (by rw [lowC73]; decide)
theorem lowW150 : Sufficient (asInt ![1,7,7,7,37,37]) ![0,2,3,0,3,2] :=
  useNat rel72 nd31 _ (by decide +kernel) (by rw [lowC73]; decide)
theorem lowW151 : Sufficient (asInt ![1,7,7,7,39,39]) ![0,2,3,0,3,2] :=
  useNat rel73 nd31 _ (by decide +kernel) (by rw [lowC73]; decide)
theorem lowW152 : Sufficient (asInt ![1,7,7,7,43,43]) ![0,2,3,0,5,0] :=
  useNat rel74 nd31 _ (by decide +kernel) (by rw [lowC74]; decide)
theorem lowW153 : Sufficient (asInt ![1,7,7,7,45,45]) ![0,2,3,0,5,0] :=
  useNat rel75 nd31 _ (by decide +kernel) (by rw [lowC74]; decide)
theorem lowW154 : Sufficient (asInt ![1,7,7,7,55,55]) ![0,2,3,0,3,2] :=
  useNat rel76 nd31 _ (by decide +kernel) (by rw [lowC73]; decide)
theorem lowW155 : Sufficient (asInt ![1,7,7,7,7,7]) ![0,7,6,5,4,3] :=
  useNat rel77 nd8 _ (by decide +kernel) (by rw [lowC12]; decide)
theorem lowW156 : Sufficient (asInt ![1,9,9,9,33,33]) ![0,2,3,0,3,2] :=
  useNat rel78 nd31 _ (by decide +kernel) (by rw [lowC73]; decide)
theorem lowW157 : Sufficient (asInt ![1,9,9,9,35,35]) ![0,2,3,0,3,2] :=
  useNat rel79 nd31 _ (by decide +kernel) (by rw [lowC73]; decide)
theorem lowW158 : Sufficient (asInt ![1,9,9,9,43,43]) ![0,2,3,0,5,0] :=
  useNat rel80 nd31 _ (by decide +kernel) (by rw [lowC74]; decide)
theorem lowW159 : Sufficient (asInt ![1,9,9,9,49,49]) ![0,2,3,0,3,2] :=
  useNat rel81 nd31 _ (by decide +kernel) (by rw [lowC73]; decide)
theorem lowW160 : Sufficient (asInt ![1,9,9,9,9,9]) ![0,7,6,5,4,3] :=
  useNat rel82 nd8 _ (by decide +kernel) (by rw [lowC12]; decide)
theorem lowW161 : Sufficient (asInt ![1,11,11,11,23,35]) ![0,2,3,0,3,4] :=
  useNat rel83 nd34 _ (by decide +kernel) (by rw [lowC77]; decide)
theorem lowW162 : Sufficient (asInt ![1,11,11,11,27,27]) ![0,2,3,0,3,2] :=
  useNat rel84 nd31 _ (by decide +kernel) (by rw [lowC73]; decide)
theorem lowW163 : Sufficient (asInt ![1,11,11,11,29,29]) ![0,2,3,0,3,2] :=
  useNat rel85 nd31 _ (by decide +kernel) (by rw [lowC73]; decide)
theorem lowW164 : Sufficient (asInt ![1,11,11,11,29,29]) ![0,2,3,0,5,0] :=
  useNat rel85 nd31 _ (by decide +kernel) (by rw [lowC74]; decide)
theorem lowW165 : Sufficient (asInt ![1,11,11,11,31,31]) ![0,2,3,0,3,2] :=
  useNat rel86 nd31 _ (by decide +kernel) (by rw [lowC73]; decide)
theorem lowW166 : Sufficient (asInt ![1,11,11,11,33,43]) ![0,3,2,1,3,1] :=
  useNat rel87 nd35 _ (by decide +kernel) (by rw [lowC78]; decide)
theorem lowW167 : Sufficient (asInt ![1,11,11,11,35,35]) ![0,2,3,0,5,0] :=
  useNat rel88 nd31 _ (by decide +kernel) (by rw [lowC74]; decide)
theorem lowW168 : Sufficient (asInt ![1,11,11,11,39,39]) ![0,2,3,0,5,0] :=
  useNat rel89 nd31 _ (by decide +kernel) (by rw [lowC74]; decide)
theorem lowW169 : Sufficient (asInt ![1,11,11,11,43,43]) ![0,2,3,0,5,0] :=
  useNat rel90 nd31 _ (by decide +kernel) (by rw [lowC74]; decide)
theorem lowW170 : Sufficient (asInt ![1,11,11,11,49,49]) ![0,2,3,0,3,2] :=
  useNat rel91 nd31 _ (by decide +kernel) (by rw [lowC73]; decide)
theorem lowW171 : Sufficient (asInt ![1,11,11,11,55,55]) ![0,2,3,0,3,2] :=
  useNat rel92 nd31 _ (by decide +kernel) (by rw [lowC73]; decide)
theorem lowW172 : Sufficient (asInt ![1,11,11,11,11,43]) ![0,4,3,2,1,0] :=
  useNat rel93 nd36 _ (by decide +kernel) (by rw [lowC79]; decide)
theorem lowW173 : Sufficient (asInt ![1,11,11,11,11,33]) ![0,4,3,2,1,3] :=
  useNat rel94 nd37 _ (by decide +kernel) (by rw [lowC80]; decide)
theorem lowW174 : Sufficient (asInt ![1,11,11,11,11,33]) ![0,5,4,2,1,1] :=
  useNat rel94 nd37 _ (by decide +kernel) (by rw [lowC81]; decide)
theorem lowW175 : Sufficient (asInt ![1,11,11,11,11,33]) ![0,6,4,2,1,0] :=
  useNat rel94 nd37 _ (by decide +kernel) (by rw [lowC82]; decide)
theorem lowW176 : Sufficient (asInt ![1,11,11,11,11,33]) ![0,6,5,1,0,1] :=
  useNat rel94 nd37 _ (by decide +kernel) (by rw [lowC83]; decide)
theorem lowW177 : Sufficient (asInt ![1,13,43,43,43,43]) ![0,0,6,4,2,1] :=
  useNat rel95 nd38 _ (by decide +kernel) (by rw [lowC84]; decide)
theorem lowW178 : Sufficient (asInt ![1,13,43,43,43,43]) ![0,0,7,5,1,0] :=
  useNat rel95 nd38 _ (by decide +kernel) (by rw [lowC85]; decide)
theorem lowW179 : Sufficient (asInt ![1,13,13,43,43,43]) ![0,1,0,5,4,3] :=
  useNat rel96 nd39 _ (by decide +kernel) (by rw [lowC86]; decide)
theorem lowW180 : Sufficient (asInt ![1,13,13,43,43,43]) ![0,1,0,6,5,1] :=
  useNat rel96 nd39 _ (by decide +kernel) (by rw [lowC87]; decide)
theorem lowW181 : Sufficient (asInt ![1,13,13,43,43,43]) ![0,1,0,7,5,0] :=
  useNat rel96 nd39 _ (by decide +kernel) (by rw [lowC88]; decide)
theorem lowW182 : Sufficient (asInt ![1,13,13,13,43,43]) ![0,2,1,0,4,3] :=
  useNat rel97 nd31 _ (by decide +kernel) (by rw [lowC89]; decide)
theorem lowW183 : Sufficient (asInt ![1,13,13,13,43,43]) ![0,2,1,0,5,2] :=
  useNat rel97 nd31 _ (by decide +kernel) (by rw [lowC90]; decide)
theorem lowW184 : Sufficient (asInt ![1,13,13,13,43,43]) ![0,2,1,0,6,1] :=
  useNat rel97 nd31 _ (by decide +kernel) (by rw [lowC91]; decide)
theorem lowW185 : Sufficient (asInt ![1,13,13,13,43,43]) ![0,2,1,0,7,0] :=
  useNat rel97 nd31 _ (by decide +kernel) (by rw [lowC92]; decide)
theorem lowW186 : Sufficient (asInt ![1,13,13,13,23,23]) ![0,2,3,0,3,2] :=
  useNat rel98 nd31 _ (by decide +kernel) (by rw [lowC73]; decide)
theorem lowW187 : Sufficient (asInt ![1,13,13,13,29,29]) ![0,2,3,0,3,2] :=
  useNat rel99 nd31 _ (by decide +kernel) (by rw [lowC73]; decide)
theorem lowW188 : Sufficient (asInt ![1,13,13,13,29,29]) ![0,2,3,0,5,0] :=
  useNat rel99 nd31 _ (by decide +kernel) (by rw [lowC74]; decide)
theorem lowW189 : Sufficient (asInt ![1,13,13,13,31,31]) ![0,2,3,0,3,2] :=
  useNat rel100 nd31 _ (by decide +kernel) (by rw [lowC73]; decide)
theorem lowW190 : Sufficient (asInt ![1,13,13,13,33,33]) ![0,2,3,0,3,2] :=
  useNat rel101 nd31 _ (by decide +kernel) (by rw [lowC73]; decide)
theorem lowW191 : Sufficient (asInt ![1,13,13,13,35,35]) ![0,2,3,0,3,2] :=
  useNat rel102 nd31 _ (by decide +kernel) (by rw [lowC73]; decide)
theorem lowW192 : Sufficient (asInt ![1,13,13,13,43,43]) ![0,2,3,0,3,2] :=
  useNat rel97 nd31 _ (by decide +kernel) (by rw [lowC73]; decide)
theorem lowW193 : Sufficient (asInt ![1,13,13,13,43,43]) ![0,2,3,0,4,1] :=
  useNat rel97 nd31 _ (by decide +kernel) (by rw [lowC93]; decide)
theorem lowW194 : Sufficient (asInt ![1,13,13,13,43,43]) ![0,2,3,0,5,0] :=
  useNat rel97 nd31 _ (by decide +kernel) (by rw [lowC74]; decide)
theorem lowW195 : Sufficient (asInt ![1,13,13,13,47,47]) ![0,2,3,0,5,0] :=
  useNat rel103 nd31 _ (by decide +kernel) (by rw [lowC74]; decide)
theorem lowW196 : Sufficient (asInt ![1,13,13,13,55,55]) ![0,2,3,0,3,2] :=
  useNat rel104 nd31 _ (by decide +kernel) (by rw [lowC73]; decide)
theorem lowW197 : Sufficient (asInt ![1,13,13,13,13,13]) ![0,7,6,5,4,3] :=
  useNat rel105 nd8 _ (by decide +kernel) (by rw [lowC12]; decide)
theorem lowW198 : Sufficient (asInt ![1,15,43,43,43,43]) ![0,0,6,4,2,1] :=
  useNat rel106 nd38 _ (by decide +kernel) (by rw [lowC84]; decide)
theorem lowW199 : Sufficient (asInt ![1,15,43,43,43,43]) ![0,0,7,5,1,0] :=
  useNat rel106 nd38 _ (by decide +kernel) (by rw [lowC85]; decide)
theorem lowW200 : Sufficient (asInt ![1,15,15,43,43,43]) ![0,1,0,5,4,3] :=
  useNat rel107 nd39 _ (by decide +kernel) (by rw [lowC86]; decide)
theorem lowW201 : Sufficient (asInt ![1,15,15,43,43,43]) ![0,1,0,6,5,1] :=
  useNat rel107 nd39 _ (by decide +kernel) (by rw [lowC87]; decide)
theorem lowW202 : Sufficient (asInt ![1,15,15,43,43,43]) ![0,1,0,7,5,0] :=
  useNat rel107 nd39 _ (by decide +kernel) (by rw [lowC88]; decide)
theorem lowW203 : Sufficient (asInt ![1,15,15,15,43,43]) ![0,2,1,0,4,3] :=
  useNat rel108 nd31 _ (by decide +kernel) (by rw [lowC89]; decide)
theorem lowW204 : Sufficient (asInt ![1,15,15,15,43,43]) ![0,2,1,0,5,2] :=
  useNat rel108 nd31 _ (by decide +kernel) (by rw [lowC90]; decide)
theorem lowW205 : Sufficient (asInt ![1,15,15,15,43,43]) ![0,2,1,0,6,1] :=
  useNat rel108 nd31 _ (by decide +kernel) (by rw [lowC91]; decide)
theorem lowW206 : Sufficient (asInt ![1,15,15,15,43,43]) ![0,2,1,0,7,0] :=
  useNat rel108 nd31 _ (by decide +kernel) (by rw [lowC92]; decide)
theorem lowW207 : Sufficient (asInt ![1,15,15,15,27,27]) ![0,2,3,0,3,2] :=
  useNat rel109 nd31 _ (by decide +kernel) (by rw [lowC73]; decide)
theorem lowW208 : Sufficient (asInt ![1,15,15,15,29,43]) ![0,3,2,0,3,4] :=
  useNat rel110 nd40 _ (by decide +kernel) (by rw [lowC94]; decide)
theorem lowW209 : Sufficient (asInt ![1,15,15,15,29,57]) ![0,3,2,0,1,0] :=
  useNat rel111 nd41 _ (by decide +kernel) (by rw [lowC95]; decide)
theorem lowW210 : Sufficient (asInt ![1,15,15,15,43,43]) ![0,2,3,0,3,2] :=
  useNat rel108 nd31 _ (by decide +kernel) (by rw [lowC73]; decide)
theorem lowW211 : Sufficient (asInt ![1,15,15,15,43,43]) ![0,2,3,0,4,1] :=
  useNat rel108 nd31 _ (by decide +kernel) (by rw [lowC93]; decide)
theorem lowW212 : Sufficient (asInt ![1,15,15,15,43,43]) ![0,2,3,0,5,0] :=
  useNat rel108 nd31 _ (by decide +kernel) (by rw [lowC74]; decide)
theorem lowW213 : Sufficient (asInt ![1,15,15,15,15,15]) ![0,7,6,5,4,3] :=
  useNat rel112 nd8 _ (by decide +kernel) (by rw [lowC12]; decide)
theorem lowW214 : Sufficient (asInt ![1,17,17,37,37,37]) ![0,1,0,5,4,2] :=
  useNat rel113 nd42 _ (by decide +kernel) (by rw [lowC96]; decide)
theorem lowW215 : Sufficient (asInt ![1,17,17,37,37,37]) ![0,1,0,6,4,1] :=
  useNat rel113 nd42 _ (by decide +kernel) (by rw [lowC97]; decide)
theorem lowW216 : Sufficient (asInt ![1,17,17,37,37,37]) ![0,1,0,7,4,0] :=
  useNat rel113 nd42 _ (by decide +kernel) (by rw [lowC98]; decide)
theorem lowW217 : Sufficient (asInt ![1,17,17,17,37,37]) ![0,2,1,0,4,3] :=
  useNat rel114 nd31 _ (by decide +kernel) (by rw [lowC89]; decide)
theorem lowW218 : Sufficient (asInt ![1,17,17,17,37,37]) ![0,2,1,0,5,2] :=
  useNat rel114 nd31 _ (by decide +kernel) (by rw [lowC90]; decide)
theorem lowW219 : Sufficient (asInt ![1,17,17,17,37,37]) ![0,2,1,0,6,1] :=
  useNat rel114 nd31 _ (by decide +kernel) (by rw [lowC91]; decide)
theorem lowW220 : Sufficient (asInt ![1,17,17,17,37,37]) ![0,2,1,0,7,0] :=
  useNat rel114 nd31 _ (by decide +kernel) (by rw [lowC92]; decide)
theorem lowW221 : Sufficient (asInt ![1,17,17,17,19,19]) ![0,2,3,0,3,2] :=
  useNat rel115 nd31 _ (by decide +kernel) (by rw [lowC73]; decide)
theorem lowW222 : Sufficient (asInt ![1,17,17,17,21,21]) ![0,2,3,0,3,2] :=
  useNat rel116 nd31 _ (by decide +kernel) (by rw [lowC73]; decide)
theorem lowW223 : Sufficient (asInt ![1,17,17,17,25,25]) ![0,2,3,1,3,2] :=
  useNat rel117 nd43 _ (by decide +kernel) (by rw [lowC99]; decide)
theorem lowW224 : Sufficient (asInt ![1,17,17,17,27,27]) ![0,2,3,0,3,2] :=
  useNat rel118 nd31 _ (by decide +kernel) (by rw [lowC73]; decide)
theorem lowW225 : Sufficient (asInt ![1,17,17,17,37,37]) ![0,2,3,0,3,2] :=
  useNat rel114 nd31 _ (by decide +kernel) (by rw [lowC73]; decide)
theorem lowW226 : Sufficient (asInt ![1,17,17,17,37,37]) ![0,2,3,0,4,1] :=
  useNat rel114 nd31 _ (by decide +kernel) (by rw [lowC93]; decide)
theorem lowW227 : Sufficient (asInt ![1,17,17,17,37,37]) ![0,2,3,0,5,0] :=
  useNat rel114 nd31 _ (by decide +kernel) (by rw [lowC74]; decide)
theorem lowW228 : Sufficient (asInt ![1,17,17,17,43,43]) ![0,2,3,0,5,0] :=
  useNat rel119 nd31 _ (by decide +kernel) (by rw [lowC74]; decide)
theorem lowW229 : Sufficient (asInt ![1,17,17,17,17,17]) ![0,7,6,5,4,3] :=
  useNat rel120 nd8 _ (by decide +kernel) (by rw [lowC12]; decide)
theorem lowW230 : Sufficient (asInt ![1,19,37,37,37,37]) ![0,0,6,3,1,0] :=
  useNat rel121 nd44 _ (by decide +kernel) (by rw [lowC100]; decide)
theorem lowW231 : Sufficient (asInt ![1,19,37,37,37,37]) ![0,0,7,2,1,0] :=
  useNat rel121 nd44 _ (by decide +kernel) (by rw [lowC101]; decide)
theorem lowW232 : Sufficient (asInt ![1,19,49,49,49,49]) ![0,0,6,4,2,1] :=
  useNat rel122 nd45 _ (by decide +kernel) (by rw [lowC102]; decide)
theorem lowW233 : Sufficient (asInt ![1,19,49,49,49,49]) ![0,0,7,5,1,0] :=
  useNat rel122 nd45 _ (by decide +kernel) (by rw [lowC103]; decide)
theorem lowW234 : Sufficient (asInt ![1,19,19,37,37,55]) ![0,1,0,5,3,6] :=
  useNat rel123 nd46 _ (by decide +kernel) (by rw [lowC104]; decide)
theorem lowW235 : Sufficient (asInt ![1,19,19,37,37,37]) ![0,1,0,6,5,4] :=
  useNat rel124 nd47 _ (by decide +kernel) (by rw [lowC105]; decide)
theorem lowW236 : Sufficient (asInt ![1,19,19,37,37,37]) ![0,1,0,7,6,2] :=
  useNat rel124 nd47 _ (by decide +kernel) (by rw [lowC106]; decide)
theorem lowW237 : Sufficient (asInt ![1,19,19,49,49,49]) ![0,1,0,5,4,2] :=
  useNat rel125 nd48 _ (by decide +kernel) (by rw [lowC107]; decide)
theorem lowW238 : Sufficient (asInt ![1,19,19,49,49,49]) ![0,1,0,6,4,1] :=
  useNat rel125 nd48 _ (by decide +kernel) (by rw [lowC108]; decide)
theorem lowW239 : Sufficient (asInt ![1,19,19,49,49,49]) ![0,1,0,7,4,0] :=
  useNat rel125 nd48 _ (by decide +kernel) (by rw [lowC109]; decide)
theorem lowW240 : Sufficient (asInt ![1,19,19,19,37,55]) ![0,2,1,0,4,5] :=
  useNat rel126 nd40 _ (by decide +kernel) (by rw [lowC110]; decide)
theorem lowW241 : Sufficient (asInt ![1,19,19,19,37,55]) ![0,2,1,0,5,4] :=
  useNat rel126 nd40 _ (by decide +kernel) (by rw [lowC111]; decide)
theorem lowW242 : Sufficient (asInt ![1,19,19,19,37,55]) ![0,2,1,0,6,3] :=
  useNat rel126 nd40 _ (by decide +kernel) (by rw [lowC112]; decide)
theorem lowW243 : Sufficient (asInt ![1,19,19,19,37,37]) ![0,2,1,0,7,6] :=
  useNat rel127 nd49 _ (by decide +kernel) (by rw [lowC113]; decide)
theorem lowW244 : Sufficient (asInt ![1,19,19,19,49,49]) ![0,2,1,0,4,3] :=
  useNat rel128 nd31 _ (by decide +kernel) (by rw [lowC89]; decide)
theorem lowW245 : Sufficient (asInt ![1,19,19,19,49,49]) ![0,2,1,0,5,2] :=
  useNat rel128 nd31 _ (by decide +kernel) (by rw [lowC90]; decide)
theorem lowW246 : Sufficient (asInt ![1,19,19,19,49,49]) ![0,2,1,0,6,1] :=
  useNat rel128 nd31 _ (by decide +kernel) (by rw [lowC91]; decide)
theorem lowW247 : Sufficient (asInt ![1,19,19,19,49,49]) ![0,2,1,0,7,0] :=
  useNat rel128 nd31 _ (by decide +kernel) (by rw [lowC92]; decide)
theorem lowW248 : Sufficient (asInt ![1,19,19,19,23,23]) ![0,2,3,0,3,2] :=
  useNat rel129 nd31 _ (by decide +kernel) (by rw [lowC73]; decide)
theorem lowW249 : Sufficient (asInt ![1,19,19,19,25,25]) ![0,2,3,0,3,2] :=
  useNat rel130 nd31 _ (by decide +kernel) (by rw [lowC73]; decide)
theorem lowW250 : Sufficient (asInt ![1,19,19,19,27,27]) ![0,2,3,0,5,0] :=
  useNat rel131 nd31 _ (by decide +kernel) (by rw [lowC74]; decide)
theorem lowW251 : Sufficient (asInt ![1,19,19,19,29,29]) ![0,2,3,1,3,2] :=
  useNat rel132 nd50 _ (by decide +kernel) (by rw [lowC114]; decide)
theorem lowW252 : Sufficient (asInt ![1,19,19,19,31,31]) ![0,2,3,0,3,2] :=
  useNat rel133 nd31 _ (by decide +kernel) (by rw [lowC73]; decide)
theorem lowW253 : Sufficient (asInt ![1,19,19,19,37,55]) ![0,3,2,0,3,4] :=
  useNat rel126 nd40 _ (by decide +kernel) (by rw [lowC94]; decide)
theorem lowW254 : Sufficient (asInt ![1,19,19,19,37,55]) ![0,3,2,1,4,2] :=
  useNat rel126 nd40 _ (by decide +kernel) (by rw [lowC115]; decide)
theorem lowW255 : Sufficient (asInt ![1,19,19,19,37,37]) ![0,3,2,1,6,4] :=
  useNat rel127 nd49 _ (by decide +kernel) (by rw [lowC116]; decide)
theorem lowW256 : Sufficient (asInt ![1,19,19,19,37,37]) ![0,3,2,1,7,3] :=
  useNat rel127 nd49 _ (by decide +kernel) (by rw [lowC117]; decide)
theorem lowW257 : Sufficient (asInt ![1,19,19,19,43,43]) ![0,2,3,0,5,0] :=
  useNat rel134 nd31 _ (by decide +kernel) (by rw [lowC74]; decide)
theorem lowW258 : Sufficient (asInt ![1,19,19,19,49,49]) ![0,2,3,0,3,2] :=
  useNat rel128 nd31 _ (by decide +kernel) (by rw [lowC73]; decide)
theorem lowW259 : Sufficient (asInt ![1,19,19,19,49,49]) ![0,2,3,0,4,1] :=
  useNat rel128 nd31 _ (by decide +kernel) (by rw [lowC93]; decide)
theorem lowW260 : Sufficient (asInt ![1,19,19,19,49,49]) ![0,2,3,0,5,0] :=
  useNat rel128 nd31 _ (by decide +kernel) (by rw [lowC74]; decide)
theorem lowW261 : Sufficient (asInt ![1,21,21,21,23,23]) ![0,2,3,0,3,2] :=
  useNat rel135 nd31 _ (by decide +kernel) (by rw [lowC73]; decide)
theorem lowW262 : Sufficient (asInt ![1,21,21,21,27,27]) ![0,2,3,0,5,0] :=
  useNat rel136 nd31 _ (by decide +kernel) (by rw [lowC74]; decide)
theorem lowW263 : Sufficient (asInt ![1,21,21,21,31,31]) ![0,2,3,1,3,2] :=
  useNat rel137 nd43 _ (by decide +kernel) (by rw [lowC99]; decide)
theorem lowW264 : Sufficient (asInt ![1,21,21,21,43,53]) ![0,3,2,0,1,0] :=
  useNat rel138 nd51 _ (by decide +kernel) (by rw [lowC118]; decide)
theorem lowW265 : Sufficient (asInt ![1,21,21,21,43,43]) ![0,3,2,1,7,6] :=
  useNat rel139 nd52 _ (by decide +kernel) (by rw [lowC119]; decide)
theorem lowW266 : Sufficient (asInt ![1,21,21,21,49,49]) ![0,2,3,0,3,2] :=
  useNat rel140 nd31 _ (by decide +kernel) (by rw [lowC73]; decide)
theorem lowW267 : Sufficient (asInt ![1,21,21,21,21,63]) ![0,4,3,2,1,3] :=
  useNat rel141 nd37 _ (by decide +kernel) (by rw [lowC80]; decide)
theorem lowW268 : Sufficient (asInt ![1,21,21,21,43,43]) ![0,4,3,2,7,3] :=
  useNat rel139 nd52 _ (by decide +kernel) (by rw [lowC120]; decide)
theorem lowW269 : Sufficient (asInt ![1,21,21,21,21,63]) ![0,5,4,2,1,1] :=
  useNat rel141 nd37 _ (by decide +kernel) (by rw [lowC81]; decide)
theorem lowW270 : Sufficient (asInt ![1,21,21,21,21,43]) ![0,5,4,3,2,6] :=
  useNat rel142 nd53 _ (by decide +kernel) (by rw [lowC121]; decide)
theorem lowW271 : Sufficient (asInt ![1,21,21,21,21,43]) ![0,6,5,4,3,2] :=
  useNat rel142 nd53 _ (by decide +kernel) (by rw [lowC122]; decide)
theorem lowW272 : Sufficient (asInt ![1,23,23,23,31,31]) ![0,2,3,0,3,2] :=
  useNat rel143 nd31 _ (by decide +kernel) (by rw [lowC73]; decide)
theorem lowW273 : Sufficient (asInt ![1,23,23,23,35,35]) ![0,2,3,1,5,0] :=
  useNat rel144 nd50 _ (by decide +kernel) (by rw [lowC123]; decide)
theorem lowW274 : Sufficient (asInt ![1,23,23,23,43,43]) ![0,2,3,0,5,0] :=
  useNat rel145 nd31 _ (by decide +kernel) (by rw [lowC74]; decide)
theorem lowW275 : Sufficient (asInt ![1,23,23,23,23,35]) ![0,4,3,2,1,0] :=
  useNat rel146 nd54 _ (by decide +kernel) (by rw [lowC124]; decide)
theorem lowW276 : Sufficient (asInt ![1,23,23,23,23,35]) ![0,5,4,1,0,0] :=
  useNat rel146 nd54 _ (by decide +kernel) (by rw [lowC125]; decide)
theorem lowW277 : Sufficient (asInt ![1,23,23,23,23,35]) ![0,6,3,1,0,0] :=
  useNat rel146 nd54 _ (by decide +kernel) (by rw [lowC126]; decide)
theorem lowW278 : Sufficient (asInt ![1,25,25,25,27,27]) ![0,2,3,1,3,2] :=
  useNat rel147 nd55 _ (by decide +kernel) (by rw [lowC127]; decide)
theorem lowW279 : Sufficient (asInt ![1,25,25,25,43,43]) ![0,2,3,0,5,0] :=
  useNat rel148 nd31 _ (by decide +kernel) (by rw [lowC74]; decide)
theorem lowW280 : Sufficient (asInt ![1,25,25,25,51,53]) ![0,3,2,1,6,1] :=
  useNat rel149 nd56 _ (by decide +kernel) (by rw [lowC128]; decide)
theorem lowW281 : Sufficient (asInt ![1,25,25,25,25,27]) ![0,4,3,2,1,0] :=
  useNat rel150 nd54 _ (by decide +kernel) (by rw [lowC124]; decide)
theorem lowW282 : Sufficient (asInt ![1,25,25,25,25,53]) ![0,4,3,2,1,3] :=
  useNat rel151 nd57 _ (by decide +kernel) (by rw [lowC129]; decide)
theorem lowW283 : Sufficient (asInt ![1,25,25,25,51,51]) ![0,3,4,2,7,6] :=
  useNat rel16 nd11 _ (by decide +kernel) (by rw [lowC130]; decide)
theorem lowW284 : Sufficient (asInt ![1,25,25,25,25,27]) ![0,5,4,1,0,0] :=
  useNat rel150 nd54 _ (by decide +kernel) (by rw [lowC125]; decide)
theorem lowW285 : Sufficient (asInt ![1,25,25,25,25,27]) ![0,6,3,1,0,0] :=
  useNat rel150 nd54 _ (by decide +kernel) (by rw [lowC126]; decide)
theorem lowW286 : Sufficient (asInt ![1,27,27,43,43,43]) ![0,1,0,5,4,3] :=
  useNat rel152 nd39 _ (by decide +kernel) (by rw [lowC86]; decide)
theorem lowW287 : Sufficient (asInt ![1,27,27,43,43,43]) ![0,1,0,6,5,1] :=
  useNat rel152 nd39 _ (by decide +kernel) (by rw [lowC87]; decide)
theorem lowW288 : Sufficient (asInt ![1,27,27,43,43,43]) ![0,1,0,7,5,0] :=
  useNat rel152 nd39 _ (by decide +kernel) (by rw [lowC88]; decide)
theorem lowW289 : Sufficient (asInt ![1,27,27,27,43,43]) ![0,2,1,0,4,3] :=
  useNat rel153 nd31 _ (by decide +kernel) (by rw [lowC89]; decide)
theorem lowW290 : Sufficient (asInt ![1,27,27,27,43,43]) ![0,2,1,0,5,2] :=
  useNat rel153 nd31 _ (by decide +kernel) (by rw [lowC90]; decide)
theorem lowW291 : Sufficient (asInt ![1,27,27,27,43,43]) ![0,2,1,0,6,1] :=
  useNat rel153 nd31 _ (by decide +kernel) (by rw [lowC91]; decide)
theorem lowW292 : Sufficient (asInt ![1,27,27,27,43,43]) ![0,2,1,0,7,0] :=
  useNat rel153 nd31 _ (by decide +kernel) (by rw [lowC92]; decide)
theorem lowW293 : Sufficient (asInt ![1,27,27,27,43,43]) ![0,2,3,0,3,2] :=
  useNat rel153 nd31 _ (by decide +kernel) (by rw [lowC73]; decide)
theorem lowW294 : Sufficient (asInt ![1,27,27,27,43,43]) ![0,2,3,0,4,1] :=
  useNat rel153 nd31 _ (by decide +kernel) (by rw [lowC93]; decide)
theorem lowW295 : Sufficient (asInt ![1,27,27,27,43,43]) ![0,2,3,0,5,0] :=
  useNat rel153 nd31 _ (by decide +kernel) (by rw [lowC74]; decide)
theorem lowW296 : Sufficient (asInt ![1,27,27,27,27,27]) ![0,7,6,5,4,3] :=
  useNat rel154 nd8 _ (by decide +kernel) (by rw [lowC12]; decide)
theorem lowW297 : Sufficient (asInt ![1,29,29,43,43,43]) ![0,1,0,5,4,3] :=
  useNat rel155 nd39 _ (by decide +kernel) (by rw [lowC86]; decide)
theorem lowW298 : Sufficient (asInt ![1,29,29,43,43,43]) ![0,1,0,6,5,1] :=
  useNat rel155 nd39 _ (by decide +kernel) (by rw [lowC87]; decide)
theorem lowW299 : Sufficient (asInt ![1,29,29,43,43,43]) ![0,1,0,7,5,0] :=
  useNat rel155 nd39 _ (by decide +kernel) (by rw [lowC88]; decide)
theorem lowW300 : Sufficient (asInt ![1,29,29,29,43,57]) ![0,2,1,0,4,5] :=
  useNat rel156 nd58 _ (by decide +kernel) (by rw [lowC131]; decide)
theorem lowW301 : Sufficient (asInt ![1,29,29,29,43,43]) ![0,2,1,0,5,3] :=
  useNat rel157 nd43 _ (by decide +kernel) (by rw [lowC132]; decide)
theorem lowW302 : Sufficient (asInt ![1,29,29,29,43,43]) ![0,2,1,0,6,2] :=
  useNat rel157 nd43 _ (by decide +kernel) (by rw [lowC133]; decide)
theorem lowW303 : Sufficient (asInt ![1,29,29,29,43,43]) ![0,2,1,0,7,1] :=
  useNat rel157 nd43 _ (by decide +kernel) (by rw [lowC134]; decide)
theorem lowW304 : Sufficient (asInt ![1,29,29,29,33,33]) ![0,2,3,0,5,0] :=
  useNat rel158 nd31 _ (by decide +kernel) (by rw [lowC74]; decide)
theorem lowW305 : Sufficient (asInt ![1,29,29,29,39,39]) ![0,2,3,0,5,0] :=
  useNat rel159 nd31 _ (by decide +kernel) (by rw [lowC74]; decide)
theorem lowW306 : Sufficient (asInt ![1,29,29,29,43,43]) ![0,2,3,1,3,2] :=
  useNat rel157 nd43 _ (by decide +kernel) (by rw [lowC99]; decide)
theorem lowW307 : Sufficient (asInt ![1,29,29,29,43,43]) ![0,2,3,1,4,1] :=
  useNat rel157 nd43 _ (by decide +kernel) (by rw [lowC135]; decide)
theorem lowW308 : Sufficient (asInt ![1,29,29,29,43,43]) ![0,2,3,1,5,0] :=
  useNat rel157 nd43 _ (by decide +kernel) (by rw [lowC136]; decide)
theorem lowW309 : Sufficient (asInt ![1,29,29,29,49,49]) ![0,3,2,1,6,4] :=
  useNat rel160 nd14 _ (by decide +kernel) (by rw [lowC137]; decide)
theorem lowW310 : Sufficient (asInt ![1,31,31,43,43,43]) ![0,1,0,5,4,3] :=
  useNat rel161 nd39 _ (by decide +kernel) (by rw [lowC86]; decide)
theorem lowW311 : Sufficient (asInt ![1,31,31,43,43,43]) ![0,1,0,6,5,1] :=
  useNat rel161 nd39 _ (by decide +kernel) (by rw [lowC87]; decide)
theorem lowW312 : Sufficient (asInt ![1,31,31,43,43,43]) ![0,1,0,7,5,0] :=
  useNat rel161 nd39 _ (by decide +kernel) (by rw [lowC88]; decide)
theorem lowW313 : Sufficient (asInt ![1,31,31,31,43,43]) ![0,2,1,0,4,3] :=
  useNat rel162 nd31 _ (by decide +kernel) (by rw [lowC89]; decide)
theorem lowW314 : Sufficient (asInt ![1,31,31,31,43,43]) ![0,2,1,0,5,2] :=
  useNat rel162 nd31 _ (by decide +kernel) (by rw [lowC90]; decide)
theorem lowW315 : Sufficient (asInt ![1,31,31,31,43,43]) ![0,2,1,0,6,1] :=
  useNat rel162 nd31 _ (by decide +kernel) (by rw [lowC91]; decide)
theorem lowW316 : Sufficient (asInt ![1,31,31,31,43,43]) ![0,2,1,0,7,0] :=
  useNat rel162 nd31 _ (by decide +kernel) (by rw [lowC92]; decide)
theorem lowW317 : Sufficient (asInt ![1,31,31,31,43,43]) ![0,2,3,0,3,2] :=
  useNat rel162 nd31 _ (by decide +kernel) (by rw [lowC73]; decide)
theorem lowW318 : Sufficient (asInt ![1,31,31,31,43,43]) ![0,2,3,0,4,1] :=
  useNat rel162 nd31 _ (by decide +kernel) (by rw [lowC93]; decide)
theorem lowW319 : Sufficient (asInt ![1,31,31,31,43,43]) ![0,2,3,0,5,0] :=
  useNat rel162 nd31 _ (by decide +kernel) (by rw [lowC74]; decide)
theorem lowW320 : Sufficient (asInt ![1,31,31,31,45,45]) ![0,2,3,0,3,2] :=
  useNat rel163 nd31 _ (by decide +kernel) (by rw [lowC73]; decide)
theorem lowW321 : Sufficient (asInt ![1,31,31,31,31,31]) ![0,7,6,5,4,3] :=
  useNat rel164 nd8 _ (by decide +kernel) (by rw [lowC12]; decide)
theorem lowW322 : Sufficient (asInt ![1,33,33,33,43,43]) ![0,2,3,0,5,0] :=
  useNat rel165 nd31 _ (by decide +kernel) (by rw [lowC74]; decide)
theorem lowW323 : Sufficient (asInt ![1,35,35,35,37,37]) ![0,2,3,0,3,2] :=
  useNat rel166 nd31 _ (by decide +kernel) (by rw [lowC73]; decide)
theorem lowW324 : Sufficient (asInt ![1,35,35,35,43,43]) ![0,2,3,0,5,0] :=
  useNat rel167 nd31 _ (by decide +kernel) (by rw [lowC74]; decide)
theorem lowW325 : Sufficient (asInt ![1,37,37,37,43,43]) ![0,2,3,0,5,0] :=
  useNat rel168 nd31 _ (by decide +kernel) (by rw [lowC74]; decide)
theorem lowW326 : Sufficient (asInt ![1,39,39,39,43,43]) ![0,2,3,0,5,0] :=
  useNat rel169 nd31 _ (by decide +kernel) (by rw [lowC74]; decide)
theorem lowW327 : Sufficient (asInt ![1,41,41,41,43,43]) ![0,3,2,1,6,4] :=
  useNat rel22 nd14 _ (by decide +kernel) (by rw [lowC137]; decide)
theorem lowW328 : Sufficient (asInt ![1,1,3,3,29,33]) ![1,0,2,1,3,2] :=
  useNat rel170 nd59 _ (by decide +kernel) (by rw [lowC138]; decide)
theorem lowW329 : Sufficient (asInt ![1,1,3,3,31,31]) ![1,0,2,1,7,2] :=
  useNat rel171 nd60 _ (by decide +kernel) (by rw [lowC139]; decide)
theorem lowW330 : Sufficient (asInt ![1,1,3,3,39,43]) ![1,0,2,1,3,2] :=
  useNat rel172 nd59 _ (by decide +kernel) (by rw [lowC138]; decide)
theorem lowW331 : Sufficient (asInt ![1,1,3,3,41,43]) ![1,0,2,1,3,4] :=
  useNat rel173 nd61 _ (by decide +kernel) (by rw [lowC140]; decide)
theorem lowW332 : Sufficient (asInt ![1,1,3,3,43,43]) ![1,0,2,1,7,2] :=
  useNat rel174 nd60 _ (by decide +kernel) (by rw [lowC139]; decide)
theorem lowW333 : Sufficient (asInt ![1,1,3,61,61,63]) ![1,0,2,3,2,6] :=
  useNat rel175 nd62 _ (by decide +kernel) (by rw [lowC141]; decide)
theorem lowW334 : Sufficient (asInt ![1,1,3,3,29,33]) ![1,0,3,2,2,1] :=
  useNat rel170 nd59 _ (by decide +kernel) (by rw [lowC142]; decide)
theorem lowW335 : Sufficient (asInt ![1,1,3,3,29,33]) ![1,0,3,2,3,0] :=
  useNat rel170 nd59 _ (by decide +kernel) (by rw [lowC143]; decide)
theorem lowW336 : Sufficient (asInt ![1,1,3,3,31,31]) ![1,0,3,2,6,1] :=
  useNat rel171 nd60 _ (by decide +kernel) (by rw [lowC144]; decide)
theorem lowW337 : Sufficient (asInt ![1,1,3,3,31,31]) ![1,0,3,2,7,0] :=
  useNat rel171 nd60 _ (by decide +kernel) (by rw [lowC145]; decide)
theorem lowW338 : Sufficient (asInt ![1,1,3,3,39,43]) ![1,0,3,2,2,1] :=
  useNat rel172 nd59 _ (by decide +kernel) (by rw [lowC142]; decide)
theorem lowW339 : Sufficient (asInt ![1,1,3,3,39,43]) ![1,0,3,2,3,0] :=
  useNat rel172 nd59 _ (by decide +kernel) (by rw [lowC143]; decide)
theorem lowW340 : Sufficient (asInt ![1,1,3,3,41,43]) ![1,0,3,2,2,3] :=
  useNat rel173 nd61 _ (by decide +kernel) (by rw [lowC146]; decide)
theorem lowW341 : Sufficient (asInt ![1,1,3,3,41,43]) ![1,0,3,2,3,2] :=
  useNat rel173 nd61 _ (by decide +kernel) (by rw [lowC147]; decide)
theorem lowW342 : Sufficient (asInt ![1,1,3,3,43,43]) ![1,0,3,2,6,1] :=
  useNat rel174 nd60 _ (by decide +kernel) (by rw [lowC144]; decide)
theorem lowW343 : Sufficient (asInt ![1,1,3,3,43,43]) ![1,0,3,2,7,0] :=
  useNat rel174 nd60 _ (by decide +kernel) (by rw [lowC145]; decide)
theorem lowW344 : Sufficient (asInt ![1,1,3,61,63,63]) ![1,0,3,2,7,4] :=
  useNat rel176 nd63 _ (by decide +kernel) (by rw [lowC148]; decide)
theorem lowW345 : Sufficient (asInt ![1,1,3,61,61,63]) ![1,0,3,3,2,5] :=
  useNat rel175 nd62 _ (by decide +kernel) (by rw [lowC149]; decide)
theorem lowW346 : Sufficient (asInt ![1,1,3,3,3,7]) ![1,0,6,5,4,1] :=
  useNat rel177 nd64 _ (by decide +kernel) (by rw [lowC150]; decide)
theorem lowW347 : Sufficient (asInt ![1,1,3,3,3,9]) ![1,0,6,5,1,0] :=
  useNat rel178 nd65 _ (by decide +kernel) (by rw [lowC151]; decide)
theorem lowW348 : Sufficient (asInt ![1,1,3,3,3,7]) ![1,0,7,5,3,1] :=
  useNat rel177 nd64 _ (by decide +kernel) (by rw [lowC152]; decide)
theorem lowW349 : Sufficient (asInt ![1,1,3,3,3,9]) ![1,0,7,5,0,0] :=
  useNat rel178 nd65 _ (by decide +kernel) (by rw [lowC153]; decide)
theorem lowW350 : Sufficient (asInt ![1,1,3,3,3,5]) ![1,0,7,6,5,3] :=
  useNat rel179 nd66 _ (by decide +kernel) (by rw [lowC154]; decide)
theorem lowW351 : Sufficient (asInt ![1,1,5,5,29,33]) ![1,0,2,1,3,1] :=
  useNat rel180 nd67 _ (by decide +kernel) (by rw [lowC155]; decide)
theorem lowW352 : Sufficient (asInt ![1,1,5,5,31,31]) ![1,0,2,1,7,2] :=
  useNat rel181 nd60 _ (by decide +kernel) (by rw [lowC139]; decide)
theorem lowW353 : Sufficient (asInt ![1,1,5,5,35,41]) ![1,0,2,1,3,1] :=
  useNat rel182 nd68 _ (by decide +kernel) (by rw [lowC156]; decide)
theorem lowW354 : Sufficient (asInt ![1,1,5,5,37,41]) ![1,0,2,1,3,1] :=
  useNat rel183 nd67 _ (by decide +kernel) (by rw [lowC155]; decide)
theorem lowW355 : Sufficient (asInt ![1,1,5,5,37,43]) ![1,0,2,1,3,1] :=
  useNat rel184 nd68 _ (by decide +kernel) (by rw [lowC156]; decide)
theorem lowW356 : Sufficient (asInt ![1,1,5,5,39,43]) ![1,0,2,1,3,1] :=
  useNat rel185 nd67 _ (by decide +kernel) (by rw [lowC155]; decide)
theorem lowW357 : Sufficient (asInt ![1,1,5,5,41,41]) ![1,0,2,1,7,2] :=
  useNat rel186 nd60 _ (by decide +kernel) (by rw [lowC139]; decide)
theorem lowW358 : Sufficient (asInt ![1,1,5,5,43,43]) ![1,0,2,1,7,2] :=
  useNat rel187 nd60 _ (by decide +kernel) (by rw [lowC139]; decide)
theorem lowW359 : Sufficient (asInt ![1,1,5,5,55,61]) ![1,0,2,1,3,2] :=
  useNat rel188 nd69 _ (by decide +kernel) (by rw [lowC157]; decide)
theorem lowW360 : Sufficient (asInt ![1,1,5,5,61,63]) ![1,0,2,1,3,4] :=
  useNat rel189 nd70 _ (by decide +kernel) (by rw [lowC158]; decide)
theorem lowW361 : Sufficient (asInt ![1,1,5,5,29,33]) ![1,0,3,2,2,0] :=
  useNat rel180 nd67 _ (by decide +kernel) (by rw [lowC159]; decide)
theorem lowW362 : Sufficient (asInt ![1,1,5,5,31,31]) ![1,0,3,2,6,1] :=
  useNat rel181 nd60 _ (by decide +kernel) (by rw [lowC144]; decide)
theorem lowW363 : Sufficient (asInt ![1,1,5,5,31,31]) ![1,0,3,2,7,0] :=
  useNat rel181 nd60 _ (by decide +kernel) (by rw [lowC145]; decide)
theorem lowW364 : Sufficient (asInt ![1,1,5,5,35,41]) ![1,0,3,2,2,0] :=
  useNat rel182 nd68 _ (by decide +kernel) (by rw [lowC160]; decide)
theorem lowW365 : Sufficient (asInt ![1,1,5,5,37,41]) ![1,0,3,2,2,0] :=
  useNat rel183 nd67 _ (by decide +kernel) (by rw [lowC159]; decide)
theorem lowW366 : Sufficient (asInt ![1,1,5,5,37,43]) ![1,0,3,2,2,0] :=
  useNat rel184 nd68 _ (by decide +kernel) (by rw [lowC160]; decide)
theorem lowW367 : Sufficient (asInt ![1,1,5,5,39,43]) ![1,0,3,2,2,0] :=
  useNat rel185 nd67 _ (by decide +kernel) (by rw [lowC159]; decide)
theorem lowW368 : Sufficient (asInt ![1,1,5,5,41,41]) ![1,0,3,2,6,1] :=
  useNat rel186 nd60 _ (by decide +kernel) (by rw [lowC144]; decide)
theorem lowW369 : Sufficient (asInt ![1,1,5,5,41,41]) ![1,0,3,2,7,0] :=
  useNat rel186 nd60 _ (by decide +kernel) (by rw [lowC145]; decide)
theorem lowW370 : Sufficient (asInt ![1,1,5,5,43,43]) ![1,0,3,2,6,1] :=
  useNat rel187 nd60 _ (by decide +kernel) (by rw [lowC144]; decide)
theorem lowW371 : Sufficient (asInt ![1,1,5,5,43,43]) ![1,0,3,2,7,0] :=
  useNat rel187 nd60 _ (by decide +kernel) (by rw [lowC145]; decide)
theorem lowW372 : Sufficient (asInt ![1,1,5,5,55,61]) ![1,0,3,2,2,1] :=
  useNat rel188 nd69 _ (by decide +kernel) (by rw [lowC161]; decide)
theorem lowW373 : Sufficient (asInt ![1,1,5,5,55,61]) ![1,0,3,2,3,0] :=
  useNat rel188 nd69 _ (by decide +kernel) (by rw [lowC162]; decide)
theorem lowW374 : Sufficient (asInt ![1,1,5,5,61,63]) ![1,0,3,2,2,3] :=
  useNat rel189 nd70 _ (by decide +kernel) (by rw [lowC163]; decide)
theorem lowW375 : Sufficient (asInt ![1,1,5,5,61,63]) ![1,0,3,2,3,2] :=
  useNat rel189 nd70 _ (by decide +kernel) (by rw [lowC164]; decide)
theorem lowW376 : Sufficient (asInt ![1,1,5,5,5,9]) ![1,0,6,5,3,1] :=
  useNat rel190 nd17 _ (by decide +kernel) (by rw [lowC25]; decide)
theorem lowW377 : Sufficient (asInt ![1,1,5,5,5,11]) ![1,0,6,5,3,1] :=
  useNat rel191 nd18 _ (by decide +kernel) (by rw [lowC27]; decide)
theorem lowW378 : Sufficient (asInt ![1,1,5,5,5,15]) ![1,0,6,5,1,0] :=
  useNat rel192 nd65 _ (by decide +kernel) (by rw [lowC151]; decide)
theorem lowW379 : Sufficient (asInt ![1,1,5,5,5,9]) ![1,0,7,6,2,0] :=
  useNat rel190 nd17 _ (by decide +kernel) (by rw [lowC26]; decide)
theorem lowW380 : Sufficient (asInt ![1,1,5,5,5,11]) ![1,0,7,4,3,1] :=
  useNat rel191 nd18 _ (by decide +kernel) (by rw [lowC28]; decide)
theorem lowW381 : Sufficient (asInt ![1,1,5,5,5,15]) ![1,0,7,5,0,0] :=
  useNat rel192 nd65 _ (by decide +kernel) (by rw [lowC153]; decide)
theorem lowW382 : Sufficient (asInt ![1,1,7,7,35,43]) ![1,0,2,1,3,1] :=
  useNat rel193 nd68 _ (by decide +kernel) (by rw [lowC156]; decide)
theorem lowW383 : Sufficient (asInt ![1,1,7,7,37,43]) ![1,0,2,1,3,1] :=
  useNat rel194 nd67 _ (by decide +kernel) (by rw [lowC155]; decide)
theorem lowW384 : Sufficient (asInt ![1,1,7,7,37,45]) ![1,0,2,1,3,1] :=
  useNat rel195 nd68 _ (by decide +kernel) (by rw [lowC156]; decide)
theorem lowW385 : Sufficient (asInt ![1,1,7,7,39,45]) ![1,0,2,1,3,1] :=
  useNat rel196 nd67 _ (by decide +kernel) (by rw [lowC155]; decide)
theorem lowW386 : Sufficient (asInt ![1,1,7,7,43,43]) ![1,0,2,1,7,2] :=
  useNat rel197 nd60 _ (by decide +kernel) (by rw [lowC139]; decide)
theorem lowW387 : Sufficient (asInt ![1,1,7,7,45,45]) ![1,0,2,1,7,2] :=
  useNat rel198 nd60 _ (by decide +kernel) (by rw [lowC139]; decide)
theorem lowW388 : Sufficient (asInt ![1,1,7,7,55,61]) ![1,0,2,1,3,2] :=
  useNat rel199 nd71 _ (by decide +kernel) (by rw [lowC165]; decide)
theorem lowW389 : Sufficient (asInt ![1,1,7,7,35,43]) ![1,0,3,2,2,0] :=
  useNat rel193 nd68 _ (by decide +kernel) (by rw [lowC160]; decide)
theorem lowW390 : Sufficient (asInt ![1,1,7,7,37,43]) ![1,0,3,2,2,0] :=
  useNat rel194 nd67 _ (by decide +kernel) (by rw [lowC159]; decide)
theorem lowW391 : Sufficient (asInt ![1,1,7,7,37,45]) ![1,0,3,2,2,0] :=
  useNat rel195 nd68 _ (by decide +kernel) (by rw [lowC160]; decide)
theorem lowW392 : Sufficient (asInt ![1,1,7,7,39,45]) ![1,0,3,2,2,0] :=
  useNat rel196 nd67 _ (by decide +kernel) (by rw [lowC159]; decide)
theorem lowW393 : Sufficient (asInt ![1,1,7,7,43,43]) ![1,0,3,2,6,1] :=
  useNat rel197 nd60 _ (by decide +kernel) (by rw [lowC144]; decide)
theorem lowW394 : Sufficient (asInt ![1,1,7,7,43,43]) ![1,0,3,2,7,0] :=
  useNat rel197 nd60 _ (by decide +kernel) (by rw [lowC145]; decide)
theorem lowW395 : Sufficient (asInt ![1,1,7,7,45,45]) ![1,0,3,2,6,1] :=
  useNat rel198 nd60 _ (by decide +kernel) (by rw [lowC144]; decide)
theorem lowW396 : Sufficient (asInt ![1,1,7,7,45,45]) ![1,0,3,2,7,0] :=
  useNat rel198 nd60 _ (by decide +kernel) (by rw [lowC145]; decide)
theorem lowW397 : Sufficient (asInt ![1,1,7,7,55,61]) ![1,0,3,2,2,1] :=
  useNat rel199 nd71 _ (by decide +kernel) (by rw [lowC166]; decide)
theorem lowW398 : Sufficient (asInt ![1,1,7,7,55,61]) ![1,0,3,2,3,0] :=
  useNat rel199 nd71 _ (by decide +kernel) (by rw [lowC167]; decide)
theorem lowW399 : Sufficient (asInt ![1,1,7,7,7,13]) ![1,0,6,5,3,1] :=
  useNat rel200 nd17 _ (by decide +kernel) (by rw [lowC25]; decide)
theorem lowW400 : Sufficient (asInt ![1,1,7,7,7,15]) ![1,0,6,5,3,1] :=
  useNat rel201 nd18 _ (by decide +kernel) (by rw [lowC27]; decide)
theorem lowW401 : Sufficient (asInt ![1,1,7,7,7,21]) ![1,0,6,5,1,0] :=
  useNat rel202 nd65 _ (by decide +kernel) (by rw [lowC151]; decide)
theorem lowW402 : Sufficient (asInt ![1,1,7,7,7,13]) ![1,0,7,6,2,0] :=
  useNat rel200 nd17 _ (by decide +kernel) (by rw [lowC26]; decide)
theorem lowW403 : Sufficient (asInt ![1,1,7,7,7,15]) ![1,0,7,4,3,1] :=
  useNat rel201 nd18 _ (by decide +kernel) (by rw [lowC28]; decide)
theorem lowW404 : Sufficient (asInt ![1,1,7,7,7,21]) ![1,0,7,5,0,0] :=
  useNat rel202 nd65 _ (by decide +kernel) (by rw [lowC153]; decide)
theorem lowW405 : Sufficient (asInt ![1,1,9,9,33,43]) ![1,0,2,1,3,1] :=
  useNat rel203 nd68 _ (by decide +kernel) (by rw [lowC156]; decide)
theorem lowW406 : Sufficient (asInt ![1,1,9,9,35,43]) ![1,0,2,1,3,1] :=
  useNat rel204 nd67 _ (by decide +kernel) (by rw [lowC155]; decide)
theorem lowW407 : Sufficient (asInt ![1,1,9,9,43,43]) ![1,0,2,1,7,2] :=
  useNat rel205 nd60 _ (by decide +kernel) (by rw [lowC139]; decide)
theorem lowW408 : Sufficient (asInt ![1,1,9,9,49,59]) ![1,0,2,1,3,2] :=
  useNat rel206 nd69 _ (by decide +kernel) (by rw [lowC157]; decide)
theorem lowW409 : Sufficient (asInt ![1,1,9,9,33,43]) ![1,0,3,2,2,0] :=
  useNat rel203 nd68 _ (by decide +kernel) (by rw [lowC160]; decide)
theorem lowW410 : Sufficient (asInt ![1,1,9,9,35,43]) ![1,0,3,2,2,0] :=
  useNat rel204 nd67 _ (by decide +kernel) (by rw [lowC159]; decide)
theorem lowW411 : Sufficient (asInt ![1,1,9,9,43,43]) ![1,0,3,2,6,1] :=
  useNat rel205 nd60 _ (by decide +kernel) (by rw [lowC144]; decide)
theorem lowW412 : Sufficient (asInt ![1,1,9,9,43,43]) ![1,0,3,2,7,0] :=
  useNat rel205 nd60 _ (by decide +kernel) (by rw [lowC145]; decide)
theorem lowW413 : Sufficient (asInt ![1,1,9,9,49,59]) ![1,0,3,2,2,1] :=
  useNat rel206 nd69 _ (by decide +kernel) (by rw [lowC161]; decide)
theorem lowW414 : Sufficient (asInt ![1,1,9,9,49,59]) ![1,0,3,2,3,0] :=
  useNat rel206 nd69 _ (by decide +kernel) (by rw [lowC162]; decide)
theorem lowW415 : Sufficient (asInt ![1,1,9,9,9,17]) ![1,0,6,5,3,1] :=
  useNat rel207 nd17 _ (by decide +kernel) (by rw [lowC25]; decide)
theorem lowW416 : Sufficient (asInt ![1,1,9,9,9,19]) ![1,0,6,5,3,1] :=
  useNat rel208 nd18 _ (by decide +kernel) (by rw [lowC27]; decide)
theorem lowW417 : Sufficient (asInt ![1,1,9,9,9,27]) ![1,0,6,5,1,0] :=
  useNat rel209 nd65 _ (by decide +kernel) (by rw [lowC151]; decide)
theorem lowW418 : Sufficient (asInt ![1,1,9,9,9,17]) ![1,0,7,6,2,0] :=
  useNat rel207 nd17 _ (by decide +kernel) (by rw [lowC26]; decide)
theorem lowW419 : Sufficient (asInt ![1,1,9,9,9,19]) ![1,0,7,4,3,1] :=
  useNat rel208 nd18 _ (by decide +kernel) (by rw [lowC28]; decide)
theorem lowW420 : Sufficient (asInt ![1,1,9,9,9,27]) ![1,0,7,5,0,0] :=
  useNat rel209 nd65 _ (by decide +kernel) (by rw [lowC153]; decide)
theorem lowW421 : Sufficient (asInt ![1,1,11,11,23,35]) ![1,0,2,1,3,3] :=
  useNat rel210 nd72 _ (by decide +kernel) (by rw [lowC168]; decide)
theorem lowW422 : Sufficient (asInt ![1,1,11,11,27,39]) ![1,0,2,1,3,1] :=
  useNat rel211 nd68 _ (by decide +kernel) (by rw [lowC156]; decide)
theorem lowW423 : Sufficient (asInt ![1,1,11,11,29,39]) ![1,0,2,1,3,1] :=
  useNat rel212 nd67 _ (by decide +kernel) (by rw [lowC155]; decide)
theorem lowW424 : Sufficient (asInt ![1,1,11,11,29,29]) ![1,0,2,1,7,2] :=
  useNat rel213 nd60 _ (by decide +kernel) (by rw [lowC139]; decide)
theorem lowW425 : Sufficient (asInt ![1,1,11,11,31,43]) ![1,0,2,1,3,1] :=
  useNat rel214 nd68 _ (by decide +kernel) (by rw [lowC156]; decide)
theorem lowW426 : Sufficient (asInt ![1,1,11,11,33,43]) ![1,0,2,1,3,1] :=
  useNat rel215 nd67 _ (by decide +kernel) (by rw [lowC155]; decide)
theorem lowW427 : Sufficient (asInt ![1,1,11,11,35,35]) ![1,0,2,1,7,2] :=
  useNat rel216 nd60 _ (by decide +kernel) (by rw [lowC139]; decide)
theorem lowW428 : Sufficient (asInt ![1,1,11,11,39,39]) ![1,0,2,1,7,2] :=
  useNat rel217 nd60 _ (by decide +kernel) (by rw [lowC139]; decide)
theorem lowW429 : Sufficient (asInt ![1,1,11,11,43,43]) ![1,0,2,1,7,2] :=
  useNat rel218 nd60 _ (by decide +kernel) (by rw [lowC139]; decide)
theorem lowW430 : Sufficient (asInt ![1,1,11,11,49,59]) ![1,0,2,1,3,2] :=
  useNat rel219 nd71 _ (by decide +kernel) (by rw [lowC165]; decide)
theorem lowW431 : Sufficient (asInt ![1,1,11,11,55,61]) ![1,0,2,1,3,1] :=
  useNat rel220 nd73 _ (by decide +kernel) (by rw [lowC169]; decide)
theorem lowW432 : Sufficient (asInt ![1,1,11,11,23,35]) ![1,0,3,2,2,2] :=
  useNat rel210 nd72 _ (by decide +kernel) (by rw [lowC170]; decide)
theorem lowW433 : Sufficient (asInt ![1,1,11,11,27,39]) ![1,0,3,2,2,0] :=
  useNat rel211 nd68 _ (by decide +kernel) (by rw [lowC160]; decide)
theorem lowW434 : Sufficient (asInt ![1,1,11,11,29,39]) ![1,0,3,2,2,0] :=
  useNat rel212 nd67 _ (by decide +kernel) (by rw [lowC159]; decide)
theorem lowW435 : Sufficient (asInt ![1,1,11,11,29,29]) ![1,0,3,2,6,1] :=
  useNat rel213 nd60 _ (by decide +kernel) (by rw [lowC144]; decide)
theorem lowW436 : Sufficient (asInt ![1,1,11,11,29,29]) ![1,0,3,2,7,0] :=
  useNat rel213 nd60 _ (by decide +kernel) (by rw [lowC145]; decide)
theorem lowW437 : Sufficient (asInt ![1,1,11,11,31,43]) ![1,0,3,2,2,0] :=
  useNat rel214 nd68 _ (by decide +kernel) (by rw [lowC160]; decide)
theorem lowW438 : Sufficient (asInt ![1,1,11,11,33,43]) ![1,0,3,2,2,0] :=
  useNat rel215 nd67 _ (by decide +kernel) (by rw [lowC159]; decide)
theorem lowW439 : Sufficient (asInt ![1,1,11,11,35,35]) ![1,0,3,2,6,1] :=
  useNat rel216 nd60 _ (by decide +kernel) (by rw [lowC144]; decide)
theorem lowW440 : Sufficient (asInt ![1,1,11,11,35,35]) ![1,0,3,2,7,0] :=
  useNat rel216 nd60 _ (by decide +kernel) (by rw [lowC145]; decide)
theorem lowW441 : Sufficient (asInt ![1,1,11,11,39,39]) ![1,0,3,2,6,1] :=
  useNat rel217 nd60 _ (by decide +kernel) (by rw [lowC144]; decide)
theorem lowW442 : Sufficient (asInt ![1,1,11,11,39,39]) ![1,0,3,2,7,0] :=
  useNat rel217 nd60 _ (by decide +kernel) (by rw [lowC145]; decide)
theorem lowW443 : Sufficient (asInt ![1,1,11,11,43,43]) ![1,0,3,2,6,1] :=
  useNat rel218 nd60 _ (by decide +kernel) (by rw [lowC144]; decide)
theorem lowW444 : Sufficient (asInt ![1,1,11,11,43,43]) ![1,0,3,2,7,0] :=
  useNat rel218 nd60 _ (by decide +kernel) (by rw [lowC145]; decide)
theorem lowW445 : Sufficient (asInt ![1,1,11,11,49,59]) ![1,0,3,2,2,1] :=
  useNat rel219 nd71 _ (by decide +kernel) (by rw [lowC166]; decide)
theorem lowW446 : Sufficient (asInt ![1,1,11,11,49,59]) ![1,0,3,2,3,0] :=
  useNat rel219 nd71 _ (by decide +kernel) (by rw [lowC167]; decide)
theorem lowW447 : Sufficient (asInt ![1,1,11,11,55,61]) ![1,0,3,2,2,0] :=
  useNat rel220 nd73 _ (by decide +kernel) (by rw [lowC171]; decide)
theorem lowW448 : Sufficient (asInt ![1,1,11,11,11,43]) ![1,0,4,3,2,0] :=
  useNat rel27 nd16 _ (by decide +kernel) (by rw [lowC172]; decide)
theorem lowW449 : Sufficient (asInt ![1,1,11,11,11,33]) ![1,0,4,3,2,3] :=
  useNat rel221 nd65 _ (by decide +kernel) (by rw [lowC173]; decide)
theorem lowW450 : Sufficient (asInt ![1,1,11,11,11,33]) ![1,0,5,4,3,0] :=
  useNat rel221 nd65 _ (by decide +kernel) (by rw [lowC174]; decide)
theorem lowW451 : Sufficient (asInt ![1,1,11,11,11,21]) ![1,0,6,5,3,1] :=
  useNat rel222 nd17 _ (by decide +kernel) (by rw [lowC25]; decide)
theorem lowW452 : Sufficient (asInt ![1,1,11,11,11,23]) ![1,0,6,5,3,1] :=
  useNat rel223 nd18 _ (by decide +kernel) (by rw [lowC27]; decide)
theorem lowW453 : Sufficient (asInt ![1,1,11,11,11,33]) ![1,0,6,5,1,0] :=
  useNat rel221 nd65 _ (by decide +kernel) (by rw [lowC151]; decide)
theorem lowW454 : Sufficient (asInt ![1,1,11,11,11,21]) ![1,0,7,6,2,0] :=
  useNat rel222 nd17 _ (by decide +kernel) (by rw [lowC26]; decide)
theorem lowW455 : Sufficient (asInt ![1,1,11,11,11,23]) ![1,0,7,4,3,1] :=
  useNat rel223 nd18 _ (by decide +kernel) (by rw [lowC28]; decide)
theorem lowW456 : Sufficient (asInt ![1,1,11,11,11,33]) ![1,0,7,5,0,0] :=
  useNat rel221 nd65 _ (by decide +kernel) (by rw [lowC153]; decide)
theorem lowW457 : Sufficient (asInt ![1,1,13,43,43,57]) ![1,0,1,4,2,1] :=
  useNat rel224 nd74 _ (by decide +kernel) (by rw [lowC175]; decide)
theorem lowW458 : Sufficient (asInt ![1,1,13,43,43,43]) ![1,0,0,5,4,2] :=
  useNat rel225 nd75 _ (by decide +kernel) (by rw [lowC176]; decide)
theorem lowW459 : Sufficient (asInt ![1,1,13,43,43,43]) ![1,0,0,6,4,1] :=
  useNat rel225 nd75 _ (by decide +kernel) (by rw [lowC177]; decide)
theorem lowW460 : Sufficient (asInt ![1,1,13,43,43,43]) ![1,0,0,7,4,0] :=
  useNat rel225 nd75 _ (by decide +kernel) (by rw [lowC178]; decide)
theorem lowW461 : Sufficient (asInt ![1,1,13,13,23,35]) ![1,0,2,1,3,1] :=
  useNat rel226 nd67 _ (by decide +kernel) (by rw [lowC155]; decide)
theorem lowW462 : Sufficient (asInt ![1,1,13,13,29,43]) ![1,0,2,1,3,1] :=
  useNat rel227 nd68 _ (by decide +kernel) (by rw [lowC156]; decide)
theorem lowW463 : Sufficient (asInt ![1,1,13,13,29,29]) ![1,0,2,1,7,2] :=
  useNat rel228 nd60 _ (by decide +kernel) (by rw [lowC139]; decide)
theorem lowW464 : Sufficient (asInt ![1,1,13,13,31,43]) ![1,0,2,1,3,1] :=
  useNat rel229 nd67 _ (by decide +kernel) (by rw [lowC155]; decide)
theorem lowW465 : Sufficient (asInt ![1,1,13,13,33,47]) ![1,0,2,1,3,1] :=
  useNat rel230 nd68 _ (by decide +kernel) (by rw [lowC156]; decide)
theorem lowW466 : Sufficient (asInt ![1,1,13,13,35,47]) ![1,0,2,1,3,1] :=
  useNat rel231 nd67 _ (by decide +kernel) (by rw [lowC155]; decide)
theorem lowW467 : Sufficient (asInt ![1,1,13,13,43,57]) ![1,0,2,1,3,2] :=
  useNat rel232 nd69 _ (by decide +kernel) (by rw [lowC157]; decide)
theorem lowW468 : Sufficient (asInt ![1,1,13,13,43,57]) ![1,0,2,1,4,1] :=
  useNat rel232 nd69 _ (by decide +kernel) (by rw [lowC179]; decide)
theorem lowW469 : Sufficient (asInt ![1,1,13,13,43,43]) ![1,0,2,1,5,4] :=
  useNat rel233 nd60 _ (by decide +kernel) (by rw [lowC180]; decide)
theorem lowW470 : Sufficient (asInt ![1,1,13,13,43,43]) ![1,0,2,1,6,3] :=
  useNat rel233 nd60 _ (by decide +kernel) (by rw [lowC181]; decide)
theorem lowW471 : Sufficient (asInt ![1,1,13,13,43,43]) ![1,0,2,1,7,2] :=
  useNat rel233 nd60 _ (by decide +kernel) (by rw [lowC139]; decide)
theorem lowW472 : Sufficient (asInt ![1,1,13,13,47,47]) ![1,0,2,1,7,2] :=
  useNat rel234 nd60 _ (by decide +kernel) (by rw [lowC139]; decide)
theorem lowW473 : Sufficient (asInt ![1,1,13,13,55,61]) ![1,0,2,1,3,1] :=
  useNat rel235 nd76 _ (by decide +kernel) (by rw [lowC182]; decide)
theorem lowW474 : Sufficient (asInt ![1,1,13,13,23,35]) ![1,0,3,2,2,0] :=
  useNat rel226 nd67 _ (by decide +kernel) (by rw [lowC159]; decide)
theorem lowW475 : Sufficient (asInt ![1,1,13,13,29,43]) ![1,0,3,2,2,0] :=
  useNat rel227 nd68 _ (by decide +kernel) (by rw [lowC160]; decide)
theorem lowW476 : Sufficient (asInt ![1,1,13,13,29,29]) ![1,0,3,2,6,1] :=
  useNat rel228 nd60 _ (by decide +kernel) (by rw [lowC144]; decide)
theorem lowW477 : Sufficient (asInt ![1,1,13,13,29,29]) ![1,0,3,2,7,0] :=
  useNat rel228 nd60 _ (by decide +kernel) (by rw [lowC145]; decide)
theorem lowW478 : Sufficient (asInt ![1,1,13,13,31,43]) ![1,0,3,2,2,0] :=
  useNat rel229 nd67 _ (by decide +kernel) (by rw [lowC159]; decide)
theorem lowW479 : Sufficient (asInt ![1,1,13,13,33,47]) ![1,0,3,2,2,0] :=
  useNat rel230 nd68 _ (by decide +kernel) (by rw [lowC160]; decide)
theorem lowW480 : Sufficient (asInt ![1,1,13,13,35,47]) ![1,0,3,2,2,0] :=
  useNat rel231 nd67 _ (by decide +kernel) (by rw [lowC159]; decide)
theorem lowW481 : Sufficient (asInt ![1,1,13,13,43,57]) ![1,0,3,2,2,1] :=
  useNat rel232 nd69 _ (by decide +kernel) (by rw [lowC161]; decide)
theorem lowW482 : Sufficient (asInt ![1,1,13,13,43,57]) ![1,0,3,2,3,0] :=
  useNat rel232 nd69 _ (by decide +kernel) (by rw [lowC162]; decide)
theorem lowW483 : Sufficient (asInt ![1,1,13,13,43,43]) ![1,0,3,2,4,3] :=
  useNat rel233 nd60 _ (by decide +kernel) (by rw [lowC183]; decide)
theorem lowW484 : Sufficient (asInt ![1,1,13,13,43,43]) ![1,0,3,2,5,2] :=
  useNat rel233 nd60 _ (by decide +kernel) (by rw [lowC184]; decide)
theorem lowW485 : Sufficient (asInt ![1,1,13,13,43,43]) ![1,0,3,2,6,1] :=
  useNat rel233 nd60 _ (by decide +kernel) (by rw [lowC144]; decide)
theorem lowW486 : Sufficient (asInt ![1,1,13,13,43,43]) ![1,0,3,2,7,0] :=
  useNat rel233 nd60 _ (by decide +kernel) (by rw [lowC145]; decide)
theorem lowW487 : Sufficient (asInt ![1,1,13,13,47,47]) ![1,0,3,2,6,1] :=
  useNat rel234 nd60 _ (by decide +kernel) (by rw [lowC144]; decide)
theorem lowW488 : Sufficient (asInt ![1,1,13,13,47,47]) ![1,0,3,2,7,0] :=
  useNat rel234 nd60 _ (by decide +kernel) (by rw [lowC145]; decide)
theorem lowW489 : Sufficient (asInt ![1,1,13,13,55,61]) ![1,0,3,2,2,0] :=
  useNat rel235 nd76 _ (by decide +kernel) (by rw [lowC185]; decide)
theorem lowW490 : Sufficient (asInt ![1,1,13,13,13,25]) ![1,0,6,5,3,1] :=
  useNat rel236 nd17 _ (by decide +kernel) (by rw [lowC25]; decide)
theorem lowW491 : Sufficient (asInt ![1,1,13,13,13,27]) ![1,0,6,5,3,1] :=
  useNat rel237 nd18 _ (by decide +kernel) (by rw [lowC27]; decide)
theorem lowW492 : Sufficient (asInt ![1,1,13,13,13,39]) ![1,0,6,5,1,0] :=
  useNat rel238 nd65 _ (by decide +kernel) (by rw [lowC151]; decide)
theorem lowW493 : Sufficient (asInt ![1,1,13,13,13,25]) ![1,0,7,6,2,0] :=
  useNat rel236 nd17 _ (by decide +kernel) (by rw [lowC26]; decide)
theorem lowW494 : Sufficient (asInt ![1,1,13,13,13,27]) ![1,0,7,4,3,1] :=
  useNat rel237 nd18 _ (by decide +kernel) (by rw [lowC28]; decide)
theorem lowW495 : Sufficient (asInt ![1,1,13,13,13,39]) ![1,0,7,5,0,0] :=
  useNat rel238 nd65 _ (by decide +kernel) (by rw [lowC153]; decide)
theorem lowW496 : Sufficient (asInt ![1,1,15,43,43,57]) ![1,0,1,4,3,2] :=
  useNat rel239 nd77 _ (by decide +kernel) (by rw [lowC186]; decide)
theorem lowW497 : Sufficient (asInt ![1,1,15,43,43,43]) ![1,0,0,5,4,2] :=
  useNat rel240 nd75 _ (by decide +kernel) (by rw [lowC176]; decide)
theorem lowW498 : Sufficient (asInt ![1,1,15,43,43,43]) ![1,0,0,6,4,1] :=
  useNat rel240 nd75 _ (by decide +kernel) (by rw [lowC177]; decide)
theorem lowW499 : Sufficient (asInt ![1,1,15,43,43,43]) ![1,0,0,7,4,0] :=
  useNat rel240 nd75 _ (by decide +kernel) (by rw [lowC178]; decide)
theorem lowW500 : Sufficient (asInt ![1,1,15,15,27,43]) ![1,0,2,1,3,1] :=
  useNat rel241 nd68 _ (by decide +kernel) (by rw [lowC156]; decide)
theorem lowW501 : Sufficient (asInt ![1,1,15,15,29,43]) ![1,0,2,1,3,3] :=
  useNat rel242 nd78 _ (by decide +kernel) (by rw [lowC187]; decide)
theorem lowW502 : Sufficient (asInt ![1,1,15,15,29,57]) ![1,0,2,1,3,0] :=
  useNat rel243 nd79 _ (by decide +kernel) (by rw [lowC188]; decide)
theorem lowW503 : Sufficient (asInt ![1,1,15,15,43,57]) ![1,0,2,1,3,2] :=
  useNat rel244 nd71 _ (by decide +kernel) (by rw [lowC165]; decide)
theorem lowW504 : Sufficient (asInt ![1,1,15,15,43,57]) ![1,0,2,1,4,1] :=
  useNat rel244 nd71 _ (by decide +kernel) (by rw [lowC189]; decide)
theorem lowW505 : Sufficient (asInt ![1,1,15,15,43,43]) ![1,0,2,1,5,4] :=
  useNat rel245 nd60 _ (by decide +kernel) (by rw [lowC180]; decide)
theorem lowW506 : Sufficient (asInt ![1,1,15,15,43,43]) ![1,0,2,1,6,3] :=
  useNat rel245 nd60 _ (by decide +kernel) (by rw [lowC181]; decide)
theorem lowW507 : Sufficient (asInt ![1,1,15,15,43,43]) ![1,0,2,1,7,2] :=
  useNat rel245 nd60 _ (by decide +kernel) (by rw [lowC139]; decide)
theorem lowW508 : Sufficient (asInt ![1,1,15,15,27,43]) ![1,0,3,2,2,0] :=
  useNat rel241 nd68 _ (by decide +kernel) (by rw [lowC160]; decide)
theorem lowW509 : Sufficient (asInt ![1,1,15,15,29,43]) ![1,0,3,2,2,2] :=
  useNat rel242 nd78 _ (by decide +kernel) (by rw [lowC190]; decide)
theorem lowW510 : Sufficient (asInt ![1,1,15,15,29,57]) ![1,0,3,2,1,0] :=
  useNat rel243 nd79 _ (by decide +kernel) (by rw [lowC191]; decide)
theorem lowW511 : Sufficient (asInt ![1,1,15,15,43,57]) ![1,0,3,2,2,1] :=
  useNat rel244 nd71 _ (by decide +kernel) (by rw [lowC166]; decide)
theorem lowW512 : Sufficient (asInt ![1,1,15,15,43,57]) ![1,0,3,2,3,0] :=
  useNat rel244 nd71 _ (by decide +kernel) (by rw [lowC167]; decide)
theorem lowW513 : Sufficient (asInt ![1,1,15,15,43,43]) ![1,0,3,2,4,3] :=
  useNat rel245 nd60 _ (by decide +kernel) (by rw [lowC183]; decide)
theorem lowW514 : Sufficient (asInt ![1,1,15,15,43,43]) ![1,0,3,2,5,2] :=
  useNat rel245 nd60 _ (by decide +kernel) (by rw [lowC184]; decide)
theorem lowW515 : Sufficient (asInt ![1,1,15,15,43,43]) ![1,0,3,2,6,1] :=
  useNat rel245 nd60 _ (by decide +kernel) (by rw [lowC144]; decide)
theorem lowW516 : Sufficient (asInt ![1,1,15,15,43,43]) ![1,0,3,2,7,0] :=
  useNat rel245 nd60 _ (by decide +kernel) (by rw [lowC145]; decide)
theorem lowW517 : Sufficient (asInt ![1,1,15,15,15,29]) ![1,0,6,5,3,1] :=
  useNat rel246 nd17 _ (by decide +kernel) (by rw [lowC25]; decide)
theorem lowW518 : Sufficient (asInt ![1,1,15,15,15,31]) ![1,0,6,5,3,1] :=
  useNat rel247 nd18 _ (by decide +kernel) (by rw [lowC27]; decide)
theorem lowW519 : Sufficient (asInt ![1,1,15,15,15,45]) ![1,0,6,5,1,0] :=
  useNat rel248 nd65 _ (by decide +kernel) (by rw [lowC151]; decide)
theorem lowW520 : Sufficient (asInt ![1,1,15,15,15,29]) ![1,0,7,6,2,0] :=
  useNat rel246 nd17 _ (by decide +kernel) (by rw [lowC26]; decide)
theorem lowW521 : Sufficient (asInt ![1,1,15,15,15,31]) ![1,0,7,4,3,1] :=
  useNat rel247 nd18 _ (by decide +kernel) (by rw [lowC28]; decide)
theorem lowW522 : Sufficient (asInt ![1,1,15,15,15,45]) ![1,0,7,5,0,0] :=
  useNat rel248 nd65 _ (by decide +kernel) (by rw [lowC153]; decide)
theorem lowW523 : Sufficient (asInt ![1,1,17,17,19,37]) ![1,0,2,1,3,3] :=
  useNat rel249 nd80 _ (by decide +kernel) (by rw [lowC192]; decide)
theorem lowW524 : Sufficient (asInt ![1,1,17,17,21,37]) ![1,0,2,1,3,1] :=
  useNat rel250 nd67 _ (by decide +kernel) (by rw [lowC155]; decide)
theorem lowW525 : Sufficient (asInt ![1,1,17,17,25,43]) ![1,0,2,1,3,1] :=
  useNat rel251 nd68 _ (by decide +kernel) (by rw [lowC156]; decide)
theorem lowW526 : Sufficient (asInt ![1,1,17,17,27,43]) ![1,0,2,1,3,1] :=
  useNat rel252 nd67 _ (by decide +kernel) (by rw [lowC155]; decide)
theorem lowW527 : Sufficient (asInt ![1,1,17,17,37,55]) ![1,0,2,1,3,2] :=
  useNat rel253 nd69 _ (by decide +kernel) (by rw [lowC157]; decide)
theorem lowW528 : Sufficient (asInt ![1,1,17,17,37,55]) ![1,0,2,1,4,1] :=
  useNat rel253 nd69 _ (by decide +kernel) (by rw [lowC179]; decide)
theorem lowW529 : Sufficient (asInt ![1,1,17,17,37,37]) ![1,0,2,1,5,4] :=
  useNat rel254 nd60 _ (by decide +kernel) (by rw [lowC180]; decide)
theorem lowW530 : Sufficient (asInt ![1,1,17,17,37,37]) ![1,0,2,1,6,3] :=
  useNat rel254 nd60 _ (by decide +kernel) (by rw [lowC181]; decide)
theorem lowW531 : Sufficient (asInt ![1,1,17,17,37,37]) ![1,0,2,1,7,2] :=
  useNat rel254 nd60 _ (by decide +kernel) (by rw [lowC139]; decide)
theorem lowW532 : Sufficient (asInt ![1,1,17,17,43,43]) ![1,0,2,1,7,2] :=
  useNat rel255 nd60 _ (by decide +kernel) (by rw [lowC139]; decide)
theorem lowW533 : Sufficient (asInt ![1,1,17,17,19,37]) ![1,0,3,2,2,2] :=
  useNat rel249 nd80 _ (by decide +kernel) (by rw [lowC193]; decide)
theorem lowW534 : Sufficient (asInt ![1,1,17,17,19,37]) ![1,0,3,2,3,1] :=
  useNat rel249 nd80 _ (by decide +kernel) (by rw [lowC194]; decide)
theorem lowW535 : Sufficient (asInt ![1,1,17,17,21,37]) ![1,0,3,2,2,0] :=
  useNat rel250 nd67 _ (by decide +kernel) (by rw [lowC159]; decide)
theorem lowW536 : Sufficient (asInt ![1,1,17,17,25,43]) ![1,0,3,2,2,0] :=
  useNat rel251 nd68 _ (by decide +kernel) (by rw [lowC160]; decide)
theorem lowW537 : Sufficient (asInt ![1,1,17,17,27,43]) ![1,0,3,2,2,0] :=
  useNat rel252 nd67 _ (by decide +kernel) (by rw [lowC159]; decide)
theorem lowW538 : Sufficient (asInt ![1,1,17,17,37,55]) ![1,0,3,2,2,1] :=
  useNat rel253 nd69 _ (by decide +kernel) (by rw [lowC161]; decide)
theorem lowW539 : Sufficient (asInt ![1,1,17,17,37,55]) ![1,0,3,2,3,0] :=
  useNat rel253 nd69 _ (by decide +kernel) (by rw [lowC162]; decide)
theorem lowW540 : Sufficient (asInt ![1,1,17,17,37,37]) ![1,0,3,2,4,3] :=
  useNat rel254 nd60 _ (by decide +kernel) (by rw [lowC183]; decide)
theorem lowW541 : Sufficient (asInt ![1,1,17,17,37,37]) ![1,0,3,2,5,2] :=
  useNat rel254 nd60 _ (by decide +kernel) (by rw [lowC184]; decide)
theorem lowW542 : Sufficient (asInt ![1,1,17,17,37,37]) ![1,0,3,2,6,1] :=
  useNat rel254 nd60 _ (by decide +kernel) (by rw [lowC144]; decide)
theorem lowW543 : Sufficient (asInt ![1,1,17,17,37,37]) ![1,0,3,2,7,0] :=
  useNat rel254 nd60 _ (by decide +kernel) (by rw [lowC145]; decide)
theorem lowW544 : Sufficient (asInt ![1,1,17,17,43,43]) ![1,0,3,2,6,1] :=
  useNat rel255 nd60 _ (by decide +kernel) (by rw [lowC144]; decide)
theorem lowW545 : Sufficient (asInt ![1,1,17,17,43,43]) ![1,0,3,2,7,0] :=
  useNat rel255 nd60 _ (by decide +kernel) (by rw [lowC145]; decide)
theorem lowW546 : Sufficient (asInt ![1,1,17,17,17,33]) ![1,0,6,5,3,1] :=
  useNat rel256 nd17 _ (by decide +kernel) (by rw [lowC25]; decide)
theorem lowW547 : Sufficient (asInt ![1,1,17,17,17,35]) ![1,0,6,5,3,1] :=
  useNat rel257 nd18 _ (by decide +kernel) (by rw [lowC27]; decide)
theorem lowW548 : Sufficient (asInt ![1,1,17,17,17,51]) ![1,0,6,5,1,0] :=
  useNat rel258 nd65 _ (by decide +kernel) (by rw [lowC151]; decide)
theorem lowW549 : Sufficient (asInt ![1,1,17,17,17,33]) ![1,0,7,6,2,0] :=
  useNat rel256 nd17 _ (by decide +kernel) (by rw [lowC26]; decide)
theorem lowW550 : Sufficient (asInt ![1,1,17,17,17,35]) ![1,0,7,4,3,1] :=
  useNat rel257 nd18 _ (by decide +kernel) (by rw [lowC28]; decide)
theorem lowW551 : Sufficient (asInt ![1,1,17,17,17,51]) ![1,0,7,5,0,0] :=
  useNat rel258 nd65 _ (by decide +kernel) (by rw [lowC153]; decide)
theorem lowW552 : Sufficient (asInt ![1,1,19,37,37,37]) ![1,0,1,4,3,2] :=
  useNat rel259 nd81 _ (by decide +kernel) (by rw [lowC195]; decide)
theorem lowW553 : Sufficient (asInt ![1,1,19,37,37,37]) ![1,0,1,5,3,1] :=
  useNat rel259 nd81 _ (by decide +kernel) (by rw [lowC196]; decide)
theorem lowW554 : Sufficient (asInt ![1,1,19,37,37,37]) ![1,0,1,6,3,0] :=
  useNat rel259 nd81 _ (by decide +kernel) (by rw [lowC197]; decide)
theorem lowW555 : Sufficient (asInt ![1,1,19,49,49,59]) ![1,0,1,4,1,1] :=
  useNat rel260 nd82 _ (by decide +kernel) (by rw [lowC198]; decide)
theorem lowW556 : Sufficient (asInt ![1,1,19,49,49,49]) ![1,0,1,5,4,2] :=
  useNat rel261 nd83 _ (by decide +kernel) (by rw [lowC199]; decide)
theorem lowW557 : Sufficient (asInt ![1,1,19,49,49,49]) ![1,0,1,6,5,0] :=
  useNat rel261 nd83 _ (by decide +kernel) (by rw [lowC200]; decide)
theorem lowW558 : Sufficient (asInt ![1,1,19,49,49,49]) ![1,0,1,7,4,0] :=
  useNat rel261 nd83 _ (by decide +kernel) (by rw [lowC201]; decide)
theorem lowW559 : Sufficient (asInt ![1,1,19,19,23,43]) ![1,0,2,1,3,1] :=
  useNat rel262 nd68 _ (by decide +kernel) (by rw [lowC156]; decide)
theorem lowW560 : Sufficient (asInt ![1,1,19,19,25,43]) ![1,0,2,1,3,1] :=
  useNat rel263 nd67 _ (by decide +kernel) (by rw [lowC155]; decide)
theorem lowW561 : Sufficient (asInt ![1,1,19,19,27,27]) ![1,0,2,1,7,2] :=
  useNat rel264 nd60 _ (by decide +kernel) (by rw [lowC139]; decide)
theorem lowW562 : Sufficient (asInt ![1,1,19,19,29,49]) ![1,0,2,1,3,1] :=
  useNat rel265 nd68 _ (by decide +kernel) (by rw [lowC156]; decide)
theorem lowW563 : Sufficient (asInt ![1,1,19,19,31,49]) ![1,0,2,1,3,1] :=
  useNat rel266 nd67 _ (by decide +kernel) (by rw [lowC155]; decide)
theorem lowW564 : Sufficient (asInt ![1,1,19,19,37,55]) ![1,0,2,1,3,4] :=
  useNat rel267 nd84 _ (by decide +kernel) (by rw [lowC202]; decide)
theorem lowW565 : Sufficient (asInt ![1,1,19,19,37,55]) ![1,0,2,1,4,3] :=
  useNat rel267 nd84 _ (by decide +kernel) (by rw [lowC203]; decide)
theorem lowW566 : Sufficient (asInt ![1,1,19,19,37,55]) ![1,0,2,1,5,2] :=
  useNat rel267 nd84 _ (by decide +kernel) (by rw [lowC204]; decide)
theorem lowW567 : Sufficient (asInt ![1,1,19,19,37,55]) ![1,0,2,1,6,1] :=
  useNat rel267 nd84 _ (by decide +kernel) (by rw [lowC205]; decide)
theorem lowW568 : Sufficient (asInt ![1,1,19,19,37,37]) ![1,0,2,1,7,6] :=
  useNat rel268 nd85 _ (by decide +kernel) (by rw [lowC206]; decide)
theorem lowW569 : Sufficient (asInt ![1,1,19,19,43,43]) ![1,0,2,1,7,2] :=
  useNat rel269 nd60 _ (by decide +kernel) (by rw [lowC139]; decide)
theorem lowW570 : Sufficient (asInt ![1,1,19,19,49,59]) ![1,0,2,1,3,1] :=
  useNat rel270 nd73 _ (by decide +kernel) (by rw [lowC169]; decide)
theorem lowW571 : Sufficient (asInt ![1,1,19,19,49,59]) ![1,0,2,1,4,0] :=
  useNat rel270 nd73 _ (by decide +kernel) (by rw [lowC207]; decide)
theorem lowW572 : Sufficient (asInt ![1,1,19,19,49,49]) ![1,0,2,1,5,4] :=
  useNat rel271 nd60 _ (by decide +kernel) (by rw [lowC180]; decide)
theorem lowW573 : Sufficient (asInt ![1,1,19,19,49,49]) ![1,0,2,1,6,3] :=
  useNat rel271 nd60 _ (by decide +kernel) (by rw [lowC181]; decide)
theorem lowW574 : Sufficient (asInt ![1,1,19,19,49,49]) ![1,0,2,1,7,2] :=
  useNat rel271 nd60 _ (by decide +kernel) (by rw [lowC139]; decide)
theorem lowW575 : Sufficient (asInt ![1,1,19,19,23,43]) ![1,0,3,2,2,0] :=
  useNat rel262 nd68 _ (by decide +kernel) (by rw [lowC160]; decide)
theorem lowW576 : Sufficient (asInt ![1,1,19,19,25,43]) ![1,0,3,2,2,0] :=
  useNat rel263 nd67 _ (by decide +kernel) (by rw [lowC159]; decide)
theorem lowW577 : Sufficient (asInt ![1,1,19,19,27,27]) ![1,0,3,2,6,1] :=
  useNat rel264 nd60 _ (by decide +kernel) (by rw [lowC144]; decide)
theorem lowW578 : Sufficient (asInt ![1,1,19,19,27,27]) ![1,0,3,2,7,0] :=
  useNat rel264 nd60 _ (by decide +kernel) (by rw [lowC145]; decide)
theorem lowW579 : Sufficient (asInt ![1,1,19,19,29,49]) ![1,0,3,2,2,0] :=
  useNat rel265 nd68 _ (by decide +kernel) (by rw [lowC160]; decide)
theorem lowW580 : Sufficient (asInt ![1,1,19,19,31,49]) ![1,0,3,2,2,0] :=
  useNat rel266 nd67 _ (by decide +kernel) (by rw [lowC159]; decide)
theorem lowW581 : Sufficient (asInt ![1,1,19,19,37,55]) ![1,0,3,2,2,3] :=
  useNat rel267 nd84 _ (by decide +kernel) (by rw [lowC208]; decide)
theorem lowW582 : Sufficient (asInt ![1,1,19,19,37,55]) ![1,0,3,2,3,2] :=
  useNat rel267 nd84 _ (by decide +kernel) (by rw [lowC209]; decide)
theorem lowW583 : Sufficient (asInt ![1,1,19,19,37,55]) ![1,0,3,2,4,1] :=
  useNat rel267 nd84 _ (by decide +kernel) (by rw [lowC210]; decide)
theorem lowW584 : Sufficient (asInt ![1,1,19,19,37,55]) ![1,0,3,2,5,0] :=
  useNat rel267 nd84 _ (by decide +kernel) (by rw [lowC211]; decide)
theorem lowW585 : Sufficient (asInt ![1,1,19,19,37,37]) ![1,0,3,2,6,5] :=
  useNat rel268 nd85 _ (by decide +kernel) (by rw [lowC212]; decide)
theorem lowW586 : Sufficient (asInt ![1,1,19,19,37,37]) ![1,0,3,2,7,4] :=
  useNat rel268 nd85 _ (by decide +kernel) (by rw [lowC213]; decide)
theorem lowW587 : Sufficient (asInt ![1,1,19,19,43,43]) ![1,0,3,2,6,1] :=
  useNat rel269 nd60 _ (by decide +kernel) (by rw [lowC144]; decide)
theorem lowW588 : Sufficient (asInt ![1,1,19,19,43,43]) ![1,0,3,2,7,0] :=
  useNat rel269 nd60 _ (by decide +kernel) (by rw [lowC145]; decide)
theorem lowW589 : Sufficient (asInt ![1,1,19,19,49,59]) ![1,0,3,2,2,0] :=
  useNat rel270 nd73 _ (by decide +kernel) (by rw [lowC171]; decide)
theorem lowW590 : Sufficient (asInt ![1,1,19,19,49,49]) ![1,0,3,2,4,3] :=
  useNat rel271 nd60 _ (by decide +kernel) (by rw [lowC183]; decide)
theorem lowW591 : Sufficient (asInt ![1,1,19,19,49,49]) ![1,0,3,2,5,2] :=
  useNat rel271 nd60 _ (by decide +kernel) (by rw [lowC184]; decide)
theorem lowW592 : Sufficient (asInt ![1,1,19,19,49,49]) ![1,0,3,2,6,1] :=
  useNat rel271 nd60 _ (by decide +kernel) (by rw [lowC144]; decide)
theorem lowW593 : Sufficient (asInt ![1,1,19,19,49,49]) ![1,0,3,2,7,0] :=
  useNat rel271 nd60 _ (by decide +kernel) (by rw [lowC145]; decide)
theorem lowW594 : Sufficient (asInt ![1,1,19,19,19,39]) ![1,0,6,5,3,1] :=
  useNat rel272 nd18 _ (by decide +kernel) (by rw [lowC27]; decide)
theorem lowW595 : Sufficient (asInt ![1,1,19,19,19,51]) ![1,0,6,3,0,0] :=
  useNat rel273 nd16 _ (by decide +kernel) (by rw [lowC24]; decide)
theorem lowW596 : Sufficient (asInt ![1,1,19,19,19,53]) ![1,0,6,3,0,0] :=
  useNat rel274 nd16 _ (by decide +kernel) (by rw [lowC24]; decide)
theorem lowW597 : Sufficient (asInt ![1,1,19,19,19,39]) ![1,0,7,4,3,1] :=
  useNat rel272 nd18 _ (by decide +kernel) (by rw [lowC28]; decide)
theorem lowW598 : Sufficient (asInt ![1,1,21,21,23,43]) ![1,0,2,1,3,5] :=
  useNat rel275 nd86 _ (by decide +kernel) (by rw [lowC214]; decide)
theorem lowW599 : Sufficient (asInt ![1,1,21,21,27,27]) ![1,0,2,1,7,2] :=
  useNat rel276 nd60 _ (by decide +kernel) (by rw [lowC139]; decide)
theorem lowW600 : Sufficient (asInt ![1,1,21,21,31,53]) ![1,0,2,1,3,2] :=
  useNat rel277 nd69 _ (by decide +kernel) (by rw [lowC157]; decide)
theorem lowW601 : Sufficient (asInt ![1,1,21,43,43,43]) ![1,0,0,7,4,0] :=
  useNat rel278 nd75 _ (by decide +kernel) (by rw [lowC178]; decide)
theorem lowW602 : Sufficient (asInt ![1,1,21,21,49,59]) ![1,0,2,1,3,1] :=
  useNat rel279 nd76 _ (by decide +kernel) (by rw [lowC182]; decide)
theorem lowW603 : Sufficient (asInt ![1,1,21,21,23,43]) ![1,0,3,2,2,4] :=
  useNat rel275 nd86 _ (by decide +kernel) (by rw [lowC215]; decide)
theorem lowW604 : Sufficient (asInt ![1,1,21,21,23,43]) ![1,0,3,2,3,3] :=
  useNat rel275 nd86 _ (by decide +kernel) (by rw [lowC216]; decide)
theorem lowW605 : Sufficient (asInt ![1,1,21,21,27,27]) ![1,0,3,2,6,1] :=
  useNat rel276 nd60 _ (by decide +kernel) (by rw [lowC144]; decide)
theorem lowW606 : Sufficient (asInt ![1,1,21,21,27,27]) ![1,0,3,2,7,0] :=
  useNat rel276 nd60 _ (by decide +kernel) (by rw [lowC145]; decide)
theorem lowW607 : Sufficient (asInt ![1,1,21,21,31,53]) ![1,0,3,2,2,1] :=
  useNat rel277 nd69 _ (by decide +kernel) (by rw [lowC161]; decide)
theorem lowW608 : Sufficient (asInt ![1,1,21,21,31,53]) ![1,0,3,2,3,0] :=
  useNat rel277 nd69 _ (by decide +kernel) (by rw [lowC162]; decide)
theorem lowW609 : Sufficient (asInt ![1,1,21,43,43,43]) ![1,0,0,6,4,1] :=
  useNat rel278 nd75 _ (by decide +kernel) (by rw [lowC177]; decide)
theorem lowW610 : Sufficient (asInt ![1,1,21,21,43,63]) ![1,0,3,1,7,2] :=
  useNat rel280 nd87 _ (by decide +kernel) (by rw [lowC217]; decide)
theorem lowW611 : Sufficient (asInt ![1,1,21,21,49,59]) ![1,0,3,2,2,0] :=
  useNat rel279 nd76 _ (by decide +kernel) (by rw [lowC185]; decide)
theorem lowW612 : Sufficient (asInt ![1,1,21,21,43,63]) ![1,0,4,3,4,2] :=
  useNat rel280 nd87 _ (by decide +kernel) (by rw [lowC218]; decide)
theorem lowW613 : Sufficient (asInt ![1,1,21,21,21,43]) ![1,0,4,3,2,6] :=
  useNat rel29 nd18 _ (by decide +kernel) (by rw [lowC219]; decide)
theorem lowW614 : Sufficient (asInt ![1,1,21,21,21,43]) ![1,0,5,4,3,3] :=
  useNat rel29 nd18 _ (by decide +kernel) (by rw [lowC220]; decide)
theorem lowW615 : Sufficient (asInt ![1,1,21,21,21,41]) ![1,0,6,5,3,1] :=
  useNat rel281 nd17 _ (by decide +kernel) (by rw [lowC25]; decide)
theorem lowW616 : Sufficient (asInt ![1,1,21,21,21,45]) ![1,0,6,3,0,0] :=
  useNat rel282 nd16 _ (by decide +kernel) (by rw [lowC24]; decide)
theorem lowW617 : Sufficient (asInt ![1,1,21,21,21,41]) ![1,0,7,6,2,0] :=
  useNat rel281 nd17 _ (by decide +kernel) (by rw [lowC26]; decide)
theorem lowW618 : Sufficient (asInt ![1,1,23,23,31,53]) ![1,0,2,1,3,2] :=
  useNat rel283 nd71 _ (by decide +kernel) (by rw [lowC165]; decide)
theorem lowW619 : Sufficient (asInt ![1,1,23,23,35,35]) ![1,0,2,1,7,2] :=
  useNat rel284 nd60 _ (by decide +kernel) (by rw [lowC139]; decide)
theorem lowW620 : Sufficient (asInt ![1,1,23,23,43,43]) ![1,0,2,1,7,2] :=
  useNat rel285 nd60 _ (by decide +kernel) (by rw [lowC139]; decide)
theorem lowW621 : Sufficient (asInt ![1,1,23,23,31,53]) ![1,0,3,2,2,1] :=
  useNat rel283 nd71 _ (by decide +kernel) (by rw [lowC166]; decide)
theorem lowW622 : Sufficient (asInt ![1,1,23,23,31,53]) ![1,0,3,2,3,0] :=
  useNat rel283 nd71 _ (by decide +kernel) (by rw [lowC167]; decide)
theorem lowW623 : Sufficient (asInt ![1,1,23,23,35,35]) ![1,0,3,2,6,1] :=
  useNat rel284 nd60 _ (by decide +kernel) (by rw [lowC144]; decide)
theorem lowW624 : Sufficient (asInt ![1,1,23,23,35,35]) ![1,0,3,2,7,0] :=
  useNat rel284 nd60 _ (by decide +kernel) (by rw [lowC145]; decide)
theorem lowW625 : Sufficient (asInt ![1,1,23,23,43,43]) ![1,0,3,2,6,1] :=
  useNat rel285 nd60 _ (by decide +kernel) (by rw [lowC144]; decide)
theorem lowW626 : Sufficient (asInt ![1,1,23,23,43,43]) ![1,0,3,2,7,0] :=
  useNat rel285 nd60 _ (by decide +kernel) (by rw [lowC145]; decide)
theorem lowW627 : Sufficient (asInt ![1,1,23,23,23,35]) ![1,0,4,3,2,0] :=
  useNat rel30 nd16 _ (by decide +kernel) (by rw [lowC172]; decide)
theorem lowW628 : Sufficient (asInt ![1,1,23,23,23,35]) ![1,0,5,3,1,0] :=
  useNat rel30 nd16 _ (by decide +kernel) (by rw [lowC221]; decide)
theorem lowW629 : Sufficient (asInt ![1,1,23,23,23,37]) ![1,0,6,3,0,0] :=
  useNat rel286 nd16 _ (by decide +kernel) (by rw [lowC24]; decide)
theorem lowW630 : Sufficient (asInt ![1,1,23,23,23,45]) ![1,0,6,5,3,1] :=
  useNat rel287 nd17 _ (by decide +kernel) (by rw [lowC25]; decide)
theorem lowW631 : Sufficient (asInt ![1,1,23,23,23,47]) ![1,0,6,5,3,1] :=
  useNat rel288 nd18 _ (by decide +kernel) (by rw [lowC27]; decide)
theorem lowW632 : Sufficient (asInt ![1,1,23,23,23,45]) ![1,0,7,6,2,0] :=
  useNat rel287 nd17 _ (by decide +kernel) (by rw [lowC26]; decide)
theorem lowW633 : Sufficient (asInt ![1,1,23,23,23,47]) ![1,0,7,4,3,1] :=
  useNat rel288 nd18 _ (by decide +kernel) (by rw [lowC28]; decide)
theorem lowW634 : Sufficient (asInt ![1,1,25,27,27,51]) ![1,0,2,3,2,3] :=
  useNat rel289 nd88 _ (by decide +kernel) (by rw [lowC222]; decide)
theorem lowW635 : Sufficient (asInt ![1,1,25,25,43,43]) ![1,0,2,1,7,2] :=
  useNat rel290 nd60 _ (by decide +kernel) (by rw [lowC139]; decide)
theorem lowW636 : Sufficient (asInt ![1,1,25,25,51,53]) ![1,0,2,1,7,2] :=
  useNat rel291 nd89 _ (by decide +kernel) (by rw [lowC223]; decide)
theorem lowW637 : Sufficient (asInt ![1,1,25,25,27,51]) ![1,0,3,2,2,7] :=
  useNat rel292 nd90 _ (by decide +kernel) (by rw [lowC224]; decide)
theorem lowW638 : Sufficient (asInt ![1,1,25,25,27,51]) ![1,0,3,2,3,6] :=
  useNat rel292 nd90 _ (by decide +kernel) (by rw [lowC225]; decide)
theorem lowW639 : Sufficient (asInt ![1,1,25,25,43,43]) ![1,0,3,2,6,1] :=
  useNat rel290 nd60 _ (by decide +kernel) (by rw [lowC144]; decide)
theorem lowW640 : Sufficient (asInt ![1,1,25,25,43,43]) ![1,0,3,2,7,0] :=
  useNat rel290 nd60 _ (by decide +kernel) (by rw [lowC145]; decide)
theorem lowW641 : Sufficient (asInt ![1,1,25,25,51,53]) ![1,0,3,2,6,1] :=
  useNat rel291 nd89 _ (by decide +kernel) (by rw [lowC226]; decide)
theorem lowW642 : Sufficient (asInt ![1,1,25,25,51,53]) ![1,0,3,2,7,0] :=
  useNat rel291 nd89 _ (by decide +kernel) (by rw [lowC227]; decide)
theorem lowW643 : Sufficient (asInt ![1,1,25,25,27,51]) ![1,0,4,3,1,6] :=
  useNat rel292 nd90 _ (by decide +kernel) (by rw [lowC228]; decide)
theorem lowW644 : Sufficient (asInt ![1,1,25,25,27,51]) ![1,0,4,3,3,4] :=
  useNat rel292 nd90 _ (by decide +kernel) (by rw [lowC229]; decide)
theorem lowW645 : Sufficient (asInt ![1,1,25,25,25,53]) ![1,0,4,3,2,3] :=
  useNat rel293 nd91 _ (by decide +kernel) (by rw [lowC230]; decide)
theorem lowW646 : Sufficient (asInt ![1,1,25,25,51,53]) ![1,0,4,3,5,0] :=
  useNat rel291 nd89 _ (by decide +kernel) (by rw [lowC231]; decide)
theorem lowW647 : Sufficient (asInt ![1,1,25,25,25,27]) ![1,0,5,4,3,3] :=
  useNat rel294 nd92 _ (by decide +kernel) (by rw [lowC232]; decide)
theorem lowW648 : Sufficient (asInt ![1,1,25,25,25,27]) ![1,0,6,5,3,1] :=
  useNat rel294 nd92 _ (by decide +kernel) (by rw [lowC233]; decide)
theorem lowW649 : Sufficient (asInt ![1,1,25,25,25,29]) ![1,0,6,3,0,0] :=
  useNat rel295 nd16 _ (by decide +kernel) (by rw [lowC24]; decide)
theorem lowW650 : Sufficient (asInt ![1,1,25,25,25,49]) ![1,0,6,5,3,1] :=
  useNat rel296 nd17 _ (by decide +kernel) (by rw [lowC25]; decide)
theorem lowW651 : Sufficient (asInt ![1,1,25,25,25,27]) ![1,0,7,6,2,0] :=
  useNat rel294 nd92 _ (by decide +kernel) (by rw [lowC234]; decide)
theorem lowW652 : Sufficient (asInt ![1,1,25,25,25,49]) ![1,0,7,6,2,0] :=
  useNat rel296 nd17 _ (by decide +kernel) (by rw [lowC26]; decide)
theorem lowW653 : Sufficient (asInt ![1,1,27,27,43,57]) ![1,0,2,1,3,1] :=
  useNat rel297 nd73 _ (by decide +kernel) (by rw [lowC169]; decide)
theorem lowW654 : Sufficient (asInt ![1,1,27,27,43,57]) ![1,0,2,1,4,0] :=
  useNat rel297 nd73 _ (by decide +kernel) (by rw [lowC207]; decide)
theorem lowW655 : Sufficient (asInt ![1,1,27,27,43,43]) ![1,0,2,1,5,4] :=
  useNat rel298 nd60 _ (by decide +kernel) (by rw [lowC180]; decide)
theorem lowW656 : Sufficient (asInt ![1,1,27,27,43,43]) ![1,0,2,1,6,3] :=
  useNat rel298 nd60 _ (by decide +kernel) (by rw [lowC181]; decide)
theorem lowW657 : Sufficient (asInt ![1,1,27,27,43,43]) ![1,0,2,1,7,2] :=
  useNat rel298 nd60 _ (by decide +kernel) (by rw [lowC139]; decide)
theorem lowW658 : Sufficient (asInt ![1,1,27,27,43,57]) ![1,0,3,2,2,0] :=
  useNat rel297 nd73 _ (by decide +kernel) (by rw [lowC171]; decide)
theorem lowW659 : Sufficient (asInt ![1,1,27,27,43,43]) ![1,0,3,2,4,3] :=
  useNat rel298 nd60 _ (by decide +kernel) (by rw [lowC183]; decide)
theorem lowW660 : Sufficient (asInt ![1,1,27,27,43,43]) ![1,0,3,2,5,2] :=
  useNat rel298 nd60 _ (by decide +kernel) (by rw [lowC184]; decide)
theorem lowW661 : Sufficient (asInt ![1,1,27,27,43,43]) ![1,0,3,2,6,1] :=
  useNat rel298 nd60 _ (by decide +kernel) (by rw [lowC144]; decide)
theorem lowW662 : Sufficient (asInt ![1,1,27,27,43,43]) ![1,0,3,2,7,0] :=
  useNat rel298 nd60 _ (by decide +kernel) (by rw [lowC145]; decide)
theorem lowW663 : Sufficient (asInt ![1,1,27,27,27,47]) ![1,0,6,5,1,0] :=
  useNat rel299 nd91 _ (by decide +kernel) (by rw [lowC235]; decide)
theorem lowW664 : Sufficient (asInt ![1,1,27,27,27,47]) ![1,0,7,5,0,0] :=
  useNat rel299 nd91 _ (by decide +kernel) (by rw [lowC236]; decide)
theorem lowW665 : Sufficient (asInt ![1,1,29,29,33,33]) ![1,0,2,1,7,2] :=
  useNat rel300 nd60 _ (by decide +kernel) (by rw [lowC139]; decide)
theorem lowW666 : Sufficient (asInt ![1,1,29,29,43,57]) ![1,0,2,1,3,3] :=
  useNat rel301 nd93 _ (by decide +kernel) (by rw [lowC237]; decide)
theorem lowW667 : Sufficient (asInt ![1,1,29,29,43,57]) ![1,0,2,1,4,2] :=
  useNat rel301 nd93 _ (by decide +kernel) (by rw [lowC238]; decide)
theorem lowW668 : Sufficient (asInt ![1,1,29,29,43,43]) ![1,0,2,1,5,4] :=
  useNat rel302 nd60 _ (by decide +kernel) (by rw [lowC180]; decide)
theorem lowW669 : Sufficient (asInt ![1,1,29,29,43,43]) ![1,0,2,1,6,3] :=
  useNat rel302 nd60 _ (by decide +kernel) (by rw [lowC181]; decide)
theorem lowW670 : Sufficient (asInt ![1,1,29,29,43,43]) ![1,0,2,1,7,2] :=
  useNat rel302 nd60 _ (by decide +kernel) (by rw [lowC139]; decide)
theorem lowW671 : Sufficient (asInt ![1,1,29,29,33,33]) ![1,0,3,2,6,1] :=
  useNat rel300 nd60 _ (by decide +kernel) (by rw [lowC144]; decide)
theorem lowW672 : Sufficient (asInt ![1,1,29,29,33,33]) ![1,0,3,2,7,0] :=
  useNat rel300 nd60 _ (by decide +kernel) (by rw [lowC145]; decide)
theorem lowW673 : Sufficient (asInt ![1,1,29,29,43,57]) ![1,0,3,2,2,2] :=
  useNat rel301 nd93 _ (by decide +kernel) (by rw [lowC239]; decide)
theorem lowW674 : Sufficient (asInt ![1,1,29,29,43,43]) ![1,0,3,2,4,3] :=
  useNat rel302 nd60 _ (by decide +kernel) (by rw [lowC183]; decide)
theorem lowW675 : Sufficient (asInt ![1,1,29,29,43,43]) ![1,0,3,2,5,2] :=
  useNat rel302 nd60 _ (by decide +kernel) (by rw [lowC184]; decide)
theorem lowW676 : Sufficient (asInt ![1,1,29,29,43,43]) ![1,0,3,2,6,1] :=
  useNat rel302 nd60 _ (by decide +kernel) (by rw [lowC144]; decide)
theorem lowW677 : Sufficient (asInt ![1,1,29,29,43,43]) ![1,0,3,2,7,0] :=
  useNat rel302 nd60 _ (by decide +kernel) (by rw [lowC145]; decide)
theorem lowW678 : Sufficient (asInt ![1,1,29,29,29,41]) ![1,0,6,5,1,0] :=
  useNat rel303 nd91 _ (by decide +kernel) (by rw [lowC235]; decide)
theorem lowW679 : Sufficient (asInt ![1,1,29,29,29,41]) ![1,0,7,5,0,0] :=
  useNat rel303 nd91 _ (by decide +kernel) (by rw [lowC236]; decide)
theorem lowW680 : Sufficient (asInt ![1,1,31,31,43,53]) ![1,0,2,1,3,1] :=
  useNat rel304 nd73 _ (by decide +kernel) (by rw [lowC169]; decide)
theorem lowW681 : Sufficient (asInt ![1,1,31,31,43,53]) ![1,0,2,1,4,0] :=
  useNat rel304 nd73 _ (by decide +kernel) (by rw [lowC207]; decide)
theorem lowW682 : Sufficient (asInt ![1,1,31,31,43,43]) ![1,0,2,1,5,4] :=
  useNat rel305 nd60 _ (by decide +kernel) (by rw [lowC180]; decide)
theorem lowW683 : Sufficient (asInt ![1,1,31,31,43,43]) ![1,0,2,1,6,3] :=
  useNat rel305 nd60 _ (by decide +kernel) (by rw [lowC181]; decide)
theorem lowW684 : Sufficient (asInt ![1,1,31,31,43,43]) ![1,0,2,1,7,2] :=
  useNat rel305 nd60 _ (by decide +kernel) (by rw [lowC139]; decide)
theorem lowW685 : Sufficient (asInt ![1,1,31,31,45,53]) ![1,0,2,1,3,1] :=
  useNat rel306 nd76 _ (by decide +kernel) (by rw [lowC182]; decide)
theorem lowW686 : Sufficient (asInt ![1,1,31,31,43,53]) ![1,0,3,2,2,0] :=
  useNat rel304 nd73 _ (by decide +kernel) (by rw [lowC171]; decide)
theorem lowW687 : Sufficient (asInt ![1,1,31,31,43,43]) ![1,0,3,2,4,3] :=
  useNat rel305 nd60 _ (by decide +kernel) (by rw [lowC183]; decide)
theorem lowW688 : Sufficient (asInt ![1,1,31,31,43,43]) ![1,0,3,2,5,2] :=
  useNat rel305 nd60 _ (by decide +kernel) (by rw [lowC184]; decide)
theorem lowW689 : Sufficient (asInt ![1,1,31,31,43,43]) ![1,0,3,2,6,1] :=
  useNat rel305 nd60 _ (by decide +kernel) (by rw [lowC144]; decide)
theorem lowW690 : Sufficient (asInt ![1,1,31,31,43,43]) ![1,0,3,2,7,0] :=
  useNat rel305 nd60 _ (by decide +kernel) (by rw [lowC145]; decide)
theorem lowW691 : Sufficient (asInt ![1,1,31,31,45,53]) ![1,0,3,2,2,0] :=
  useNat rel306 nd76 _ (by decide +kernel) (by rw [lowC185]; decide)
theorem lowW692 : Sufficient (asInt ![1,1,31,31,31,35]) ![1,0,6,5,1,0] :=
  useNat rel307 nd91 _ (by decide +kernel) (by rw [lowC235]; decide)
theorem lowW693 : Sufficient (asInt ![1,1,31,31,31,35]) ![1,0,7,5,0,0] :=
  useNat rel307 nd91 _ (by decide +kernel) (by rw [lowC236]; decide)
theorem lowW694 : Sufficient (asInt ![1,1,33,33,43,43]) ![1,0,2,1,7,2] :=
  useNat rel308 nd60 _ (by decide +kernel) (by rw [lowC139]; decide)
theorem lowW695 : Sufficient (asInt ![1,1,33,33,43,43]) ![1,0,3,2,6,1] :=
  useNat rel308 nd60 _ (by decide +kernel) (by rw [lowC144]; decide)
theorem lowW696 : Sufficient (asInt ![1,1,33,33,43,43]) ![1,0,3,2,7,0] :=
  useNat rel308 nd60 _ (by decide +kernel) (by rw [lowC145]; decide)
theorem lowW697 : Sufficient (asInt ![1,1,35,35,37,55]) ![1,0,2,1,3,3] :=
  useNat rel309 nd94 _ (by decide +kernel) (by rw [lowC240]; decide)
theorem lowW698 : Sufficient (asInt ![1,1,35,35,43,43]) ![1,0,2,1,7,2] :=
  useNat rel310 nd60 _ (by decide +kernel) (by rw [lowC139]; decide)
theorem lowW699 : Sufficient (asInt ![1,1,35,35,37,55]) ![1,0,3,2,2,2] :=
  useNat rel309 nd94 _ (by decide +kernel) (by rw [lowC241]; decide)
theorem lowW700 : Sufficient (asInt ![1,1,35,35,37,55]) ![1,0,3,2,3,1] :=
  useNat rel309 nd94 _ (by decide +kernel) (by rw [lowC242]; decide)
theorem lowW701 : Sufficient (asInt ![1,1,35,35,43,43]) ![1,0,3,2,6,1] :=
  useNat rel310 nd60 _ (by decide +kernel) (by rw [lowC144]; decide)
theorem lowW702 : Sufficient (asInt ![1,1,35,35,43,43]) ![1,0,3,2,7,0] :=
  useNat rel310 nd60 _ (by decide +kernel) (by rw [lowC145]; decide)
theorem lowW703 : Sufficient (asInt ![1,1,37,37,43,43]) ![1,0,2,1,7,2] :=
  useNat rel311 nd60 _ (by decide +kernel) (by rw [lowC139]; decide)
theorem lowW704 : Sufficient (asInt ![1,1,37,37,43,43]) ![1,0,3,2,6,1] :=
  useNat rel311 nd60 _ (by decide +kernel) (by rw [lowC144]; decide)
theorem lowW705 : Sufficient (asInt ![1,1,37,37,43,43]) ![1,0,3,2,7,0] :=
  useNat rel311 nd60 _ (by decide +kernel) (by rw [lowC145]; decide)
theorem lowW706 : Sufficient (asInt ![1,1,39,39,43,43]) ![1,0,2,1,7,2] :=
  useNat rel312 nd60 _ (by decide +kernel) (by rw [lowC139]; decide)
theorem lowW707 : Sufficient (asInt ![1,1,39,39,43,43]) ![1,0,3,2,6,1] :=
  useNat rel312 nd60 _ (by decide +kernel) (by rw [lowC144]; decide)
theorem lowW708 : Sufficient (asInt ![1,1,39,39,43,43]) ![1,0,3,2,7,0] :=
  useNat rel312 nd60 _ (by decide +kernel) (by rw [lowC145]; decide)
theorem lowW709 : Sufficient (asInt ![1,1,41,43,43,45]) ![1,0,2,7,4,3] :=
  useNat rel313 nd95 _ (by decide +kernel) (by rw [lowC243]; decide)
theorem lowW710 : Sufficient (asInt ![1,1,41,41,43,45]) ![1,0,3,2,6,3] :=
  useNat rel314 nd96 _ (by decide +kernel) (by rw [lowC244]; decide)
theorem lowW711 : Sufficient (asInt ![1,1,41,41,43,45]) ![1,0,3,2,7,2] :=
  useNat rel314 nd96 _ (by decide +kernel) (by rw [lowC245]; decide)
theorem lowW712 : Sufficient (asInt ![1,1,1,3,29,33]) ![2,1,0,2,2,3] :=
  useNat rel315 nd97 _ (by decide +kernel) (by rw [lowC246]; decide)
theorem lowW713 : Sufficient (asInt ![1,1,1,3,29,33]) ![2,1,0,2,3,2] :=
  useNat rel315 nd97 _ (by decide +kernel) (by rw [lowC247]; decide)
theorem lowW714 : Sufficient (asInt ![1,1,1,3,31,31]) ![2,1,0,1,6,3] :=
  useNat rel316 nd98 _ (by decide +kernel) (by rw [lowC248]; decide)
theorem lowW715 : Sufficient (asInt ![1,1,1,3,31,31]) ![2,1,0,1,7,2] :=
  useNat rel316 nd98 _ (by decide +kernel) (by rw [lowC249]; decide)
theorem lowW716 : Sufficient (asInt ![1,1,1,3,39,43]) ![2,1,0,2,2,3] :=
  useNat rel317 nd97 _ (by decide +kernel) (by rw [lowC246]; decide)
theorem lowW717 : Sufficient (asInt ![1,1,1,3,39,43]) ![2,1,0,2,3,2] :=
  useNat rel317 nd97 _ (by decide +kernel) (by rw [lowC247]; decide)
theorem lowW718 : Sufficient (asInt ![1,1,1,3,41,43]) ![2,1,0,2,2,6] :=
  useNat rel318 nd99 _ (by decide +kernel) (by rw [lowC250]; decide)
theorem lowW719 : Sufficient (asInt ![1,1,1,3,41,43]) ![2,1,0,2,3,5] :=
  useNat rel318 nd99 _ (by decide +kernel) (by rw [lowC251]; decide)
theorem lowW720 : Sufficient (asInt ![1,1,1,3,43,43]) ![2,1,0,1,6,3] :=
  useNat rel319 nd98 _ (by decide +kernel) (by rw [lowC248]; decide)
theorem lowW721 : Sufficient (asInt ![1,1,1,3,43,43]) ![2,1,0,1,7,2] :=
  useNat rel319 nd98 _ (by decide +kernel) (by rw [lowC249]; decide)
theorem lowW722 : Sufficient (asInt ![1,1,3,61,61,63]) ![2,1,2,2,0,7] :=
  useNat rel175 nd62 _ (by decide +kernel) (by rw [lowC252]; decide)
theorem lowW723 : Sufficient (asInt ![1,1,3,61,61,63]) ![1,2,2,3,2,4] :=
  useNat rel175 nd62 _ (by decide +kernel) (by rw [lowC253]; decide)
theorem lowW724 : Sufficient (asInt ![1,1,1,3,29,33]) ![2,1,0,3,2,2] :=
  useNat rel315 nd97 _ (by decide +kernel) (by rw [lowC254]; decide)
theorem lowW725 : Sufficient (asInt ![1,1,1,3,29,33]) ![2,1,0,3,3,1] :=
  useNat rel315 nd97 _ (by decide +kernel) (by rw [lowC255]; decide)
theorem lowW726 : Sufficient (asInt ![1,1,1,3,31,31]) ![2,1,0,3,5,2] :=
  useNat rel316 nd98 _ (by decide +kernel) (by rw [lowC256]; decide)
theorem lowW727 : Sufficient (asInt ![1,1,1,3,31,31]) ![2,1,0,3,6,1] :=
  useNat rel316 nd98 _ (by decide +kernel) (by rw [lowC257]; decide)
theorem lowW728 : Sufficient (asInt ![1,1,1,3,39,43]) ![2,1,0,3,2,2] :=
  useNat rel317 nd97 _ (by decide +kernel) (by rw [lowC254]; decide)
theorem lowW729 : Sufficient (asInt ![1,1,1,3,39,43]) ![2,1,0,3,3,1] :=
  useNat rel317 nd97 _ (by decide +kernel) (by rw [lowC255]; decide)
theorem lowW730 : Sufficient (asInt ![1,1,1,3,41,43]) ![2,1,0,3,2,5] :=
  useNat rel318 nd99 _ (by decide +kernel) (by rw [lowC258]; decide)
theorem lowW731 : Sufficient (asInt ![1,1,1,3,41,43]) ![2,1,0,3,3,4] :=
  useNat rel318 nd99 _ (by decide +kernel) (by rw [lowC259]; decide)
theorem lowW732 : Sufficient (asInt ![1,1,1,3,43,43]) ![2,1,0,3,5,2] :=
  useNat rel319 nd98 _ (by decide +kernel) (by rw [lowC256]; decide)
theorem lowW733 : Sufficient (asInt ![1,1,1,3,43,43]) ![2,1,0,3,6,1] :=
  useNat rel319 nd98 _ (by decide +kernel) (by rw [lowC257]; decide)
theorem lowW734 : Sufficient (asInt ![1,1,3,3,61,63]) ![1,2,3,2,2,6] :=
  useNat rel320 nd100 _ (by decide +kernel) (by rw [lowC260]; decide)
theorem lowW735 : Sufficient (asInt ![1,1,3,3,61,63]) ![1,2,3,2,3,5] :=
  useNat rel320 nd100 _ (by decide +kernel) (by rw [lowC261]; decide)
theorem lowW736 : Sufficient (asInt ![1,1,3,3,3,7]) ![1,2,5,4,3,2] :=
  useNat rel177 nd64 _ (by decide +kernel) (by rw [lowC262]; decide)
theorem lowW737 : Sufficient (asInt ![1,1,1,3,3,9]) ![2,1,0,5,4,1] :=
  useNat rel321 nd101 _ (by decide +kernel) (by rw [lowC263]; decide)
theorem lowW738 : Sufficient (asInt ![1,1,3,3,3,7]) ![1,2,6,5,2,1] :=
  useNat rel177 nd64 _ (by decide +kernel) (by rw [lowC264]; decide)
theorem lowW739 : Sufficient (asInt ![1,1,1,3,3,9]) ![2,1,0,6,4,0] :=
  useNat rel321 nd101 _ (by decide +kernel) (by rw [lowC265]; decide)
theorem lowW740 : Sufficient (asInt ![1,1,1,3,3,7]) ![2,1,0,7,6,2] :=
  useNat rel322 nd102 _ (by decide +kernel) (by rw [lowC266]; decide)
theorem lowW741 : Sufficient (asInt ![1,1,1,3,3,9]) ![2,1,0,7,3,0] :=
  useNat rel321 nd101 _ (by decide +kernel) (by rw [lowC267]; decide)
theorem lowW742 : Sufficient (asInt ![1,1,1,5,29,33]) ![2,1,0,2,2,2] :=
  useNat rel323 nd103 _ (by decide +kernel) (by rw [lowC268]; decide)
theorem lowW743 : Sufficient (asInt ![1,1,1,5,29,33]) ![2,1,0,2,3,1] :=
  useNat rel323 nd103 _ (by decide +kernel) (by rw [lowC269]; decide)
theorem lowW744 : Sufficient (asInt ![1,1,1,5,31,31]) ![2,1,0,0,6,1] :=
  useNat rel324 nd104 _ (by decide +kernel) (by rw [lowC270]; decide)
theorem lowW745 : Sufficient (asInt ![1,1,1,5,31,31]) ![2,1,0,0,7,0] :=
  useNat rel324 nd104 _ (by decide +kernel) (by rw [lowC271]; decide)
theorem lowW746 : Sufficient (asInt ![1,1,1,5,35,41]) ![2,1,0,2,2,2] :=
  useNat rel325 nd105 _ (by decide +kernel) (by rw [lowC272]; decide)
theorem lowW747 : Sufficient (asInt ![1,1,1,5,35,41]) ![2,1,0,2,3,1] :=
  useNat rel325 nd105 _ (by decide +kernel) (by rw [lowC273]; decide)
theorem lowW748 : Sufficient (asInt ![1,1,1,5,37,41]) ![2,1,0,2,2,2] :=
  useNat rel326 nd103 _ (by decide +kernel) (by rw [lowC268]; decide)
theorem lowW749 : Sufficient (asInt ![1,1,1,5,37,43]) ![2,1,0,2,2,2] :=
  useNat rel327 nd105 _ (by decide +kernel) (by rw [lowC272]; decide)
theorem lowW750 : Sufficient (asInt ![1,1,1,5,37,41]) ![2,1,0,2,3,1] :=
  useNat rel326 nd103 _ (by decide +kernel) (by rw [lowC269]; decide)
theorem lowW751 : Sufficient (asInt ![1,1,1,5,37,43]) ![2,1,0,2,3,1] :=
  useNat rel327 nd105 _ (by decide +kernel) (by rw [lowC273]; decide)
theorem lowW752 : Sufficient (asInt ![1,1,1,5,39,43]) ![2,1,0,2,2,2] :=
  useNat rel328 nd103 _ (by decide +kernel) (by rw [lowC268]; decide)
theorem lowW753 : Sufficient (asInt ![1,1,1,5,39,43]) ![2,1,0,2,3,1] :=
  useNat rel328 nd103 _ (by decide +kernel) (by rw [lowC269]; decide)
theorem lowW754 : Sufficient (asInt ![1,1,1,5,41,41]) ![2,1,0,0,6,1] :=
  useNat rel329 nd104 _ (by decide +kernel) (by rw [lowC270]; decide)
theorem lowW755 : Sufficient (asInt ![1,1,1,5,41,41]) ![2,1,0,0,7,0] :=
  useNat rel329 nd104 _ (by decide +kernel) (by rw [lowC271]; decide)
theorem lowW756 : Sufficient (asInt ![1,1,1,5,43,43]) ![2,1,0,0,6,1] :=
  useNat rel330 nd104 _ (by decide +kernel) (by rw [lowC270]; decide)
theorem lowW757 : Sufficient (asInt ![1,1,1,5,43,43]) ![2,1,0,0,7,0] :=
  useNat rel330 nd104 _ (by decide +kernel) (by rw [lowC271]; decide)
theorem lowW758 : Sufficient (asInt ![1,1,1,5,55,61]) ![2,1,0,2,2,2] :=
  useNat rel331 nd105 _ (by decide +kernel) (by rw [lowC272]; decide)
theorem lowW759 : Sufficient (asInt ![1,1,1,5,55,61]) ![2,1,0,2,3,1] :=
  useNat rel331 nd105 _ (by decide +kernel) (by rw [lowC273]; decide)
theorem lowW760 : Sufficient (asInt ![1,1,1,5,61,63]) ![2,1,0,2,2,6] :=
  useNat rel332 nd106 _ (by decide +kernel) (by rw [lowC274]; decide)
theorem lowW761 : Sufficient (asInt ![1,1,1,5,61,63]) ![2,1,0,2,3,5] :=
  useNat rel332 nd106 _ (by decide +kernel) (by rw [lowC275]; decide)
theorem lowW762 : Sufficient (asInt ![1,1,1,5,29,33]) ![2,1,0,3,2,1] :=
  useNat rel323 nd103 _ (by decide +kernel) (by rw [lowC276]; decide)
theorem lowW763 : Sufficient (asInt ![1,1,1,5,29,33]) ![2,1,0,3,3,0] :=
  useNat rel323 nd103 _ (by decide +kernel) (by rw [lowC277]; decide)
theorem lowW764 : Sufficient (asInt ![1,1,1,5,31,31]) ![2,1,0,0,5,2] :=
  useNat rel324 nd104 _ (by decide +kernel) (by rw [lowC278]; decide)
theorem lowW765 : Sufficient (asInt ![1,1,1,5,35,41]) ![2,1,0,3,2,1] :=
  useNat rel325 nd105 _ (by decide +kernel) (by rw [lowC279]; decide)
theorem lowW766 : Sufficient (asInt ![1,1,1,5,35,41]) ![2,1,0,3,3,0] :=
  useNat rel325 nd105 _ (by decide +kernel) (by rw [lowC280]; decide)
theorem lowW767 : Sufficient (asInt ![1,1,1,5,37,41]) ![2,1,0,3,2,1] :=
  useNat rel326 nd103 _ (by decide +kernel) (by rw [lowC276]; decide)
theorem lowW768 : Sufficient (asInt ![1,1,1,5,37,43]) ![2,1,0,3,2,1] :=
  useNat rel327 nd105 _ (by decide +kernel) (by rw [lowC279]; decide)
theorem lowW769 : Sufficient (asInt ![1,1,1,5,37,41]) ![2,1,0,3,3,0] :=
  useNat rel326 nd103 _ (by decide +kernel) (by rw [lowC277]; decide)
theorem lowW770 : Sufficient (asInt ![1,1,1,5,37,43]) ![2,1,0,3,3,0] :=
  useNat rel327 nd105 _ (by decide +kernel) (by rw [lowC280]; decide)
theorem lowW771 : Sufficient (asInt ![1,1,1,5,39,43]) ![2,1,0,3,2,1] :=
  useNat rel328 nd103 _ (by decide +kernel) (by rw [lowC276]; decide)
theorem lowW772 : Sufficient (asInt ![1,1,1,5,39,43]) ![2,1,0,3,3,0] :=
  useNat rel328 nd103 _ (by decide +kernel) (by rw [lowC277]; decide)
theorem lowW773 : Sufficient (asInt ![1,1,1,5,41,41]) ![2,1,0,0,5,2] :=
  useNat rel329 nd104 _ (by decide +kernel) (by rw [lowC278]; decide)
theorem lowW774 : Sufficient (asInt ![1,1,1,5,43,43]) ![2,1,0,0,5,2] :=
  useNat rel330 nd104 _ (by decide +kernel) (by rw [lowC278]; decide)
theorem lowW775 : Sufficient (asInt ![1,1,1,5,55,61]) ![2,1,0,3,2,1] :=
  useNat rel331 nd105 _ (by decide +kernel) (by rw [lowC279]; decide)
theorem lowW776 : Sufficient (asInt ![1,1,1,5,55,61]) ![2,1,0,3,3,0] :=
  useNat rel331 nd105 _ (by decide +kernel) (by rw [lowC280]; decide)
theorem lowW777 : Sufficient (asInt ![1,1,1,5,61,63]) ![2,1,0,3,2,5] :=
  useNat rel332 nd106 _ (by decide +kernel) (by rw [lowC281]; decide)
theorem lowW778 : Sufficient (asInt ![1,1,1,5,61,63]) ![2,1,0,3,3,4] :=
  useNat rel332 nd106 _ (by decide +kernel) (by rw [lowC282]; decide)
theorem lowW779 : Sufficient (asInt ![1,1,1,5,5,15]) ![2,1,0,5,2,0] :=
  useNat rel333 nd25 _ (by decide +kernel) (by rw [lowC42]; decide)
theorem lowW780 : Sufficient (asInt ![1,1,1,5,5,9]) ![2,1,0,6,5,2] :=
  useNat rel334 nd26 _ (by decide +kernel) (by rw [lowC46]; decide)
theorem lowW781 : Sufficient (asInt ![1,1,1,5,5,11]) ![2,1,0,6,5,2] :=
  useNat rel335 nd27 _ (by decide +kernel) (by rw [lowC49]; decide)
theorem lowW782 : Sufficient (asInt ![1,1,1,5,5,15]) ![2,1,0,6,1,0] :=
  useNat rel333 nd25 _ (by decide +kernel) (by rw [lowC43]; decide)
theorem lowW783 : Sufficient (asInt ![1,1,1,5,5,9]) ![2,1,0,7,6,0] :=
  useNat rel334 nd26 _ (by decide +kernel) (by rw [lowC47]; decide)
theorem lowW784 : Sufficient (asInt ![1,1,1,5,5,11]) ![2,1,0,7,6,0] :=
  useNat rel335 nd27 _ (by decide +kernel) (by rw [lowC50]; decide)
theorem lowW785 : Sufficient (asInt ![1,1,1,5,5,15]) ![2,1,0,7,0,0] :=
  useNat rel333 nd25 _ (by decide +kernel) (by rw [lowC44]; decide)
theorem lowW786 : Sufficient (asInt ![1,1,1,7,37,43]) ![2,1,0,2,2,2] :=
  useNat rel336 nd103 _ (by decide +kernel) (by rw [lowC268]; decide)
theorem lowW787 : Sufficient (asInt ![1,1,1,7,37,45]) ![2,1,0,2,2,2] :=
  useNat rel337 nd105 _ (by decide +kernel) (by rw [lowC272]; decide)
theorem lowW788 : Sufficient (asInt ![1,1,1,7,37,43]) ![2,1,0,2,3,1] :=
  useNat rel336 nd103 _ (by decide +kernel) (by rw [lowC269]; decide)
theorem lowW789 : Sufficient (asInt ![1,1,1,7,37,45]) ![2,1,0,2,3,1] :=
  useNat rel337 nd105 _ (by decide +kernel) (by rw [lowC273]; decide)
theorem lowW790 : Sufficient (asInt ![1,1,1,7,39,45]) ![2,1,0,2,2,2] :=
  useNat rel338 nd103 _ (by decide +kernel) (by rw [lowC268]; decide)
theorem lowW791 : Sufficient (asInt ![1,1,1,7,39,45]) ![2,1,0,2,3,1] :=
  useNat rel338 nd103 _ (by decide +kernel) (by rw [lowC269]; decide)
theorem lowW792 : Sufficient (asInt ![1,1,1,7,43,43]) ![2,1,0,0,6,1] :=
  useNat rel339 nd104 _ (by decide +kernel) (by rw [lowC270]; decide)
theorem lowW793 : Sufficient (asInt ![1,1,1,7,43,43]) ![2,1,0,0,7,0] :=
  useNat rel339 nd104 _ (by decide +kernel) (by rw [lowC271]; decide)
theorem lowW794 : Sufficient (asInt ![1,1,1,7,45,45]) ![2,1,0,0,6,1] :=
  useNat rel340 nd104 _ (by decide +kernel) (by rw [lowC270]; decide)
theorem lowW795 : Sufficient (asInt ![1,1,1,7,45,45]) ![2,1,0,0,7,0] :=
  useNat rel340 nd104 _ (by decide +kernel) (by rw [lowC271]; decide)
theorem lowW796 : Sufficient (asInt ![1,1,1,7,55,61]) ![2,1,0,2,3,1] :=
  useNat rel341 nd103 _ (by decide +kernel) (by rw [lowC269]; decide)
theorem lowW797 : Sufficient (asInt ![1,1,1,7,35,43]) ![2,1,0,3,2,1] :=
  useNat rel342 nd105 _ (by decide +kernel) (by rw [lowC279]; decide)
theorem lowW798 : Sufficient (asInt ![1,1,1,7,35,43]) ![2,1,0,3,3,0] :=
  useNat rel342 nd105 _ (by decide +kernel) (by rw [lowC280]; decide)
theorem lowW799 : Sufficient (asInt ![1,1,1,7,37,43]) ![2,1,0,3,2,1] :=
  useNat rel336 nd103 _ (by decide +kernel) (by rw [lowC276]; decide)
theorem lowW800 : Sufficient (asInt ![1,1,1,7,37,45]) ![2,1,0,3,2,1] :=
  useNat rel337 nd105 _ (by decide +kernel) (by rw [lowC279]; decide)
theorem lowW801 : Sufficient (asInt ![1,1,1,7,37,43]) ![2,1,0,3,3,0] :=
  useNat rel336 nd103 _ (by decide +kernel) (by rw [lowC277]; decide)
theorem lowW802 : Sufficient (asInt ![1,1,1,7,37,45]) ![2,1,0,3,3,0] :=
  useNat rel337 nd105 _ (by decide +kernel) (by rw [lowC280]; decide)
theorem lowW803 : Sufficient (asInt ![1,1,1,7,39,45]) ![2,1,0,3,2,1] :=
  useNat rel338 nd103 _ (by decide +kernel) (by rw [lowC276]; decide)
theorem lowW804 : Sufficient (asInt ![1,1,1,7,39,45]) ![2,1,0,3,3,0] :=
  useNat rel338 nd103 _ (by decide +kernel) (by rw [lowC277]; decide)
theorem lowW805 : Sufficient (asInt ![1,1,1,7,43,43]) ![2,1,0,0,5,2] :=
  useNat rel339 nd104 _ (by decide +kernel) (by rw [lowC278]; decide)
theorem lowW806 : Sufficient (asInt ![1,1,1,7,45,45]) ![2,1,0,0,5,2] :=
  useNat rel340 nd104 _ (by decide +kernel) (by rw [lowC278]; decide)
theorem lowW807 : Sufficient (asInt ![1,1,1,7,55,61]) ![2,1,0,3,3,0] :=
  useNat rel341 nd103 _ (by decide +kernel) (by rw [lowC277]; decide)
theorem lowW808 : Sufficient (asInt ![1,1,1,7,7,21]) ![2,1,0,5,2,0] :=
  useNat rel343 nd25 _ (by decide +kernel) (by rw [lowC42]; decide)
theorem lowW809 : Sufficient (asInt ![1,1,1,7,7,13]) ![2,1,0,6,5,2] :=
  useNat rel344 nd26 _ (by decide +kernel) (by rw [lowC46]; decide)
theorem lowW810 : Sufficient (asInt ![1,1,1,7,7,15]) ![2,1,0,6,5,2] :=
  useNat rel345 nd27 _ (by decide +kernel) (by rw [lowC49]; decide)
theorem lowW811 : Sufficient (asInt ![1,1,1,7,7,21]) ![2,1,0,6,1,0] :=
  useNat rel343 nd25 _ (by decide +kernel) (by rw [lowC43]; decide)
theorem lowW812 : Sufficient (asInt ![1,1,1,7,7,13]) ![2,1,0,7,6,0] :=
  useNat rel344 nd26 _ (by decide +kernel) (by rw [lowC47]; decide)
theorem lowW813 : Sufficient (asInt ![1,1,1,7,7,15]) ![2,1,0,7,6,0] :=
  useNat rel345 nd27 _ (by decide +kernel) (by rw [lowC50]; decide)
theorem lowW814 : Sufficient (asInt ![1,1,1,7,7,21]) ![2,1,0,7,0,0] :=
  useNat rel343 nd25 _ (by decide +kernel) (by rw [lowC44]; decide)
theorem lowW815 : Sufficient (asInt ![1,1,1,9,33,43]) ![2,1,0,2,2,2] :=
  useNat rel346 nd105 _ (by decide +kernel) (by rw [lowC272]; decide)
theorem lowW816 : Sufficient (asInt ![1,1,1,9,33,43]) ![2,1,0,2,3,1] :=
  useNat rel346 nd105 _ (by decide +kernel) (by rw [lowC273]; decide)
theorem lowW817 : Sufficient (asInt ![1,1,1,9,35,43]) ![2,1,0,2,2,2] :=
  useNat rel347 nd103 _ (by decide +kernel) (by rw [lowC268]; decide)
theorem lowW818 : Sufficient (asInt ![1,1,1,9,35,43]) ![2,1,0,2,3,1] :=
  useNat rel347 nd103 _ (by decide +kernel) (by rw [lowC269]; decide)
theorem lowW819 : Sufficient (asInt ![1,1,1,9,43,43]) ![2,1,0,0,6,1] :=
  useNat rel348 nd104 _ (by decide +kernel) (by rw [lowC270]; decide)
theorem lowW820 : Sufficient (asInt ![1,1,1,9,49,59]) ![2,1,0,2,2,2] :=
  useNat rel349 nd105 _ (by decide +kernel) (by rw [lowC272]; decide)
theorem lowW821 : Sufficient (asInt ![1,1,1,9,49,59]) ![2,1,0,2,3,1] :=
  useNat rel349 nd105 _ (by decide +kernel) (by rw [lowC273]; decide)
theorem lowW822 : Sufficient (asInt ![1,1,1,9,33,43]) ![2,1,0,3,2,1] :=
  useNat rel346 nd105 _ (by decide +kernel) (by rw [lowC279]; decide)
theorem lowW823 : Sufficient (asInt ![1,1,1,9,33,43]) ![2,1,0,3,3,0] :=
  useNat rel346 nd105 _ (by decide +kernel) (by rw [lowC280]; decide)
theorem lowW824 : Sufficient (asInt ![1,1,1,9,35,43]) ![2,1,0,3,2,1] :=
  useNat rel347 nd103 _ (by decide +kernel) (by rw [lowC276]; decide)
theorem lowW825 : Sufficient (asInt ![1,1,1,9,35,43]) ![2,1,0,3,3,0] :=
  useNat rel347 nd103 _ (by decide +kernel) (by rw [lowC277]; decide)
theorem lowW826 : Sufficient (asInt ![1,1,1,9,43,43]) ![2,1,0,0,5,2] :=
  useNat rel348 nd104 _ (by decide +kernel) (by rw [lowC278]; decide)
theorem lowW827 : Sufficient (asInt ![1,1,1,9,49,59]) ![2,1,0,3,2,1] :=
  useNat rel349 nd105 _ (by decide +kernel) (by rw [lowC279]; decide)
theorem lowW828 : Sufficient (asInt ![1,1,1,9,49,59]) ![2,1,0,3,3,0] :=
  useNat rel349 nd105 _ (by decide +kernel) (by rw [lowC280]; decide)
theorem lowW829 : Sufficient (asInt ![1,1,1,9,9,27]) ![2,1,0,5,2,0] :=
  useNat rel350 nd25 _ (by decide +kernel) (by rw [lowC42]; decide)
theorem lowW830 : Sufficient (asInt ![1,1,1,9,9,17]) ![2,1,0,6,5,2] :=
  useNat rel351 nd26 _ (by decide +kernel) (by rw [lowC46]; decide)
theorem lowW831 : Sufficient (asInt ![1,1,1,9,9,19]) ![2,1,0,6,5,2] :=
  useNat rel352 nd27 _ (by decide +kernel) (by rw [lowC49]; decide)
theorem lowW832 : Sufficient (asInt ![1,1,1,9,9,27]) ![2,1,0,6,1,0] :=
  useNat rel350 nd25 _ (by decide +kernel) (by rw [lowC43]; decide)
theorem lowW833 : Sufficient (asInt ![1,1,1,9,9,19]) ![2,1,0,7,6,0] :=
  useNat rel352 nd27 _ (by decide +kernel) (by rw [lowC50]; decide)
theorem lowW834 : Sufficient (asInt ![1,1,1,9,9,27]) ![2,1,0,7,0,0] :=
  useNat rel350 nd25 _ (by decide +kernel) (by rw [lowC44]; decide)
theorem lowW835 : Sufficient (asInt ![1,1,1,11,23,35]) ![2,1,0,2,2,2] :=
  useNat rel353 nd105 _ (by decide +kernel) (by rw [lowC272]; decide)
theorem lowW836 : Sufficient (asInt ![1,1,1,11,23,35]) ![2,1,0,2,3,1] :=
  useNat rel353 nd105 _ (by decide +kernel) (by rw [lowC273]; decide)
theorem lowW837 : Sufficient (asInt ![1,1,1,11,27,39]) ![2,1,0,2,2,2] :=
  useNat rel354 nd105 _ (by decide +kernel) (by rw [lowC272]; decide)
theorem lowW838 : Sufficient (asInt ![1,1,1,11,27,39]) ![2,1,0,2,3,1] :=
  useNat rel354 nd105 _ (by decide +kernel) (by rw [lowC273]; decide)
theorem lowW839 : Sufficient (asInt ![1,1,1,11,31,43]) ![2,1,0,2,2,2] :=
  useNat rel355 nd105 _ (by decide +kernel) (by rw [lowC272]; decide)
theorem lowW840 : Sufficient (asInt ![1,1,1,11,31,43]) ![2,1,0,2,3,1] :=
  useNat rel355 nd105 _ (by decide +kernel) (by rw [lowC273]; decide)
theorem lowW841 : Sufficient (asInt ![1,1,1,11,39,39]) ![2,1,0,0,6,1] :=
  useNat rel356 nd104 _ (by decide +kernel) (by rw [lowC270]; decide)
theorem lowW842 : Sufficient (asInt ![1,1,1,11,43,43]) ![2,1,0,0,6,1] :=
  useNat rel357 nd104 _ (by decide +kernel) (by rw [lowC270]; decide)
theorem lowW843 : Sufficient (asInt ![1,1,1,11,43,43]) ![2,1,0,0,7,0] :=
  useNat rel357 nd104 _ (by decide +kernel) (by rw [lowC271]; decide)
theorem lowW844 : Sufficient (asInt ![1,1,1,11,49,59]) ![2,1,0,2,3,1] :=
  useNat rel358 nd103 _ (by decide +kernel) (by rw [lowC269]; decide)
theorem lowW845 : Sufficient (asInt ![1,1,1,11,23,35]) ![2,1,0,3,2,1] :=
  useNat rel353 nd105 _ (by decide +kernel) (by rw [lowC279]; decide)
theorem lowW846 : Sufficient (asInt ![1,1,1,11,23,35]) ![2,1,0,3,3,0] :=
  useNat rel353 nd105 _ (by decide +kernel) (by rw [lowC280]; decide)
theorem lowW847 : Sufficient (asInt ![1,1,1,11,27,39]) ![2,1,0,3,2,1] :=
  useNat rel354 nd105 _ (by decide +kernel) (by rw [lowC279]; decide)
theorem lowW848 : Sufficient (asInt ![1,1,1,11,27,39]) ![2,1,0,3,3,0] :=
  useNat rel354 nd105 _ (by decide +kernel) (by rw [lowC280]; decide)
theorem lowW849 : Sufficient (asInt ![1,1,1,11,29,39]) ![2,1,0,3,2,1] :=
  useNat rel359 nd103 _ (by decide +kernel) (by rw [lowC276]; decide)
theorem lowW850 : Sufficient (asInt ![1,1,1,11,29,39]) ![2,1,0,3,3,0] :=
  useNat rel359 nd103 _ (by decide +kernel) (by rw [lowC277]; decide)
theorem lowW851 : Sufficient (asInt ![1,1,1,11,29,29]) ![2,1,0,0,5,2] :=
  useNat rel360 nd104 _ (by decide +kernel) (by rw [lowC278]; decide)
theorem lowW852 : Sufficient (asInt ![1,1,1,11,29,29]) ![2,1,0,0,6,1] :=
  useNat rel360 nd104 _ (by decide +kernel) (by rw [lowC270]; decide)
theorem lowW853 : Sufficient (asInt ![1,1,1,11,31,43]) ![2,1,0,3,2,1] :=
  useNat rel355 nd105 _ (by decide +kernel) (by rw [lowC279]; decide)
theorem lowW854 : Sufficient (asInt ![1,1,1,11,31,43]) ![2,1,0,3,3,0] :=
  useNat rel355 nd105 _ (by decide +kernel) (by rw [lowC280]; decide)
theorem lowW855 : Sufficient (asInt ![1,1,1,11,33,43]) ![2,1,0,3,2,1] :=
  useNat rel361 nd103 _ (by decide +kernel) (by rw [lowC276]; decide)
theorem lowW856 : Sufficient (asInt ![1,1,1,11,33,43]) ![2,1,0,3,3,0] :=
  useNat rel361 nd103 _ (by decide +kernel) (by rw [lowC277]; decide)
theorem lowW857 : Sufficient (asInt ![1,1,1,11,39,39]) ![2,1,0,0,5,2] :=
  useNat rel356 nd104 _ (by decide +kernel) (by rw [lowC278]; decide)
theorem lowW858 : Sufficient (asInt ![1,1,1,11,43,43]) ![2,1,0,0,5,2] :=
  useNat rel357 nd104 _ (by decide +kernel) (by rw [lowC278]; decide)
theorem lowW859 : Sufficient (asInt ![1,1,1,11,49,59]) ![2,1,0,3,3,0] :=
  useNat rel358 nd103 _ (by decide +kernel) (by rw [lowC277]; decide)
theorem lowW860 : Sufficient (asInt ![1,1,1,11,55,61]) ![2,1,0,3,3,0] :=
  useNat rel362 nd107 _ (by decide +kernel) (by rw [lowC283]; decide)
theorem lowW861 : Sufficient (asInt ![1,1,1,11,11,33]) ![2,1,0,4,3,0] :=
  useNat rel363 nd25 _ (by decide +kernel) (by rw [lowC284]; decide)
theorem lowW862 : Sufficient (asInt ![1,1,1,11,11,33]) ![2,1,0,5,2,0] :=
  useNat rel363 nd25 _ (by decide +kernel) (by rw [lowC42]; decide)
theorem lowW863 : Sufficient (asInt ![1,1,1,11,11,21]) ![2,1,0,6,5,2] :=
  useNat rel364 nd26 _ (by decide +kernel) (by rw [lowC46]; decide)
theorem lowW864 : Sufficient (asInt ![1,1,1,11,11,23]) ![2,1,0,6,5,2] :=
  useNat rel365 nd27 _ (by decide +kernel) (by rw [lowC49]; decide)
theorem lowW865 : Sufficient (asInt ![1,1,1,11,11,33]) ![2,1,0,6,1,0] :=
  useNat rel363 nd25 _ (by decide +kernel) (by rw [lowC43]; decide)
theorem lowW866 : Sufficient (asInt ![1,1,1,11,11,33]) ![2,1,0,7,0,0] :=
  useNat rel363 nd25 _ (by decide +kernel) (by rw [lowC44]; decide)
theorem lowW867 : Sufficient (asInt ![1,1,1,13,23,35]) ![2,1,0,2,3,1] :=
  useNat rel366 nd103 _ (by decide +kernel) (by rw [lowC269]; decide)
theorem lowW868 : Sufficient (asInt ![1,1,1,13,29,43]) ![2,1,0,2,2,2] :=
  useNat rel367 nd105 _ (by decide +kernel) (by rw [lowC272]; decide)
theorem lowW869 : Sufficient (asInt ![1,1,1,13,29,43]) ![2,1,0,2,3,1] :=
  useNat rel367 nd105 _ (by decide +kernel) (by rw [lowC273]; decide)
theorem lowW870 : Sufficient (asInt ![1,1,1,13,29,29]) ![2,1,0,0,6,1] :=
  useNat rel368 nd104 _ (by decide +kernel) (by rw [lowC270]; decide)
theorem lowW871 : Sufficient (asInt ![1,1,1,13,29,29]) ![2,1,0,0,7,0] :=
  useNat rel368 nd104 _ (by decide +kernel) (by rw [lowC271]; decide)
theorem lowW872 : Sufficient (asInt ![1,1,1,13,31,43]) ![2,1,0,2,3,1] :=
  useNat rel369 nd103 _ (by decide +kernel) (by rw [lowC269]; decide)
theorem lowW873 : Sufficient (asInt ![1,1,1,13,33,47]) ![2,1,0,2,2,2] :=
  useNat rel370 nd105 _ (by decide +kernel) (by rw [lowC272]; decide)
theorem lowW874 : Sufficient (asInt ![1,1,1,13,33,47]) ![2,1,0,2,3,1] :=
  useNat rel370 nd105 _ (by decide +kernel) (by rw [lowC273]; decide)
theorem lowW875 : Sufficient (asInt ![1,1,1,13,35,47]) ![2,1,0,2,3,1] :=
  useNat rel371 nd103 _ (by decide +kernel) (by rw [lowC269]; decide)
theorem lowW876 : Sufficient (asInt ![1,1,1,13,43,57]) ![2,1,0,2,3,1] :=
  useNat rel372 nd105 _ (by decide +kernel) (by rw [lowC273]; decide)
theorem lowW877 : Sufficient (asInt ![1,1,1,13,43,43]) ![2,1,0,0,4,3] :=
  useNat rel373 nd104 _ (by decide +kernel) (by rw [lowC285]; decide)
theorem lowW878 : Sufficient (asInt ![1,1,1,13,43,43]) ![2,1,0,0,5,2] :=
  useNat rel373 nd104 _ (by decide +kernel) (by rw [lowC278]; decide)
theorem lowW879 : Sufficient (asInt ![1,1,1,13,43,43]) ![2,1,0,0,6,1] :=
  useNat rel373 nd104 _ (by decide +kernel) (by rw [lowC270]; decide)
theorem lowW880 : Sufficient (asInt ![1,1,1,13,47,47]) ![2,1,0,0,6,1] :=
  useNat rel374 nd104 _ (by decide +kernel) (by rw [lowC270]; decide)
theorem lowW881 : Sufficient (asInt ![1,1,1,13,47,47]) ![2,1,0,0,7,0] :=
  useNat rel374 nd104 _ (by decide +kernel) (by rw [lowC271]; decide)
theorem lowW882 : Sufficient (asInt ![1,1,1,13,55,61]) ![2,1,0,2,3,1] :=
  useNat rel375 nd108 _ (by decide +kernel) (by rw [lowC286]; decide)
theorem lowW883 : Sufficient (asInt ![1,1,1,13,23,35]) ![2,1,0,3,3,0] :=
  useNat rel366 nd103 _ (by decide +kernel) (by rw [lowC277]; decide)
theorem lowW884 : Sufficient (asInt ![1,1,1,13,29,43]) ![2,1,0,3,2,1] :=
  useNat rel367 nd105 _ (by decide +kernel) (by rw [lowC279]; decide)
theorem lowW885 : Sufficient (asInt ![1,1,1,13,29,43]) ![2,1,0,3,3,0] :=
  useNat rel367 nd105 _ (by decide +kernel) (by rw [lowC280]; decide)
theorem lowW886 : Sufficient (asInt ![1,1,1,13,29,29]) ![2,1,0,0,5,2] :=
  useNat rel368 nd104 _ (by decide +kernel) (by rw [lowC278]; decide)
theorem lowW887 : Sufficient (asInt ![1,1,1,13,31,43]) ![2,1,0,3,3,0] :=
  useNat rel369 nd103 _ (by decide +kernel) (by rw [lowC277]; decide)
theorem lowW888 : Sufficient (asInt ![1,1,1,13,33,47]) ![2,1,0,3,2,1] :=
  useNat rel370 nd105 _ (by decide +kernel) (by rw [lowC279]; decide)
theorem lowW889 : Sufficient (asInt ![1,1,1,13,33,47]) ![2,1,0,3,3,0] :=
  useNat rel370 nd105 _ (by decide +kernel) (by rw [lowC280]; decide)
theorem lowW890 : Sufficient (asInt ![1,1,1,13,35,47]) ![2,1,0,3,3,0] :=
  useNat rel371 nd103 _ (by decide +kernel) (by rw [lowC277]; decide)
theorem lowW891 : Sufficient (asInt ![1,1,1,13,43,57]) ![2,1,0,3,3,0] :=
  useNat rel372 nd105 _ (by decide +kernel) (by rw [lowC280]; decide)
theorem lowW892 : Sufficient (asInt ![1,1,1,13,47,47]) ![2,1,0,0,5,2] :=
  useNat rel374 nd104 _ (by decide +kernel) (by rw [lowC278]; decide)
theorem lowW893 : Sufficient (asInt ![1,1,1,13,55,61]) ![2,1,0,3,3,0] :=
  useNat rel375 nd108 _ (by decide +kernel) (by rw [lowC287]; decide)
theorem lowW894 : Sufficient (asInt ![1,1,1,13,13,39]) ![2,1,0,5,2,0] :=
  useNat rel376 nd25 _ (by decide +kernel) (by rw [lowC42]; decide)
theorem lowW895 : Sufficient (asInt ![1,1,1,13,13,25]) ![2,1,0,6,5,2] :=
  useNat rel377 nd26 _ (by decide +kernel) (by rw [lowC46]; decide)
theorem lowW896 : Sufficient (asInt ![1,1,1,13,13,27]) ![2,1,0,6,5,2] :=
  useNat rel378 nd27 _ (by decide +kernel) (by rw [lowC49]; decide)
theorem lowW897 : Sufficient (asInt ![1,1,1,13,13,39]) ![2,1,0,6,1,0] :=
  useNat rel376 nd25 _ (by decide +kernel) (by rw [lowC43]; decide)
theorem lowW898 : Sufficient (asInt ![1,1,1,13,13,25]) ![2,1,0,7,6,0] :=
  useNat rel377 nd26 _ (by decide +kernel) (by rw [lowC47]; decide)
theorem lowW899 : Sufficient (asInt ![1,1,1,15,27,43]) ![2,1,0,2,2,2] :=
  useNat rel379 nd105 _ (by decide +kernel) (by rw [lowC272]; decide)
theorem lowW900 : Sufficient (asInt ![1,1,1,15,27,43]) ![2,1,0,2,3,1] :=
  useNat rel379 nd105 _ (by decide +kernel) (by rw [lowC273]; decide)
theorem lowW901 : Sufficient (asInt ![1,1,1,15,29,43]) ![2,1,0,2,2,2] :=
  useNat rel380 nd103 _ (by decide +kernel) (by rw [lowC268]; decide)
theorem lowW902 : Sufficient (asInt ![1,1,1,15,29,43]) ![2,1,0,2,3,1] :=
  useNat rel380 nd103 _ (by decide +kernel) (by rw [lowC269]; decide)
theorem lowW903 : Sufficient (asInt ![1,1,1,15,43,57]) ![2,1,0,2,3,1] :=
  useNat rel381 nd103 _ (by decide +kernel) (by rw [lowC269]; decide)
theorem lowW904 : Sufficient (asInt ![1,1,1,15,43,43]) ![2,1,0,0,4,3] :=
  useNat rel382 nd104 _ (by decide +kernel) (by rw [lowC285]; decide)
theorem lowW905 : Sufficient (asInt ![1,1,1,15,43,43]) ![2,1,0,0,5,2] :=
  useNat rel382 nd104 _ (by decide +kernel) (by rw [lowC278]; decide)
theorem lowW906 : Sufficient (asInt ![1,1,1,15,43,43]) ![2,1,0,0,6,1] :=
  useNat rel382 nd104 _ (by decide +kernel) (by rw [lowC270]; decide)
theorem lowW907 : Sufficient (asInt ![1,1,1,15,27,43]) ![2,1,0,3,2,1] :=
  useNat rel379 nd105 _ (by decide +kernel) (by rw [lowC279]; decide)
theorem lowW908 : Sufficient (asInt ![1,1,1,15,27,43]) ![2,1,0,3,3,0] :=
  useNat rel379 nd105 _ (by decide +kernel) (by rw [lowC280]; decide)
theorem lowW909 : Sufficient (asInt ![1,1,1,15,29,43]) ![2,1,0,3,2,1] :=
  useNat rel380 nd103 _ (by decide +kernel) (by rw [lowC276]; decide)
theorem lowW910 : Sufficient (asInt ![1,1,1,15,29,43]) ![2,1,0,3,3,0] :=
  useNat rel380 nd103 _ (by decide +kernel) (by rw [lowC277]; decide)
theorem lowW911 : Sufficient (asInt ![1,1,1,15,43,57]) ![2,1,0,3,3,0] :=
  useNat rel381 nd103 _ (by decide +kernel) (by rw [lowC277]; decide)
theorem lowW912 : Sufficient (asInt ![1,1,1,15,15,45]) ![2,1,0,5,2,0] :=
  useNat rel383 nd25 _ (by decide +kernel) (by rw [lowC42]; decide)
theorem lowW913 : Sufficient (asInt ![1,1,1,15,15,29]) ![2,1,0,6,5,2] :=
  useNat rel384 nd26 _ (by decide +kernel) (by rw [lowC46]; decide)
theorem lowW914 : Sufficient (asInt ![1,1,1,15,15,31]) ![2,1,0,6,5,2] :=
  useNat rel385 nd27 _ (by decide +kernel) (by rw [lowC49]; decide)
theorem lowW915 : Sufficient (asInt ![1,1,1,15,15,45]) ![2,1,0,6,1,0] :=
  useNat rel383 nd25 _ (by decide +kernel) (by rw [lowC43]; decide)
theorem lowW916 : Sufficient (asInt ![1,1,1,15,15,29]) ![2,1,0,7,6,0] :=
  useNat rel384 nd26 _ (by decide +kernel) (by rw [lowC47]; decide)
theorem lowW917 : Sufficient (asInt ![1,1,1,15,15,45]) ![2,1,0,7,0,0] :=
  useNat rel383 nd25 _ (by decide +kernel) (by rw [lowC44]; decide)
theorem lowW918 : Sufficient (asInt ![1,1,1,17,19,37]) ![2,1,0,3,2,4] :=
  useNat rel386 nd109 _ (by decide +kernel) (by rw [lowC288]; decide)
theorem lowW919 : Sufficient (asInt ![1,1,1,17,21,37]) ![2,1,0,3,3,0] :=
  useNat rel387 nd103 _ (by decide +kernel) (by rw [lowC277]; decide)
theorem lowW920 : Sufficient (asInt ![1,1,1,17,25,43]) ![2,1,0,3,2,1] :=
  useNat rel388 nd105 _ (by decide +kernel) (by rw [lowC279]; decide)
theorem lowW921 : Sufficient (asInt ![1,1,1,17,25,43]) ![2,1,0,3,3,0] :=
  useNat rel388 nd105 _ (by decide +kernel) (by rw [lowC280]; decide)
theorem lowW922 : Sufficient (asInt ![1,1,1,17,27,43]) ![2,1,0,3,2,1] :=
  useNat rel389 nd103 _ (by decide +kernel) (by rw [lowC276]; decide)
theorem lowW923 : Sufficient (asInt ![1,1,1,17,27,43]) ![2,1,0,3,3,0] :=
  useNat rel389 nd103 _ (by decide +kernel) (by rw [lowC277]; decide)
theorem lowW924 : Sufficient (asInt ![1,1,1,17,37,55]) ![2,1,0,3,3,0] :=
  useNat rel390 nd105 _ (by decide +kernel) (by rw [lowC280]; decide)
theorem lowW925 : Sufficient (asInt ![1,1,1,17,37,37]) ![2,1,0,0,4,3] :=
  useNat rel391 nd104 _ (by decide +kernel) (by rw [lowC285]; decide)
theorem lowW926 : Sufficient (asInt ![1,1,1,17,37,37]) ![2,1,0,0,5,2] :=
  useNat rel391 nd104 _ (by decide +kernel) (by rw [lowC278]; decide)
theorem lowW927 : Sufficient (asInt ![1,1,1,17,37,37]) ![2,1,0,0,6,1] :=
  useNat rel391 nd104 _ (by decide +kernel) (by rw [lowC270]; decide)
theorem lowW928 : Sufficient (asInt ![1,1,1,17,43,43]) ![2,1,0,0,5,2] :=
  useNat rel392 nd104 _ (by decide +kernel) (by rw [lowC278]; decide)
theorem lowW929 : Sufficient (asInt ![1,1,1,17,17,51]) ![2,1,0,5,2,0] :=
  useNat rel393 nd25 _ (by decide +kernel) (by rw [lowC42]; decide)
theorem lowW930 : Sufficient (asInt ![1,1,1,17,17,51]) ![2,1,0,6,1,0] :=
  useNat rel393 nd25 _ (by decide +kernel) (by rw [lowC43]; decide)
theorem lowW931 : Sufficient (asInt ![1,1,1,19,31,49]) ![2,1,0,2,3,1] :=
  useNat rel394 nd103 _ (by decide +kernel) (by rw [lowC269]; decide)
theorem lowW932 : Sufficient (asInt ![1,1,1,19,37,55]) ![2,1,0,2,2,2] :=
  useNat rel395 nd103 _ (by decide +kernel) (by rw [lowC268]; decide)
theorem lowW933 : Sufficient (asInt ![1,1,1,19,37,55]) ![2,1,0,2,3,1] :=
  useNat rel395 nd103 _ (by decide +kernel) (by rw [lowC269]; decide)
theorem lowW934 : Sufficient (asInt ![1,1,1,19,37,37]) ![2,1,0,0,4,3] :=
  useNat rel396 nd104 _ (by decide +kernel) (by rw [lowC285]; decide)
theorem lowW935 : Sufficient (asInt ![1,1,1,19,37,37]) ![2,1,0,0,5,2] :=
  useNat rel396 nd104 _ (by decide +kernel) (by rw [lowC278]; decide)
theorem lowW936 : Sufficient (asInt ![1,1,1,19,37,37]) ![2,1,0,0,6,1] :=
  useNat rel396 nd104 _ (by decide +kernel) (by rw [lowC270]; decide)
theorem lowW937 : Sufficient (asInt ![1,1,1,19,49,59]) ![2,1,0,2,3,1] :=
  useNat rel397 nd107 _ (by decide +kernel) (by rw [lowC289]; decide)
theorem lowW938 : Sufficient (asInt ![1,1,1,19,49,49]) ![2,1,0,0,4,3] :=
  useNat rel398 nd104 _ (by decide +kernel) (by rw [lowC285]; decide)
theorem lowW939 : Sufficient (asInt ![1,1,1,19,49,49]) ![2,1,0,0,5,2] :=
  useNat rel398 nd104 _ (by decide +kernel) (by rw [lowC278]; decide)
theorem lowW940 : Sufficient (asInt ![1,1,1,19,49,49]) ![2,1,0,0,6,1] :=
  useNat rel398 nd104 _ (by decide +kernel) (by rw [lowC270]; decide)
theorem lowW941 : Sufficient (asInt ![1,1,1,19,23,43]) ![2,1,0,3,3,0] :=
  useNat rel399 nd105 _ (by decide +kernel) (by rw [lowC280]; decide)
theorem lowW942 : Sufficient (asInt ![1,1,1,19,25,43]) ![2,1,0,3,3,0] :=
  useNat rel400 nd103 _ (by decide +kernel) (by rw [lowC277]; decide)
theorem lowW943 : Sufficient (asInt ![1,1,1,19,27,27]) ![2,1,0,0,5,2] :=
  useNat rel401 nd104 _ (by decide +kernel) (by rw [lowC278]; decide)
theorem lowW944 : Sufficient (asInt ![1,1,1,19,27,27]) ![2,1,0,0,6,1] :=
  useNat rel401 nd104 _ (by decide +kernel) (by rw [lowC270]; decide)
theorem lowW945 : Sufficient (asInt ![1,1,1,19,29,49]) ![2,1,0,3,3,0] :=
  useNat rel402 nd105 _ (by decide +kernel) (by rw [lowC280]; decide)
theorem lowW946 : Sufficient (asInt ![1,1,1,19,31,49]) ![2,1,0,3,3,0] :=
  useNat rel394 nd103 _ (by decide +kernel) (by rw [lowC277]; decide)
theorem lowW947 : Sufficient (asInt ![1,1,1,19,37,55]) ![2,1,0,3,2,1] :=
  useNat rel395 nd103 _ (by decide +kernel) (by rw [lowC276]; decide)
theorem lowW948 : Sufficient (asInt ![1,1,1,19,37,55]) ![2,1,0,3,3,0] :=
  useNat rel395 nd103 _ (by decide +kernel) (by rw [lowC277]; decide)
theorem lowW949 : Sufficient (asInt ![1,1,1,19,43,43]) ![2,1,0,0,5,2] :=
  useNat rel403 nd104 _ (by decide +kernel) (by rw [lowC278]; decide)
theorem lowW950 : Sufficient (asInt ![1,1,1,19,43,43]) ![2,1,0,0,6,1] :=
  useNat rel403 nd104 _ (by decide +kernel) (by rw [lowC270]; decide)
theorem lowW951 : Sufficient (asInt ![1,1,1,19,49,59]) ![2,1,0,3,3,0] :=
  useNat rel397 nd107 _ (by decide +kernel) (by rw [lowC283]; decide)
theorem lowW952 : Sufficient (asInt ![1,1,1,19,19,57]) ![2,1,0,5,2,0] :=
  useNat rel404 nd25 _ (by decide +kernel) (by rw [lowC42]; decide)
theorem lowW953 : Sufficient (asInt ![1,1,1,19,19,51]) ![2,1,0,5,2,0] :=
  useNat rel405 nd25 _ (by decide +kernel) (by rw [lowC42]; decide)
theorem lowW954 : Sufficient (asInt ![1,1,1,19,19,53]) ![2,1,0,5,2,0] :=
  useNat rel406 nd25 _ (by decide +kernel) (by rw [lowC42]; decide)
theorem lowW955 : Sufficient (asInt ![1,1,1,19,19,39]) ![2,1,0,6,5,2] :=
  useNat rel407 nd27 _ (by decide +kernel) (by rw [lowC49]; decide)
theorem lowW956 : Sufficient (asInt ![1,1,1,21,31,53]) ![2,1,0,2,2,2] :=
  useNat rel408 nd105 _ (by decide +kernel) (by rw [lowC272]; decide)
theorem lowW957 : Sufficient (asInt ![1,1,1,21,31,53]) ![2,1,0,2,3,1] :=
  useNat rel408 nd105 _ (by decide +kernel) (by rw [lowC273]; decide)
theorem lowW958 : Sufficient (asInt ![1,1,1,21,23,43]) ![2,1,0,3,2,4] :=
  useNat rel409 nd110 _ (by decide +kernel) (by rw [lowC290]; decide)
theorem lowW959 : Sufficient (asInt ![1,1,1,21,27,27]) ![2,1,0,0,5,2] :=
  useNat rel410 nd104 _ (by decide +kernel) (by rw [lowC278]; decide)
theorem lowW960 : Sufficient (asInt ![1,1,1,21,31,53]) ![2,1,0,3,2,1] :=
  useNat rel408 nd105 _ (by decide +kernel) (by rw [lowC279]; decide)
theorem lowW961 : Sufficient (asInt ![1,1,1,21,31,53]) ![2,1,0,3,3,0] :=
  useNat rel408 nd105 _ (by decide +kernel) (by rw [lowC280]; decide)
theorem lowW962 : Sufficient (asInt ![1,1,1,21,43,43]) ![2,1,0,0,5,2] :=
  useNat rel411 nd104 _ (by decide +kernel) (by rw [lowC278]; decide)
theorem lowW963 : Sufficient (asInt ![1,1,1,21,43,43]) ![2,1,0,0,6,1] :=
  useNat rel411 nd104 _ (by decide +kernel) (by rw [lowC270]; decide)
theorem lowW964 : Sufficient (asInt ![1,1,1,21,49,59]) ![2,1,0,3,2,1] :=
  useNat rel412 nd108 _ (by decide +kernel) (by rw [lowC291]; decide)
theorem lowW965 : Sufficient (asInt ![1,1,1,21,49,59]) ![2,1,0,3,3,0] :=
  useNat rel412 nd108 _ (by decide +kernel) (by rw [lowC287]; decide)
theorem lowW966 : Sufficient (asInt ![1,1,1,21,21,63]) ![2,1,0,4,3,0] :=
  useNat rel413 nd25 _ (by decide +kernel) (by rw [lowC284]; decide)
theorem lowW967 : Sufficient (asInt ![1,1,1,21,21,63]) ![2,1,0,5,2,0] :=
  useNat rel413 nd25 _ (by decide +kernel) (by rw [lowC42]; decide)
theorem lowW968 : Sufficient (asInt ![1,1,1,21,21,45]) ![2,1,0,5,3,0] :=
  useNat rel414 nd111 _ (by decide +kernel) (by rw [lowC292]; decide)
theorem lowW969 : Sufficient (asInt ![1,1,1,21,21,41]) ![2,1,0,6,5,2] :=
  useNat rel415 nd26 _ (by decide +kernel) (by rw [lowC46]; decide)
theorem lowW970 : Sufficient (asInt ![1,1,1,23,35,35]) ![2,1,0,0,6,1] :=
  useNat rel416 nd104 _ (by decide +kernel) (by rw [lowC270]; decide)
theorem lowW971 : Sufficient (asInt ![1,1,1,23,31,53]) ![2,1,0,3,3,0] :=
  useNat rel417 nd103 _ (by decide +kernel) (by rw [lowC277]; decide)
theorem lowW972 : Sufficient (asInt ![1,1,1,23,35,35]) ![2,1,0,0,5,2] :=
  useNat rel416 nd104 _ (by decide +kernel) (by rw [lowC278]; decide)
theorem lowW973 : Sufficient (asInt ![1,1,1,23,43,43]) ![2,1,0,0,5,2] :=
  useNat rel418 nd104 _ (by decide +kernel) (by rw [lowC278]; decide)
theorem lowW974 : Sufficient (asInt ![1,1,1,23,23,35]) ![2,1,0,4,3,0] :=
  useNat rel44 nd25 _ (by decide +kernel) (by rw [lowC284]; decide)
theorem lowW975 : Sufficient (asInt ![1,1,1,23,23,37]) ![2,1,0,5,2,0] :=
  useNat rel419 nd25 _ (by decide +kernel) (by rw [lowC42]; decide)
theorem lowW976 : Sufficient (asInt ![1,1,1,23,23,59]) ![2,1,0,5,2,0] :=
  useNat rel420 nd25 _ (by decide +kernel) (by rw [lowC42]; decide)
theorem lowW977 : Sufficient (asInt ![1,1,1,23,23,47]) ![2,1,0,6,5,2] :=
  useNat rel421 nd27 _ (by decide +kernel) (by rw [lowC49]; decide)
theorem lowW978 : Sufficient (asInt ![1,1,1,25,27,51]) ![2,1,0,2,3,4] :=
  useNat rel422 nd110 _ (by decide +kernel) (by rw [lowC293]; decide)
theorem lowW979 : Sufficient (asInt ![1,1,1,25,43,43]) ![2,1,0,0,6,1] :=
  useNat rel423 nd104 _ (by decide +kernel) (by rw [lowC270]; decide)
theorem lowW980 : Sufficient (asInt ![1,1,1,25,27,51]) ![2,1,0,3,2,4] :=
  useNat rel422 nd110 _ (by decide +kernel) (by rw [lowC290]; decide)
theorem lowW981 : Sufficient (asInt ![1,1,1,25,43,43]) ![2,1,0,0,5,2] :=
  useNat rel423 nd104 _ (by decide +kernel) (by rw [lowC278]; decide)
theorem lowW982 : Sufficient (asInt ![1,1,1,25,51,53]) ![2,1,0,3,4,2] :=
  useNat rel424 nd112 _ (by decide +kernel) (by rw [lowC294]; decide)
theorem lowW983 : Sufficient (asInt ![1,1,1,25,51,51]) ![2,1,0,3,6,4] :=
  useNat rel45 nd28 _ (by decide +kernel) (by rw [lowC295]; decide)
theorem lowW984 : Sufficient (asInt ![1,1,1,25,27,51]) ![2,1,0,4,3,2] :=
  useNat rel422 nd110 _ (by decide +kernel) (by rw [lowC296]; decide)
theorem lowW985 : Sufficient (asInt ![1,1,1,25,25,53]) ![2,1,0,4,3,1] :=
  useNat rel425 nd111 _ (by decide +kernel) (by rw [lowC297]; decide)
theorem lowW986 : Sufficient (asInt ![1,1,1,25,27,51]) ![2,1,0,5,3,1] :=
  useNat rel422 nd110 _ (by decide +kernel) (by rw [lowC298]; decide)
theorem lowW987 : Sufficient (asInt ![1,1,1,25,25,53]) ![2,1,0,5,3,0] :=
  useNat rel425 nd111 _ (by decide +kernel) (by rw [lowC292]; decide)
theorem lowW988 : Sufficient (asInt ![1,1,1,25,25,29]) ![2,1,0,5,2,0] :=
  useNat rel426 nd25 _ (by decide +kernel) (by rw [lowC42]; decide)
theorem lowW989 : Sufficient (asInt ![1,1,1,25,25,29]) ![2,1,0,6,1,0] :=
  useNat rel426 nd25 _ (by decide +kernel) (by rw [lowC43]; decide)
theorem lowW990 : Sufficient (asInt ![1,1,1,27,43,57]) ![2,1,0,3,3,0] :=
  useNat rel427 nd107 _ (by decide +kernel) (by rw [lowC283]; decide)
theorem lowW991 : Sufficient (asInt ![1,1,1,27,43,43]) ![2,1,0,0,4,3] :=
  useNat rel428 nd104 _ (by decide +kernel) (by rw [lowC285]; decide)
theorem lowW992 : Sufficient (asInt ![1,1,1,27,43,43]) ![2,1,0,0,5,2] :=
  useNat rel428 nd104 _ (by decide +kernel) (by rw [lowC278]; decide)
theorem lowW993 : Sufficient (asInt ![1,1,1,27,27,47]) ![2,1,0,5,2,0] :=
  useNat rel429 nd25 _ (by decide +kernel) (by rw [lowC42]; decide)
theorem lowW994 : Sufficient (asInt ![1,1,1,27,27,47]) ![2,1,0,6,1,0] :=
  useNat rel429 nd25 _ (by decide +kernel) (by rw [lowC43]; decide)
theorem lowW995 : Sufficient (asInt ![1,1,1,29,33,33]) ![2,1,0,0,6,1] :=
  useNat rel430 nd104 _ (by decide +kernel) (by rw [lowC270]; decide)
theorem lowW996 : Sufficient (asInt ![1,1,1,29,33,33]) ![2,1,0,0,5,2] :=
  useNat rel430 nd104 _ (by decide +kernel) (by rw [lowC278]; decide)
theorem lowW997 : Sufficient (asInt ![1,1,1,29,43,57]) ![2,1,0,3,3,0] :=
  useNat rel431 nd108 _ (by decide +kernel) (by rw [lowC287]; decide)
theorem lowW998 : Sufficient (asInt ![1,1,1,29,43,43]) ![2,1,0,0,4,3] :=
  useNat rel432 nd104 _ (by decide +kernel) (by rw [lowC285]; decide)
theorem lowW999 : Sufficient (asInt ![1,1,1,29,43,43]) ![2,1,0,0,5,2] :=
  useNat rel432 nd104 _ (by decide +kernel) (by rw [lowC278]; decide)
theorem lowW1000 : Sufficient (asInt ![1,1,1,29,29,41]) ![2,1,0,5,2,0] :=
  useNat rel433 nd25 _ (by decide +kernel) (by rw [lowC42]; decide)
theorem lowW1001 : Sufficient (asInt ![1,1,1,31,45,53]) ![2,1,0,2,3,1] :=
  useNat rel434 nd108 _ (by decide +kernel) (by rw [lowC286]; decide)
theorem lowW1002 : Sufficient (asInt ![1,1,1,31,43,53]) ![2,1,0,3,3,0] :=
  useNat rel435 nd107 _ (by decide +kernel) (by rw [lowC283]; decide)
theorem lowW1003 : Sufficient (asInt ![1,1,1,31,43,43]) ![2,1,0,0,4,3] :=
  useNat rel436 nd104 _ (by decide +kernel) (by rw [lowC285]; decide)
theorem lowW1004 : Sufficient (asInt ![1,1,1,31,43,43]) ![2,1,0,0,5,2] :=
  useNat rel436 nd104 _ (by decide +kernel) (by rw [lowC278]; decide)
theorem lowW1005 : Sufficient (asInt ![1,1,1,31,45,53]) ![2,1,0,3,3,0] :=
  useNat rel434 nd108 _ (by decide +kernel) (by rw [lowC287]; decide)
theorem lowW1006 : Sufficient (asInt ![1,1,1,31,31,35]) ![2,1,0,5,2,0] :=
  useNat rel437 nd25 _ (by decide +kernel) (by rw [lowC42]; decide)
theorem lowW1007 : Sufficient (asInt ![1,1,1,33,43,43]) ![2,1,0,0,5,2] :=
  useNat rel438 nd104 _ (by decide +kernel) (by rw [lowC278]; decide)
theorem lowW1008 : Sufficient (asInt ![1,1,1,35,37,55]) ![2,1,0,3,2,4] :=
  useNat rel439 nd113 _ (by decide +kernel) (by rw [lowC299]; decide)
theorem lowW1009 : Sufficient (asInt ![1,1,1,35,43,43]) ![2,1,0,0,5,2] :=
  useNat rel440 nd104 _ (by decide +kernel) (by rw [lowC278]; decide)
theorem lowW1010 : Sufficient (asInt ![1,1,1,37,43,43]) ![2,1,0,0,5,2] :=
  useNat rel441 nd104 _ (by decide +kernel) (by rw [lowC278]; decide)
theorem lowW1011 : Sufficient (asInt ![1,1,1,39,43,43]) ![2,1,0,1,5,2] :=
  useNat rel442 nd114 _ (by decide +kernel) (by rw [lowC300]; decide)
theorem lowW1012 : Sufficient (asInt ![1,1,41,41,43,45]) ![1,2,3,2,5,2] :=
  useNat rel314 nd96 _ (by decide +kernel) (by rw [lowC301]; decide)
theorem lowW1013 : Sufficient (asInt ![1,1,1,3,29,29]) ![2,3,1,2,3,2] :=
  useNat rel443 nd98 _ (by decide +kernel) (by rw [lowC302]; decide)
theorem lowW1014 : Sufficient (asInt ![1,1,1,3,31,31]) ![2,3,1,2,4,1] :=
  useNat rel316 nd98 _ (by decide +kernel) (by rw [lowC303]; decide)
theorem lowW1015 : Sufficient (asInt ![1,1,1,3,39,39]) ![2,3,1,2,3,2] :=
  useNat rel444 nd98 _ (by decide +kernel) (by rw [lowC302]; decide)
theorem lowW1016 : Sufficient (asInt ![1,1,1,3,41,41]) ![2,3,1,2,3,2] :=
  useNat rel445 nd98 _ (by decide +kernel) (by rw [lowC302]; decide)
theorem lowW1017 : Sufficient (asInt ![1,1,1,3,43,43]) ![2,3,1,2,4,1] :=
  useNat rel319 nd98 _ (by decide +kernel) (by rw [lowC303]; decide)
theorem lowW1018 : Sufficient (asInt ![1,1,1,3,61,61]) ![2,3,1,3,3,2] :=
  useNat rel446 nd115 _ (by decide +kernel) (by rw [lowC304]; decide)
theorem lowW1019 : Sufficient (asInt ![1,1,1,3,5,7]) ![2,3,1,4,3,3] :=
  useNat rel447 nd116 _ (by decide +kernel) (by rw [lowC305]; decide)
theorem lowW1020 : Sufficient (asInt ![1,1,1,3,3,9]) ![2,3,1,4,3,0] :=
  useNat rel321 nd101 _ (by decide +kernel) (by rw [lowC306]; decide)
theorem lowW1021 : Sufficient (asInt ![1,1,1,5,5,29]) ![2,3,0,3,2,0] :=
  useNat rel448 nd25 _ (by decide +kernel) (by rw [lowC307]; decide)
theorem lowW1022 : Sufficient (asInt ![1,1,1,5,5,31]) ![2,3,0,3,2,0] :=
  useNat rel449 nd25 _ (by decide +kernel) (by rw [lowC307]; decide)
theorem lowW1023 : Sufficient (asInt ![1,1,1,5,5,35]) ![2,3,0,3,2,0] :=
  useNat rel450 nd25 _ (by decide +kernel) (by rw [lowC307]; decide)
theorem lowW1024 : Sufficient (asInt ![1,1,1,5,5,37]) ![2,3,0,3,2,0] :=
  useNat rel451 nd25 _ (by decide +kernel) (by rw [lowC307]; decide)
theorem lowW1025 : Sufficient (asInt ![1,1,1,5,5,39]) ![2,3,0,3,2,0] :=
  useNat rel452 nd25 _ (by decide +kernel) (by rw [lowC307]; decide)
theorem lowW1026 : Sufficient (asInt ![1,1,1,5,5,41]) ![2,3,0,3,2,0] :=
  useNat rel453 nd25 _ (by decide +kernel) (by rw [lowC307]; decide)
theorem lowW1027 : Sufficient (asInt ![1,1,1,5,5,43]) ![2,3,0,3,2,0] :=
  useNat rel454 nd25 _ (by decide +kernel) (by rw [lowC307]; decide)
theorem lowW1028 : Sufficient (asInt ![1,1,1,5,5,55]) ![2,3,0,3,2,0] :=
  useNat rel455 nd25 _ (by decide +kernel) (by rw [lowC307]; decide)
theorem lowW1029 : Sufficient (asInt ![1,1,1,5,5,61]) ![2,3,0,3,2,0] :=
  useNat rel456 nd25 _ (by decide +kernel) (by rw [lowC307]; decide)
theorem lowW1030 : Sufficient (asInt ![1,1,1,5,5,9]) ![2,3,1,4,3,3] :=
  useNat rel334 nd26 _ (by decide +kernel) (by rw [lowC60]; decide)
theorem lowW1031 : Sufficient (asInt ![1,1,1,5,5,11]) ![2,3,1,4,3,3] :=
  useNat rel335 nd27 _ (by decide +kernel) (by rw [lowC64]; decide)
theorem lowW1032 : Sufficient (asInt ![1,1,1,5,5,15]) ![2,3,0,4,1,0] :=
  useNat rel333 nd25 _ (by decide +kernel) (by rw [lowC58]; decide)
theorem lowW1033 : Sufficient (asInt ![1,1,1,7,7,37]) ![2,3,0,3,2,0] :=
  useNat rel457 nd25 _ (by decide +kernel) (by rw [lowC307]; decide)
theorem lowW1034 : Sufficient (asInt ![1,1,1,7,7,39]) ![2,3,0,3,2,0] :=
  useNat rel458 nd25 _ (by decide +kernel) (by rw [lowC307]; decide)
theorem lowW1035 : Sufficient (asInt ![1,1,1,7,7,43]) ![2,3,0,3,2,0] :=
  useNat rel459 nd25 _ (by decide +kernel) (by rw [lowC307]; decide)
theorem lowW1036 : Sufficient (asInt ![1,1,1,7,7,45]) ![2,3,0,3,2,0] :=
  useNat rel460 nd25 _ (by decide +kernel) (by rw [lowC307]; decide)
theorem lowW1037 : Sufficient (asInt ![1,1,1,7,7,13]) ![2,3,1,4,3,3] :=
  useNat rel344 nd26 _ (by decide +kernel) (by rw [lowC60]; decide)
theorem lowW1038 : Sufficient (asInt ![1,1,1,7,7,15]) ![2,3,1,4,3,3] :=
  useNat rel345 nd27 _ (by decide +kernel) (by rw [lowC64]; decide)
theorem lowW1039 : Sufficient (asInt ![1,1,1,7,7,21]) ![2,3,0,4,1,0] :=
  useNat rel343 nd25 _ (by decide +kernel) (by rw [lowC58]; decide)
theorem lowW1040 : Sufficient (asInt ![1,1,1,9,9,33]) ![2,3,0,3,2,0] :=
  useNat rel461 nd25 _ (by decide +kernel) (by rw [lowC307]; decide)
theorem lowW1041 : Sufficient (asInt ![1,1,1,9,9,35]) ![2,3,0,3,2,0] :=
  useNat rel462 nd25 _ (by decide +kernel) (by rw [lowC307]; decide)
theorem lowW1042 : Sufficient (asInt ![1,1,1,9,9,49]) ![2,3,0,3,2,0] :=
  useNat rel463 nd25 _ (by decide +kernel) (by rw [lowC307]; decide)
theorem lowW1043 : Sufficient (asInt ![1,1,1,9,9,19]) ![2,3,1,4,3,3] :=
  useNat rel352 nd27 _ (by decide +kernel) (by rw [lowC64]; decide)
theorem lowW1044 : Sufficient (asInt ![1,1,1,9,9,27]) ![2,3,0,4,1,0] :=
  useNat rel350 nd25 _ (by decide +kernel) (by rw [lowC58]; decide)
theorem lowW1045 : Sufficient (asInt ![1,1,1,11,11,35]) ![2,3,0,3,2,0] :=
  useNat rel464 nd25 _ (by decide +kernel) (by rw [lowC307]; decide)
theorem lowW1046 : Sufficient (asInt ![1,1,1,11,11,27]) ![2,3,0,3,2,0] :=
  useNat rel465 nd25 _ (by decide +kernel) (by rw [lowC307]; decide)
theorem lowW1047 : Sufficient (asInt ![1,1,1,11,11,31]) ![2,3,0,3,2,0] :=
  useNat rel466 nd25 _ (by decide +kernel) (by rw [lowC307]; decide)
theorem lowW1048 : Sufficient (asInt ![1,1,1,11,11,43]) ![2,3,0,3,2,0] :=
  useNat rel41 nd25 _ (by decide +kernel) (by rw [lowC307]; decide)
theorem lowW1049 : Sufficient (asInt ![1,1,1,11,11,33]) ![2,3,0,4,1,0] :=
  useNat rel363 nd25 _ (by decide +kernel) (by rw [lowC58]; decide)
theorem lowW1050 : Sufficient (asInt ![1,1,1,13,13,29]) ![2,3,1,3,2,0] :=
  useNat rel467 nd111 _ (by decide +kernel) (by rw [lowC308]; decide)
theorem lowW1051 : Sufficient (asInt ![1,1,1,13,13,33]) ![2,3,0,3,2,0] :=
  useNat rel468 nd25 _ (by decide +kernel) (by rw [lowC307]; decide)
theorem lowW1052 : Sufficient (asInt ![1,1,1,13,13,47]) ![2,3,0,3,2,0] :=
  useNat rel469 nd25 _ (by decide +kernel) (by rw [lowC307]; decide)
theorem lowW1053 : Sufficient (asInt ![1,1,1,13,13,25]) ![2,3,1,4,3,3] :=
  useNat rel377 nd26 _ (by decide +kernel) (by rw [lowC60]; decide)
theorem lowW1054 : Sufficient (asInt ![1,1,1,15,15,27]) ![2,3,1,3,2,0] :=
  useNat rel470 nd117 _ (by decide +kernel) (by rw [lowC309]; decide)
theorem lowW1055 : Sufficient (asInt ![1,1,1,15,15,43]) ![2,3,0,3,2,0] :=
  useNat rel471 nd25 _ (by decide +kernel) (by rw [lowC307]; decide)
theorem lowW1056 : Sufficient (asInt ![1,1,1,15,15,29]) ![2,3,1,4,3,3] :=
  useNat rel384 nd26 _ (by decide +kernel) (by rw [lowC60]; decide)
theorem lowW1057 : Sufficient (asInt ![1,1,1,15,15,45]) ![2,3,0,4,1,0] :=
  useNat rel383 nd25 _ (by decide +kernel) (by rw [lowC58]; decide)
theorem lowW1058 : Sufficient (asInt ![1,1,1,19,19,55]) ![2,3,0,3,2,0] :=
  useNat rel472 nd25 _ (by decide +kernel) (by rw [lowC307]; decide)
theorem lowW1059 : Sufficient (asInt ![1,1,1,21,21,31]) ![2,3,0,3,2,0] :=
  useNat rel473 nd25 _ (by decide +kernel) (by rw [lowC307]; decide)
theorem lowW1060 : Sufficient (asInt ![1,3,41,41,43,43]) ![0,0,2,1,7,3] :=
  useNat rel474 nd118 _ (by decide +kernel) (by rw [lowC310]; decide)
theorem lowW1061 : Sufficient (asInt ![1,3,41,41,41,43]) ![0,0,3,2,1,6] :=
  useNat rel475 nd119 _ (by decide +kernel) (by rw [lowC311]; decide)
theorem lowW1062 : Sufficient (asInt ![1,3,3,5,63,63]) ![0,1,0,1,6,4] :=
  useNat rel476 nd120 _ (by decide +kernel) (by rw [lowC312]; decide)
theorem lowW1063 : Sufficient (asInt ![1,3,3,29,33,33]) ![0,1,0,1,5,1] :=
  useNat rel477 nd121 _ (by decide +kernel) (by rw [lowC313]; decide)
theorem lowW1064 : Sufficient (asInt ![1,3,3,31,31,31]) ![0,1,0,6,3,0] :=
  useNat rel478 nd122 _ (by decide +kernel) (by rw [lowC314]; decide)
theorem lowW1065 : Sufficient (asInt ![1,3,3,39,43,43]) ![0,1,0,1,7,1] :=
  useNat rel479 nd123 _ (by decide +kernel) (by rw [lowC315]; decide)
theorem lowW1066 : Sufficient (asInt ![1,3,3,39,39,43]) ![0,1,0,3,2,3] :=
  useNat rel480 nd124 _ (by decide +kernel) (by rw [lowC316]; decide)
theorem lowW1067 : Sufficient (asInt ![1,3,3,41,43,43]) ![0,1,0,1,7,2] :=
  useNat rel481 nd125 _ (by decide +kernel) (by rw [lowC317]; decide)
theorem lowW1068 : Sufficient (asInt ![1,3,3,41,41,43]) ![0,1,0,2,1,6] :=
  useNat rel482 nd126 _ (by decide +kernel) (by rw [lowC318]; decide)
theorem lowW1069 : Sufficient (asInt ![1,3,3,41,41,43]) ![0,1,0,3,2,4] :=
  useNat rel482 nd126 _ (by decide +kernel) (by rw [lowC319]; decide)
theorem lowW1070 : Sufficient (asInt ![1,3,3,3,63,63]) ![0,2,1,0,7,6] :=
  useNat rel483 nd127 _ (by decide +kernel) (by rw [lowC320]; decide)
theorem lowW1071 : Sufficient (asInt ![1,3,3,5,61,63]) ![0,2,1,1,3,5] :=
  useNat rel484 nd128 _ (by decide +kernel) (by rw [lowC321]; decide)
theorem lowW1072 : Sufficient (asInt ![1,3,3,3,39,43]) ![0,2,1,0,0,6] :=
  useNat rel485 nd129 _ (by decide +kernel) (by rw [lowC322]; decide)
theorem lowW1073 : Sufficient (asInt ![1,3,3,3,39,43]) ![0,2,1,0,1,5] :=
  useNat rel485 nd129 _ (by decide +kernel) (by rw [lowC323]; decide)
theorem lowW1074 : Sufficient (asInt ![1,3,3,3,63,63]) ![0,3,2,1,6,4] :=
  useNat rel483 nd127 _ (by decide +kernel) (by rw [lowC324]; decide)
theorem lowW1075 : Sufficient (asInt ![1,3,3,3,5,61]) ![0,3,2,0,1,0] :=
  useNat rel486 nd41 _ (by decide +kernel) (by rw [lowC95]; decide)
theorem lowW1076 : Sufficient (asInt ![1,3,3,3,39,43]) ![0,3,2,0,0,4] :=
  useNat rel485 nd129 _ (by decide +kernel) (by rw [lowC325]; decide)
theorem lowW1077 : Sufficient (asInt ![1,3,3,3,39,43]) ![0,3,2,0,1,3] :=
  useNat rel485 nd129 _ (by decide +kernel) (by rw [lowC326]; decide)
theorem lowW1078 : Sufficient (asInt ![1,3,3,3,3,9]) ![0,5,4,2,1,1] :=
  useNat rel487 nd37 _ (by decide +kernel) (by rw [lowC81]; decide)
theorem lowW1079 : Sufficient (asInt ![1,3,3,3,3,5]) ![0,6,5,4,3,1] :=
  useNat rel488 nd130 _ (by decide +kernel) (by rw [lowC327]; decide)
theorem lowW1080 : Sufficient (asInt ![1,5,5,29,33,33]) ![0,1,0,1,5,1] :=
  useNat rel489 nd131 _ (by decide +kernel) (by rw [lowC328]; decide)
theorem lowW1081 : Sufficient (asInt ![1,5,5,31,31,31]) ![0,1,0,6,3,0] :=
  useNat rel490 nd122 _ (by decide +kernel) (by rw [lowC314]; decide)
theorem lowW1082 : Sufficient (asInt ![1,5,5,35,41,41]) ![0,1,0,1,6,1] :=
  useNat rel491 nd132 _ (by decide +kernel) (by rw [lowC329]; decide)
theorem lowW1083 : Sufficient (asInt ![1,5,5,37,41,41]) ![0,1,0,1,6,1] :=
  useNat rel492 nd133 _ (by decide +kernel) (by rw [lowC330]; decide)
theorem lowW1084 : Sufficient (asInt ![1,5,5,37,37,43]) ![0,1,0,3,2,3] :=
  useNat rel493 nd124 _ (by decide +kernel) (by rw [lowC316]; decide)
theorem lowW1085 : Sufficient (asInt ![1,5,5,39,43,43]) ![0,1,0,1,5,1] :=
  useNat rel494 nd131 _ (by decide +kernel) (by rw [lowC328]; decide)
theorem lowW1086 : Sufficient (asInt ![1,5,5,5,11,55]) ![0,3,2,0,1,0] :=
  useNat rel495 nd51 _ (by decide +kernel) (by rw [lowC118]; decide)
theorem lowW1087 : Sufficient (asInt ![1,5,5,5,37,43]) ![0,3,2,0,1,3] :=
  useNat rel496 nd129 _ (by decide +kernel) (by rw [lowC326]; decide)
theorem lowW1088 : Sufficient (asInt ![1,7,7,35,35,43]) ![0,1,0,3,2,3] :=
  useNat rel497 nd124 _ (by decide +kernel) (by rw [lowC316]; decide)
theorem lowW1089 : Sufficient (asInt ![1,7,7,37,43,43]) ![0,1,0,1,5,1] :=
  useNat rel498 nd131 _ (by decide +kernel) (by rw [lowC328]; decide)
theorem lowW1090 : Sufficient (asInt ![1,7,7,37,37,45]) ![0,1,0,3,2,2] :=
  useNat rel499 nd134 _ (by decide +kernel) (by rw [lowC331]; decide)
theorem lowW1091 : Sufficient (asInt ![1,7,7,39,39,45]) ![0,1,0,3,2,2] :=
  useNat rel500 nd135 _ (by decide +kernel) (by rw [lowC332]; decide)
theorem lowW1092 : Sufficient (asInt ![1,7,7,7,13,55]) ![0,3,2,0,1,0] :=
  useNat rel501 nd41 _ (by decide +kernel) (by rw [lowC95]; decide)
theorem lowW1093 : Sufficient (asInt ![1,7,7,7,15,45]) ![0,3,2,0,1,0] :=
  useNat rel502 nd51 _ (by decide +kernel) (by rw [lowC118]; decide)
theorem lowW1094 : Sufficient (asInt ![1,7,7,7,35,43]) ![0,3,2,0,1,3] :=
  useNat rel503 nd129 _ (by decide +kernel) (by rw [lowC326]; decide)
theorem lowW1095 : Sufficient (asInt ![1,9,9,11,49,49]) ![0,1,0,1,3,0] :=
  useNat rel504 nd136 _ (by decide +kernel) (by rw [lowC333]; decide)
theorem lowW1096 : Sufficient (asInt ![1,9,9,19,49,49]) ![0,1,0,1,3,2] :=
  useNat rel505 nd137 _ (by decide +kernel) (by rw [lowC334]; decide)
theorem lowW1097 : Sufficient (asInt ![1,9,9,33,33,43]) ![0,1,0,3,2,3] :=
  useNat rel506 nd124 _ (by decide +kernel) (by rw [lowC316]; decide)
theorem lowW1098 : Sufficient (asInt ![1,9,9,35,43,43]) ![0,1,0,1,5,1] :=
  useNat rel507 nd131 _ (by decide +kernel) (by rw [lowC328]; decide)
theorem lowW1099 : Sufficient (asInt ![1,9,9,9,49,59]) ![0,2,1,0,3,3] :=
  useNat rel508 nd129 _ (by decide +kernel) (by rw [lowC335]; decide)
theorem lowW1100 : Sufficient (asInt ![1,9,9,9,49,59]) ![0,2,1,0,2,4] :=
  useNat rel508 nd129 _ (by decide +kernel) (by rw [lowC336]; decide)
theorem lowW1101 : Sufficient (asInt ![1,9,9,9,17,51]) ![0,3,2,0,1,0] :=
  useNat rel509 nd41 _ (by decide +kernel) (by rw [lowC95]; decide)
theorem lowW1102 : Sufficient (asInt ![1,9,9,9,17,43]) ![0,3,2,1,1,0] :=
  useNat rel510 nd138 _ (by decide +kernel) (by rw [lowC337]; decide)
theorem lowW1103 : Sufficient (asInt ![1,9,9,9,49,59]) ![0,3,2,0,2,2] :=
  useNat rel508 nd129 _ (by decide +kernel) (by rw [lowC338]; decide)
theorem lowW1104 : Sufficient (asInt ![1,9,9,9,19,49]) ![0,3,2,0,1,0] :=
  useNat rel511 nd51 _ (by decide +kernel) (by rw [lowC118]; decide)
theorem lowW1105 : Sufficient (asInt ![1,9,9,9,19,39]) ![0,3,2,0,1,0] :=
  useNat rel512 nd51 _ (by decide +kernel) (by rw [lowC118]; decide)
theorem lowW1106 : Sufficient (asInt ![1,9,9,9,25,25]) ![0,2,3,0,3,2] :=
  useNat rel513 nd31 _ (by decide +kernel) (by rw [lowC73]; decide)
theorem lowW1107 : Sufficient (asInt ![1,9,9,9,27,37]) ![0,3,2,1,3,1] :=
  useNat rel514 nd139 _ (by decide +kernel) (by rw [lowC339]; decide)
theorem lowW1108 : Sufficient (asInt ![1,9,9,9,33,43]) ![0,3,2,0,1,3] :=
  useNat rel515 nd129 _ (by decide +kernel) (by rw [lowC326]; decide)
theorem lowW1109 : Sufficient (asInt ![1,9,9,9,37,37]) ![0,2,3,0,3,2] :=
  useNat rel516 nd31 _ (by decide +kernel) (by rw [lowC73]; decide)
theorem lowW1110 : Sufficient (asInt ![1,11,23,23,23,59]) ![0,0,2,1,0,2] :=
  useNat rel517 nd140 _ (by decide +kernel) (by rw [lowC340]; decide)
theorem lowW1111 : Sufficient (asInt ![1,11,23,23,23,35]) ![0,0,3,2,1,6] :=
  useNat rel518 nd141 _ (by decide +kernel) (by rw [lowC341]; decide)
theorem lowW1112 : Sufficient (asInt ![1,11,11,23,35,35]) ![0,1,0,1,7,2] :=
  useNat rel519 nd142 _ (by decide +kernel) (by rw [lowC342]; decide)
theorem lowW1113 : Sufficient (asInt ![1,11,11,23,35,35]) ![0,1,0,2,6,2] :=
  useNat rel519 nd142 _ (by decide +kernel) (by rw [lowC343]; decide)
theorem lowW1114 : Sufficient (asInt ![1,11,11,23,35,35]) ![0,1,0,2,7,1] :=
  useNat rel519 nd142 _ (by decide +kernel) (by rw [lowC344]; decide)
theorem lowW1115 : Sufficient (asInt ![1,11,11,23,23,59]) ![0,1,0,3,2,1] :=
  useNat rel520 nd143 _ (by decide +kernel) (by rw [lowC345]; decide)
theorem lowW1116 : Sufficient (asInt ![1,11,11,23,23,35]) ![0,1,0,3,2,6] :=
  useNat rel521 nd144 _ (by decide +kernel) (by rw [lowC346]; decide)
theorem lowW1117 : Sufficient (asInt ![1,11,11,27,39,39]) ![0,1,0,1,6,1] :=
  useNat rel522 nd132 _ (by decide +kernel) (by rw [lowC329]; decide)
theorem lowW1118 : Sufficient (asInt ![1,11,11,29,39,39]) ![0,1,0,1,6,1] :=
  useNat rel523 nd133 _ (by decide +kernel) (by rw [lowC330]; decide)
theorem lowW1119 : Sufficient (asInt ![1,11,11,29,29,29]) ![0,1,0,6,3,0] :=
  useNat rel524 nd122 _ (by decide +kernel) (by rw [lowC314]; decide)
theorem lowW1120 : Sufficient (asInt ![1,11,11,31,31,43]) ![0,1,0,3,2,3] :=
  useNat rel525 nd124 _ (by decide +kernel) (by rw [lowC316]; decide)
theorem lowW1121 : Sufficient (asInt ![1,11,11,33,43,43]) ![0,1,0,1,5,1] :=
  useNat rel526 nd131 _ (by decide +kernel) (by rw [lowC328]; decide)
theorem lowW1122 : Sufficient (asInt ![1,11,11,11,35,35]) ![0,2,1,0,6,1] :=
  useNat rel88 nd31 _ (by decide +kernel) (by rw [lowC91]; decide)
theorem lowW1123 : Sufficient (asInt ![1,11,11,11,35,35]) ![0,2,1,0,7,0] :=
  useNat rel88 nd31 _ (by decide +kernel) (by rw [lowC92]; decide)
theorem lowW1124 : Sufficient (asInt ![1,11,11,11,35,35]) ![0,2,1,0,5,2] :=
  useNat rel88 nd31 _ (by decide +kernel) (by rw [lowC90]; decide)
theorem lowW1125 : Sufficient (asInt ![1,11,11,11,23,59]) ![0,2,1,0,3,0] :=
  useNat rel527 nd51 _ (by decide +kernel) (by rw [lowC347]; decide)
theorem lowW1126 : Sufficient (asInt ![1,11,11,11,23,35]) ![0,2,1,0,3,6] :=
  useNat rel83 nd34 _ (by decide +kernel) (by rw [lowC348]; decide)
theorem lowW1127 : Sufficient (asInt ![1,11,11,11,31,43]) ![0,2,1,0,0,6] :=
  useNat rel528 nd129 _ (by decide +kernel) (by rw [lowC322]; decide)
theorem lowW1128 : Sufficient (asInt ![1,11,11,11,43,43]) ![0,2,1,0,7,0] :=
  useNat rel90 nd31 _ (by decide +kernel) (by rw [lowC92]; decide)
theorem lowW1129 : Sufficient (asInt ![1,11,11,11,21,49]) ![0,3,2,0,1,0] :=
  useNat rel529 nd41 _ (by decide +kernel) (by rw [lowC95]; decide)
theorem lowW1130 : Sufficient (asInt ![1,11,11,11,21,43]) ![0,3,2,1,2,1] :=
  useNat rel530 nd145 _ (by decide +kernel) (by rw [lowC349]; decide)
theorem lowW1131 : Sufficient (asInt ![1,11,11,11,23,35]) ![0,3,2,1,1,5] :=
  useNat rel83 nd34 _ (by decide +kernel) (by rw [lowC350]; decide)
theorem lowW1132 : Sufficient (asInt ![1,11,11,11,23,35]) ![0,3,2,1,2,4] :=
  useNat rel83 nd34 _ (by decide +kernel) (by rw [lowC351]; decide)
theorem lowW1133 : Sufficient (asInt ![1,11,11,11,23,47]) ![0,3,2,0,1,0] :=
  useNat rel531 nd51 _ (by decide +kernel) (by rw [lowC118]; decide)
theorem lowW1134 : Sufficient (asInt ![1,11,11,11,23,59]) ![0,3,2,0,1,0] :=
  useNat rel527 nd51 _ (by decide +kernel) (by rw [lowC118]; decide)
theorem lowW1135 : Sufficient (asInt ![1,11,11,11,31,43]) ![0,3,2,0,0,4] :=
  useNat rel528 nd129 _ (by decide +kernel) (by rw [lowC325]; decide)
theorem lowW1136 : Sufficient (asInt ![1,11,11,11,31,43]) ![0,3,2,0,1,3] :=
  useNat rel528 nd129 _ (by decide +kernel) (by rw [lowC326]; decide)
theorem lowW1137 : Sufficient (asInt ![1,11,11,11,33,43]) ![0,3,2,1,0,4] :=
  useNat rel87 nd35 _ (by decide +kernel) (by rw [lowC352]; decide)
theorem lowW1138 : Sufficient (asInt ![1,11,11,11,11,21]) ![0,6,5,4,3,1] :=
  useNat rel532 nd130 _ (by decide +kernel) (by rw [lowC327]; decide)
theorem lowW1139 : Sufficient (asInt ![1,13,23,23,23,35]) ![0,0,2,1,0,6] :=
  useNat rel533 nd146 _ (by decide +kernel) (by rw [lowC353]; decide)
theorem lowW1140 : Sufficient (asInt ![1,13,23,23,23,35]) ![0,0,3,2,0,4] :=
  useNat rel533 nd146 _ (by decide +kernel) (by rw [lowC354]; decide)
theorem lowW1141 : Sufficient (asInt ![1,13,29,29,29,43]) ![0,0,2,1,0,6] :=
  useNat rel534 nd147 _ (by decide +kernel) (by rw [lowC355]; decide)
theorem lowW1142 : Sufficient (asInt ![1,13,29,29,29,43]) ![0,0,3,2,0,4] :=
  useNat rel534 nd147 _ (by decide +kernel) (by rw [lowC356]; decide)
theorem lowW1143 : Sufficient (asInt ![1,13,13,15,43,43]) ![0,1,0,1,3,0] :=
  useNat rel535 nd136 _ (by decide +kernel) (by rw [lowC333]; decide)
theorem lowW1144 : Sufficient (asInt ![1,13,13,15,15,43]) ![0,1,0,2,1,2] :=
  useNat rel536 nd148 _ (by decide +kernel) (by rw [lowC357]; decide)
theorem lowW1145 : Sufficient (asInt ![1,13,13,15,15,43]) ![0,1,0,3,2,0] :=
  useNat rel536 nd148 _ (by decide +kernel) (by rw [lowC358]; decide)
theorem lowW1146 : Sufficient (asInt ![1,13,13,23,35,35]) ![0,1,0,1,5,1] :=
  useNat rel537 nd131 _ (by decide +kernel) (by rw [lowC328]; decide)
theorem lowW1147 : Sufficient (asInt ![1,13,13,23,23,35]) ![0,1,0,2,1,4] :=
  useNat rel538 nd135 _ (by decide +kernel) (by rw [lowC359]; decide)
theorem lowW1148 : Sufficient (asInt ![1,13,13,23,23,35]) ![0,1,0,3,2,2] :=
  useNat rel538 nd135 _ (by decide +kernel) (by rw [lowC332]; decide)
theorem lowW1149 : Sufficient (asInt ![1,13,13,27,43,43]) ![0,1,0,1,3,2] :=
  useNat rel539 nd137 _ (by decide +kernel) (by rw [lowC334]; decide)
theorem lowW1150 : Sufficient (asInt ![1,13,13,29,43,43]) ![0,1,0,1,7,1] :=
  useNat rel540 nd123 _ (by decide +kernel) (by rw [lowC315]; decide)
theorem lowW1151 : Sufficient (asInt ![1,13,13,29,29,43]) ![0,1,0,2,1,5] :=
  useNat rel541 nd124 _ (by decide +kernel) (by rw [lowC360]; decide)
theorem lowW1152 : Sufficient (asInt ![1,13,13,29,29,43]) ![0,1,0,3,2,3] :=
  useNat rel541 nd124 _ (by decide +kernel) (by rw [lowC316]; decide)
theorem lowW1153 : Sufficient (asInt ![1,13,13,29,29,29]) ![0,1,0,6,3,0] :=
  useNat rel542 nd122 _ (by decide +kernel) (by rw [lowC314]; decide)
theorem lowW1154 : Sufficient (asInt ![1,13,13,31,43,43]) ![0,1,0,1,5,1] :=
  useNat rel543 nd131 _ (by decide +kernel) (by rw [lowC328]; decide)
theorem lowW1155 : Sufficient (asInt ![1,13,13,33,33,47]) ![0,1,0,3,2,2] :=
  useNat rel544 nd134 _ (by decide +kernel) (by rw [lowC331]; decide)
theorem lowW1156 : Sufficient (asInt ![1,13,13,35,35,47]) ![0,1,0,3,2,2] :=
  useNat rel545 nd135 _ (by decide +kernel) (by rw [lowC332]; decide)
theorem lowW1157 : Sufficient (asInt ![1,13,13,13,43,57]) ![0,2,1,0,2,4] :=
  useNat rel546 nd129 _ (by decide +kernel) (by rw [lowC336]; decide)
theorem lowW1158 : Sufficient (asInt ![1,13,13,13,43,57]) ![0,2,1,0,3,3] :=
  useNat rel546 nd129 _ (by decide +kernel) (by rw [lowC335]; decide)
theorem lowW1159 : Sufficient (asInt ![1,13,13,13,25,51]) ![0,3,2,1,2,1] :=
  useNat rel547 nd145 _ (by decide +kernel) (by rw [lowC349]; decide)
theorem lowW1160 : Sufficient (asInt ![1,13,13,13,27,43]) ![0,3,2,0,1,0] :=
  useNat rel548 nd51 _ (by decide +kernel) (by rw [lowC118]; decide)
theorem lowW1161 : Sufficient (asInt ![1,13,13,13,29,43]) ![0,3,2,0,1,3] :=
  useNat rel549 nd129 _ (by decide +kernel) (by rw [lowC326]; decide)
theorem lowW1162 : Sufficient (asInt ![1,13,13,13,13,39]) ![0,4,3,2,1,3] :=
  useNat rel550 nd37 _ (by decide +kernel) (by rw [lowC80]; decide)
theorem lowW1163 : Sufficient (asInt ![1,13,13,13,13,51]) ![0,4,3,2,1,0] :=
  useNat rel551 nd36 _ (by decide +kernel) (by rw [lowC79]; decide)
theorem lowW1164 : Sufficient (asInt ![1,13,13,13,13,39]) ![0,5,4,2,1,1] :=
  useNat rel550 nd37 _ (by decide +kernel) (by rw [lowC81]; decide)
theorem lowW1165 : Sufficient (asInt ![1,13,13,13,13,39]) ![0,6,5,1,0,1] :=
  useNat rel550 nd37 _ (by decide +kernel) (by rw [lowC83]; decide)
theorem lowW1166 : Sufficient (asInt ![1,13,13,13,13,25]) ![0,6,5,4,3,1] :=
  useNat rel552 nd130 _ (by decide +kernel) (by rw [lowC327]; decide)
theorem lowW1167 : Sufficient (asInt ![1,15,29,43,43,43]) ![0,0,0,5,4,1] :=
  useNat rel553 nd149 _ (by decide +kernel) (by rw [lowC361]; decide)
theorem lowW1168 : Sufficient (asInt ![1,15,29,43,43,43]) ![0,0,0,6,3,1] :=
  useNat rel553 nd149 _ (by decide +kernel) (by rw [lowC362]; decide)
theorem lowW1169 : Sufficient (asInt ![1,15,29,43,43,43]) ![0,0,0,7,2,1] :=
  useNat rel553 nd149 _ (by decide +kernel) (by rw [lowC363]; decide)
theorem lowW1170 : Sufficient (asInt ![1,15,29,29,43,57]) ![0,0,1,0,4,7] :=
  useNat rel554 nd150 _ (by decide +kernel) (by rw [lowC364]; decide)
theorem lowW1171 : Sufficient (asInt ![1,15,29,29,43,57]) ![0,0,1,0,5,6] :=
  useNat rel554 nd150 _ (by decide +kernel) (by rw [lowC365]; decide)
theorem lowW1172 : Sufficient (asInt ![1,15,29,29,43,43]) ![0,0,1,0,6,4] :=
  useNat rel555 nd151 _ (by decide +kernel) (by rw [lowC366]; decide)
theorem lowW1173 : Sufficient (asInt ![1,15,29,29,43,43]) ![0,0,1,0,7,3] :=
  useNat rel555 nd151 _ (by decide +kernel) (by rw [lowC367]; decide)
theorem lowW1174 : Sufficient (asInt ![1,15,29,29,29,57]) ![0,0,2,1,0,4] :=
  useNat rel556 nd152 _ (by decide +kernel) (by rw [lowC368]; decide)
theorem lowW1175 : Sufficient (asInt ![1,15,29,29,43,43]) ![0,0,2,1,7,1] :=
  useNat rel555 nd151 _ (by decide +kernel) (by rw [lowC369]; decide)
theorem lowW1176 : Sufficient (asInt ![1,15,29,29,29,57]) ![0,0,3,2,1,1] :=
  useNat rel556 nd152 _ (by decide +kernel) (by rw [lowC370]; decide)
theorem lowW1177 : Sufficient (asInt ![1,15,29,29,29,43]) ![0,0,3,2,1,6] :=
  useNat rel557 nd153 _ (by decide +kernel) (by rw [lowC371]; decide)
theorem lowW1178 : Sufficient (asInt ![1,15,15,27,27,43]) ![0,1,0,3,2,3] :=
  useNat rel558 nd124 _ (by decide +kernel) (by rw [lowC316]; decide)
theorem lowW1179 : Sufficient (asInt ![1,15,15,43,43,57]) ![0,1,0,4,3,3] :=
  useNat rel559 nd154 _ (by decide +kernel) (by rw [lowC372]; decide)
theorem lowW1180 : Sufficient (asInt ![1,15,15,29,43,57]) ![0,1,0,1,3,6] :=
  useNat rel560 nd155 _ (by decide +kernel) (by rw [lowC373]; decide)
theorem lowW1181 : Sufficient (asInt ![1,15,15,29,43,57]) ![0,1,0,1,4,5] :=
  useNat rel560 nd155 _ (by decide +kernel) (by rw [lowC374]; decide)
theorem lowW1182 : Sufficient (asInt ![1,15,15,29,43,43]) ![0,1,0,1,5,4] :=
  useNat rel561 nd156 _ (by decide +kernel) (by rw [lowC375]; decide)
theorem lowW1183 : Sufficient (asInt ![1,15,15,29,43,43]) ![0,1,0,1,6,3] :=
  useNat rel561 nd156 _ (by decide +kernel) (by rw [lowC376]; decide)
theorem lowW1184 : Sufficient (asInt ![1,15,15,29,43,43]) ![0,1,0,1,7,2] :=
  useNat rel561 nd156 _ (by decide +kernel) (by rw [lowC377]; decide)
theorem lowW1185 : Sufficient (asInt ![1,15,15,29,43,57]) ![0,1,0,2,2,6] :=
  useNat rel560 nd155 _ (by decide +kernel) (by rw [lowC378]; decide)
theorem lowW1186 : Sufficient (asInt ![1,15,15,29,43,57]) ![0,1,0,2,4,4] :=
  useNat rel560 nd155 _ (by decide +kernel) (by rw [lowC379]; decide)
theorem lowW1187 : Sufficient (asInt ![1,15,15,29,43,43]) ![0,1,0,2,5,3] :=
  useNat rel561 nd156 _ (by decide +kernel) (by rw [lowC380]; decide)
theorem lowW1188 : Sufficient (asInt ![1,15,15,29,43,43]) ![0,1,0,2,6,2] :=
  useNat rel561 nd156 _ (by decide +kernel) (by rw [lowC381]; decide)
theorem lowW1189 : Sufficient (asInt ![1,15,15,29,43,43]) ![0,1,0,2,7,1] :=
  useNat rel561 nd156 _ (by decide +kernel) (by rw [lowC382]; decide)
theorem lowW1190 : Sufficient (asInt ![1,15,15,29,29,57]) ![0,1,0,3,2,3] :=
  useNat rel562 nd157 _ (by decide +kernel) (by rw [lowC383]; decide)
theorem lowW1191 : Sufficient (asInt ![1,15,15,29,29,43]) ![0,1,0,3,2,6] :=
  useNat rel563 nd158 _ (by decide +kernel) (by rw [lowC384]; decide)
theorem lowW1192 : Sufficient (asInt ![1,15,15,15,27,43]) ![0,2,1,0,0,6] :=
  useNat rel564 nd129 _ (by decide +kernel) (by rw [lowC322]; decide)
theorem lowW1193 : Sufficient (asInt ![1,15,15,15,43,57]) ![0,2,1,0,3,3] :=
  useNat rel565 nd159 _ (by decide +kernel) (by rw [lowC385]; decide)
theorem lowW1194 : Sufficient (asInt ![1,15,15,15,43,57]) ![0,2,1,0,2,4] :=
  useNat rel565 nd159 _ (by decide +kernel) (by rw [lowC386]; decide)
theorem lowW1195 : Sufficient (asInt ![1,15,15,15,43,57]) ![0,2,1,0,1,5] :=
  useNat rel565 nd159 _ (by decide +kernel) (by rw [lowC387]; decide)
theorem lowW1196 : Sufficient (asInt ![1,15,15,15,29,57]) ![0,2,1,0,3,0] :=
  useNat rel111 nd41 _ (by decide +kernel) (by rw [lowC388]; decide)
theorem lowW1197 : Sufficient (asInt ![1,15,15,15,29,43]) ![0,2,1,0,3,6] :=
  useNat rel110 nd40 _ (by decide +kernel) (by rw [lowC389]; decide)
theorem lowW1198 : Sufficient (asInt ![1,15,15,15,27,43]) ![0,3,2,0,0,4] :=
  useNat rel564 nd129 _ (by decide +kernel) (by rw [lowC325]; decide)
theorem lowW1199 : Sufficient (asInt ![1,15,15,15,27,43]) ![0,3,2,0,1,3] :=
  useNat rel564 nd129 _ (by decide +kernel) (by rw [lowC326]; decide)
theorem lowW1200 : Sufficient (asInt ![1,15,15,15,43,57]) ![0,3,2,0,2,2] :=
  useNat rel565 nd159 _ (by decide +kernel) (by rw [lowC390]; decide)
theorem lowW1201 : Sufficient (asInt ![1,15,15,15,29,43]) ![0,3,2,1,1,5] :=
  useNat rel110 nd40 _ (by decide +kernel) (by rw [lowC391]; decide)
theorem lowW1202 : Sufficient (asInt ![1,15,15,15,29,43]) ![0,3,2,1,2,4] :=
  useNat rel110 nd40 _ (by decide +kernel) (by rw [lowC392]; decide)
theorem lowW1203 : Sufficient (asInt ![1,17,17,19,37,55]) ![0,1,0,0,4,5] :=
  useNat rel566 nd160 _ (by decide +kernel) (by rw [lowC393]; decide)
theorem lowW1204 : Sufficient (asInt ![1,17,17,19,37,37]) ![0,1,0,0,5,3] :=
  useNat rel567 nd132 _ (by decide +kernel) (by rw [lowC394]; decide)
theorem lowW1205 : Sufficient (asInt ![1,17,17,19,37,37]) ![0,1,0,0,6,2] :=
  useNat rel567 nd132 _ (by decide +kernel) (by rw [lowC395]; decide)
theorem lowW1206 : Sufficient (asInt ![1,17,17,19,37,55]) ![0,1,0,1,3,5] :=
  useNat rel566 nd160 _ (by decide +kernel) (by rw [lowC396]; decide)
theorem lowW1207 : Sufficient (asInt ![1,17,17,19,37,37]) ![0,1,0,1,4,3] :=
  useNat rel567 nd132 _ (by decide +kernel) (by rw [lowC397]; decide)
theorem lowW1208 : Sufficient (asInt ![1,17,17,19,37,37]) ![0,1,0,1,5,2] :=
  useNat rel567 nd132 _ (by decide +kernel) (by rw [lowC398]; decide)
theorem lowW1209 : Sufficient (asInt ![1,17,17,19,37,37]) ![0,1,0,1,6,1] :=
  useNat rel567 nd132 _ (by decide +kernel) (by rw [lowC329]; decide)
theorem lowW1210 : Sufficient (asInt ![1,17,17,19,19,55]) ![0,1,0,2,1,3] :=
  useNat rel568 nd161 _ (by decide +kernel) (by rw [lowC399]; decide)
theorem lowW1211 : Sufficient (asInt ![1,17,17,19,19,37]) ![0,1,0,2,1,7] :=
  useNat rel569 nd162 _ (by decide +kernel) (by rw [lowC400]; decide)
theorem lowW1212 : Sufficient (asInt ![1,17,17,19,19,55]) ![0,1,0,3,2,1] :=
  useNat rel568 nd161 _ (by decide +kernel) (by rw [lowC401]; decide)
theorem lowW1213 : Sufficient (asInt ![1,17,17,19,19,37]) ![0,1,0,3,2,5] :=
  useNat rel569 nd162 _ (by decide +kernel) (by rw [lowC402]; decide)
theorem lowW1214 : Sufficient (asInt ![1,17,17,21,37,37]) ![0,1,0,1,6,1] :=
  useNat rel570 nd133 _ (by decide +kernel) (by rw [lowC330]; decide)
theorem lowW1215 : Sufficient (asInt ![1,17,17,25,25,43]) ![0,1,0,3,2,3] :=
  useNat rel571 nd124 _ (by decide +kernel) (by rw [lowC316]; decide)
theorem lowW1216 : Sufficient (asInt ![1,17,17,27,43,43]) ![0,1,0,1,5,1] :=
  useNat rel572 nd131 _ (by decide +kernel) (by rw [lowC328]; decide)
theorem lowW1217 : Sufficient (asInt ![1,17,17,35,37,37]) ![0,1,0,1,3,2] :=
  useNat rel573 nd137 _ (by decide +kernel) (by rw [lowC334]; decide)
theorem lowW1218 : Sufficient (asInt ![1,17,17,17,37,55]) ![0,2,1,0,2,4] :=
  useNat rel574 nd129 _ (by decide +kernel) (by rw [lowC336]; decide)
theorem lowW1219 : Sufficient (asInt ![1,17,17,17,37,55]) ![0,2,1,0,3,3] :=
  useNat rel574 nd129 _ (by decide +kernel) (by rw [lowC335]; decide)
theorem lowW1220 : Sufficient (asInt ![1,17,17,17,25,43]) ![0,3,2,0,1,3] :=
  useNat rel575 nd129 _ (by decide +kernel) (by rw [lowC326]; decide)
theorem lowW1221 : Sufficient (asInt ![1,17,17,17,35,37]) ![0,3,2,0,1,0] :=
  useNat rel576 nd51 _ (by decide +kernel) (by rw [lowC118]; decide)
theorem lowW1222 : Sufficient (asInt ![1,17,17,17,17,51]) ![0,5,4,2,1,1] :=
  useNat rel577 nd37 _ (by decide +kernel) (by rw [lowC81]; decide)
theorem lowW1223 : Sufficient (asInt ![1,17,17,17,17,35]) ![0,6,5,4,3,1] :=
  useNat rel578 nd12 _ (by decide +kernel) (by rw [lowC19]; decide)
theorem lowW1224 : Sufficient (asInt ![1,19,19,23,23,43]) ![0,1,0,3,2,3] :=
  useNat rel579 nd124 _ (by decide +kernel) (by rw [lowC316]; decide)
theorem lowW1225 : Sufficient (asInt ![1,19,19,25,43,43]) ![0,1,0,1,5,1] :=
  useNat rel580 nd131 _ (by decide +kernel) (by rw [lowC328]; decide)
theorem lowW1226 : Sufficient (asInt ![1,19,19,27,27,27]) ![0,1,0,6,3,0] :=
  useNat rel581 nd122 _ (by decide +kernel) (by rw [lowC314]; decide)
theorem lowW1227 : Sufficient (asInt ![1,19,19,29,49,49]) ![0,1,0,1,7,2] :=
  useNat rel582 nd163 _ (by decide +kernel) (by rw [lowC403]; decide)
theorem lowW1228 : Sufficient (asInt ![1,19,19,29,29,49]) ![0,1,0,2,1,4] :=
  useNat rel583 nd134 _ (by decide +kernel) (by rw [lowC404]; decide)
theorem lowW1229 : Sufficient (asInt ![1,19,19,29,29,49]) ![0,1,0,3,2,2] :=
  useNat rel583 nd134 _ (by decide +kernel) (by rw [lowC331]; decide)
theorem lowW1230 : Sufficient (asInt ![1,19,19,31,31,49]) ![0,1,0,3,2,2] :=
  useNat rel584 nd135 _ (by decide +kernel) (by rw [lowC332]; decide)
theorem lowW1231 : Sufficient (asInt ![1,19,19,19,23,43]) ![0,3,2,0,1,3] :=
  useNat rel585 nd129 _ (by decide +kernel) (by rw [lowC326]; decide)
theorem lowW1232 : Sufficient (asInt ![1,19,19,19,39,49]) ![0,3,2,0,1,0] :=
  useNat rel586 nd51 _ (by decide +kernel) (by rw [lowC118]; decide)
theorem lowW1233 : Sufficient (asInt ![1,21,21,23,43,43]) ![0,1,0,1,7,2] :=
  useNat rel587 nd164 _ (by decide +kernel) (by rw [lowC405]; decide)
theorem lowW1234 : Sufficient (asInt ![1,21,21,27,27,27]) ![0,1,0,6,3,0] :=
  useNat rel588 nd122 _ (by decide +kernel) (by rw [lowC314]; decide)
theorem lowW1235 : Sufficient (asInt ![1,21,21,31,43,53]) ![0,1,0,1,3,5] :=
  useNat rel589 nd165 _ (by decide +kernel) (by rw [lowC406]; decide)
theorem lowW1236 : Sufficient (asInt ![1,21,21,21,23,63]) ![0,2,1,0,1,3] :=
  useNat rel590 nd166 _ (by decide +kernel) (by rw [lowC407]; decide)
theorem lowW1237 : Sufficient (asInt ![1,21,21,23,23,43]) ![0,2,1,1,0,7] :=
  useNat rel591 nd167 _ (by decide +kernel) (by rw [lowC408]; decide)
theorem lowW1238 : Sufficient (asInt ![1,21,21,21,31,53]) ![0,2,1,0,1,5] :=
  useNat rel592 nd129 _ (by decide +kernel) (by rw [lowC323]; decide)
theorem lowW1239 : Sufficient (asInt ![1,21,21,21,31,43]) ![0,2,1,0,0,3] :=
  useNat rel593 nd168 _ (by decide +kernel) (by rw [lowC409]; decide)
theorem lowW1240 : Sufficient (asInt ![1,21,21,21,23,63]) ![0,3,2,1,1,0] :=
  useNat rel590 nd166 _ (by decide +kernel) (by rw [lowC410]; decide)
theorem lowW1241 : Sufficient (asInt ![1,21,21,21,23,43]) ![0,3,2,1,1,6] :=
  useNat rel594 nd169 _ (by decide +kernel) (by rw [lowC411]; decide)
theorem lowW1242 : Sufficient (asInt ![1,21,21,21,31,43]) ![0,3,2,0,0,1] :=
  useNat rel593 nd168 _ (by decide +kernel) (by rw [lowC412]; decide)
theorem lowW1243 : Sufficient (asInt ![1,21,21,21,21,41]) ![0,6,5,4,3,1] :=
  useNat rel595 nd130 _ (by decide +kernel) (by rw [lowC327]; decide)
theorem lowW1244 : Sufficient (asInt ![1,23,23,23,31,45]) ![0,3,2,0,0,1] :=
  useNat rel596 nd170 _ (by decide +kernel) (by rw [lowC413]; decide)
theorem lowW1245 : Sufficient (asInt ![1,25,25,27,27,51]) ![0,1,0,3,2,7] :=
  useNat rel597 nd171 _ (by decide +kernel) (by rw [lowC414]; decide)
theorem lowW1246 : Sufficient (asInt ![1,25,25,27,27,51]) ![0,2,1,2,1,7] :=
  useNat rel597 nd171 _ (by decide +kernel) (by rw [lowC415]; decide)
theorem lowW1247 : Sufficient (asInt ![1,25,25,27,27,51]) ![0,2,1,3,2,5] :=
  useNat rel597 nd171 _ (by decide +kernel) (by rw [lowC416]; decide)
theorem lowW1248 : Sufficient (asInt ![1,27,27,27,37,45]) ![0,3,1,0,0,0] :=
  useNat rel598 nd172 _ (by decide +kernel) (by rw [lowC417]; decide)
theorem lowW1249 : Sufficient (asInt ![1,29,29,29,39,39]) ![0,2,3,0,3,2] :=
  useNat rel159 nd31 _ (by decide +kernel) (by rw [lowC73]; decide)
theorem lowW1250 : Sufficient (asInt ![1,1,3,5,63,63]) ![1,0,1,1,6,4] :=
  useNat rel599 nd173 _ (by decide +kernel) (by rw [lowC418]; decide)
theorem lowW1251 : Sufficient (asInt ![1,1,3,29,33,33]) ![1,0,1,1,4,1] :=
  useNat rel600 nd174 _ (by decide +kernel) (by rw [lowC419]; decide)
theorem lowW1252 : Sufficient (asInt ![1,1,3,31,31,31]) ![1,0,0,6,3,0] :=
  useNat rel601 nd175 _ (by decide +kernel) (by rw [lowC420]; decide)
theorem lowW1253 : Sufficient (asInt ![1,1,3,39,43,43]) ![1,0,1,1,6,2] :=
  useNat rel602 nd176 _ (by decide +kernel) (by rw [lowC421]; decide)
theorem lowW1254 : Sufficient (asInt ![1,1,3,39,43,43]) ![1,0,1,1,7,1] :=
  useNat rel602 nd176 _ (by decide +kernel) (by rw [lowC422]; decide)
theorem lowW1255 : Sufficient (asInt ![1,1,3,39,39,43]) ![1,0,1,2,1,3] :=
  useNat rel603 nd177 _ (by decide +kernel) (by rw [lowC423]; decide)
theorem lowW1256 : Sufficient (asInt ![1,1,3,39,39,43]) ![1,0,1,3,2,1] :=
  useNat rel603 nd177 _ (by decide +kernel) (by rw [lowC424]; decide)
theorem lowW1257 : Sufficient (asInt ![1,1,3,41,43,43]) ![1,0,1,1,6,4] :=
  useNat rel604 nd178 _ (by decide +kernel) (by rw [lowC425]; decide)
theorem lowW1258 : Sufficient (asInt ![1,1,3,41,43,43]) ![1,0,1,1,7,3] :=
  useNat rel604 nd178 _ (by decide +kernel) (by rw [lowC426]; decide)
theorem lowW1259 : Sufficient (asInt ![1,1,3,41,43,43]) ![1,0,1,2,5,4] :=
  useNat rel604 nd178 _ (by decide +kernel) (by rw [lowC427]; decide)
theorem lowW1260 : Sufficient (asInt ![1,1,3,41,43,43]) ![1,0,1,2,6,3] :=
  useNat rel604 nd178 _ (by decide +kernel) (by rw [lowC428]; decide)
theorem lowW1261 : Sufficient (asInt ![1,1,3,41,43,43]) ![1,0,1,2,7,2] :=
  useNat rel604 nd178 _ (by decide +kernel) (by rw [lowC429]; decide)
theorem lowW1262 : Sufficient (asInt ![1,1,3,41,43,45]) ![1,0,1,3,4,3] :=
  useNat rel605 nd179 _ (by decide +kernel) (by rw [lowC430]; decide)
theorem lowW1263 : Sufficient (asInt ![1,1,3,41,43,43]) ![1,0,1,3,5,3] :=
  useNat rel604 nd178 _ (by decide +kernel) (by rw [lowC431]; decide)
theorem lowW1264 : Sufficient (asInt ![1,1,3,41,41,43]) ![1,0,1,3,2,6] :=
  useNat rel606 nd180 _ (by decide +kernel) (by rw [lowC432]; decide)
theorem lowW1265 : Sufficient (asInt ![1,1,3,5,63,63]) ![1,0,2,1,7,2] :=
  useNat rel599 nd173 _ (by decide +kernel) (by rw [lowC433]; decide)
theorem lowW1266 : Sufficient (asInt ![1,1,3,5,63,63]) ![1,0,2,1,6,3] :=
  useNat rel599 nd173 _ (by decide +kernel) (by rw [lowC434]; decide)
theorem lowW1267 : Sufficient (asInt ![1,1,3,5,63,63]) ![1,0,2,1,5,4] :=
  useNat rel599 nd173 _ (by decide +kernel) (by rw [lowC435]; decide)
theorem lowW1268 : Sufficient (asInt ![1,1,3,3,39,43]) ![1,0,2,1,1,4] :=
  useNat rel172 nd59 _ (by decide +kernel) (by rw [lowC436]; decide)
theorem lowW1269 : Sufficient (asInt ![1,1,3,5,63,63]) ![1,0,3,1,6,2] :=
  useNat rel599 nd173 _ (by decide +kernel) (by rw [lowC437]; decide)
theorem lowW1270 : Sufficient (asInt ![1,1,3,5,63,63]) ![1,0,3,1,5,3] :=
  useNat rel599 nd173 _ (by decide +kernel) (by rw [lowC438]; decide)
theorem lowW1271 : Sufficient (asInt ![1,1,5,61,63,63]) ![1,0,1,3,4,2] :=
  useNat rel607 nd181 _ (by decide +kernel) (by rw [lowC439]; decide)
theorem lowW1272 : Sufficient (asInt ![1,1,3,3,39,43]) ![1,0,3,2,1,2] :=
  useNat rel172 nd59 _ (by decide +kernel) (by rw [lowC440]; decide)
theorem lowW1273 : Sufficient (asInt ![1,1,3,5,7,7]) ![1,0,4,3,3,2] :=
  useNat rel608 nd182 _ (by decide +kernel) (by rw [lowC441]; decide)
theorem lowW1274 : Sufficient (asInt ![1,1,3,3,3,9]) ![1,0,5,4,3,0] :=
  useNat rel178 nd65 _ (by decide +kernel) (by rw [lowC174]; decide)
theorem lowW1275 : Sufficient (asInt ![1,1,5,29,33,33]) ![1,0,1,1,4,1] :=
  useNat rel609 nd183 _ (by decide +kernel) (by rw [lowC442]; decide)
theorem lowW1276 : Sufficient (asInt ![1,1,5,31,31,31]) ![1,0,0,6,3,0] :=
  useNat rel610 nd175 _ (by decide +kernel) (by rw [lowC420]; decide)
theorem lowW1277 : Sufficient (asInt ![1,1,5,35,41,41]) ![1,0,1,1,4,1] :=
  useNat rel611 nd174 _ (by decide +kernel) (by rw [lowC419]; decide)
theorem lowW1278 : Sufficient (asInt ![1,1,5,37,41,41]) ![1,0,1,1,4,1] :=
  useNat rel612 nd183 _ (by decide +kernel) (by rw [lowC442]; decide)
theorem lowW1279 : Sufficient (asInt ![1,1,5,37,37,43]) ![1,0,1,2,1,3] :=
  useNat rel613 nd177 _ (by decide +kernel) (by rw [lowC423]; decide)
theorem lowW1280 : Sufficient (asInt ![1,1,5,37,37,43]) ![1,0,1,3,2,1] :=
  useNat rel613 nd177 _ (by decide +kernel) (by rw [lowC424]; decide)
theorem lowW1281 : Sufficient (asInt ![1,1,5,39,43,43]) ![1,0,1,1,4,2] :=
  useNat rel614 nd184 _ (by decide +kernel) (by rw [lowC443]; decide)
theorem lowW1282 : Sufficient (asInt ![1,1,5,5,37,43]) ![1,0,2,1,1,3] :=
  useNat rel184 nd68 _ (by decide +kernel) (by rw [lowC444]; decide)
theorem lowW1283 : Sufficient (asInt ![1,1,5,5,37,43]) ![1,0,3,2,1,1] :=
  useNat rel184 nd68 _ (by decide +kernel) (by rw [lowC445]; decide)
theorem lowW1284 : Sufficient (asInt ![1,1,7,37,43,43]) ![1,0,1,1,4,2] :=
  useNat rel615 nd184 _ (by decide +kernel) (by rw [lowC443]; decide)
theorem lowW1285 : Sufficient (asInt ![1,1,7,37,37,45]) ![1,0,1,2,1,4] :=
  useNat rel616 nd185 _ (by decide +kernel) (by rw [lowC446]; decide)
theorem lowW1286 : Sufficient (asInt ![1,1,7,37,37,45]) ![1,0,1,3,2,2] :=
  useNat rel616 nd185 _ (by decide +kernel) (by rw [lowC447]; decide)
theorem lowW1287 : Sufficient (asInt ![1,1,7,7,35,43]) ![1,0,2,1,1,3] :=
  useNat rel193 nd68 _ (by decide +kernel) (by rw [lowC444]; decide)
theorem lowW1288 : Sufficient (asInt ![1,1,7,7,35,43]) ![1,0,3,2,1,1] :=
  useNat rel193 nd68 _ (by decide +kernel) (by rw [lowC445]; decide)
theorem lowW1289 : Sufficient (asInt ![1,1,9,11,49,59]) ![1,0,1,0,2,5] :=
  useNat rel617 nd186 _ (by decide +kernel) (by rw [lowC448]; decide)
theorem lowW1290 : Sufficient (asInt ![1,1,9,11,49,49]) ![1,0,1,0,3,2] :=
  useNat rel618 nd187 _ (by decide +kernel) (by rw [lowC449]; decide)
theorem lowW1291 : Sufficient (asInt ![1,1,9,19,49,49]) ![1,0,1,0,2,1] :=
  useNat rel619 nd188 _ (by decide +kernel) (by rw [lowC450]; decide)
theorem lowW1292 : Sufficient (asInt ![1,1,9,19,49,49]) ![1,0,1,0,3,0] :=
  useNat rel619 nd188 _ (by decide +kernel) (by rw [lowC451]; decide)
theorem lowW1293 : Sufficient (asInt ![1,1,9,35,43,43]) ![1,0,1,1,4,2] :=
  useNat rel620 nd184 _ (by decide +kernel) (by rw [lowC443]; decide)
theorem lowW1294 : Sufficient (asInt ![1,1,9,9,49,59]) ![1,0,2,1,2,3] :=
  useNat rel206 nd69 _ (by decide +kernel) (by rw [lowC452]; decide)
theorem lowW1295 : Sufficient (asInt ![1,1,9,9,19,49]) ![1,0,3,2,0,0] :=
  useNat rel621 nd189 _ (by decide +kernel) (by rw [lowC453]; decide)
theorem lowW1296 : Sufficient (asInt ![1,1,11,23,23,59]) ![1,0,1,2,1,0] :=
  useNat rel622 nd190 _ (by decide +kernel) (by rw [lowC454]; decide)
theorem lowW1297 : Sufficient (asInt ![1,1,11,23,23,35]) ![1,0,1,2,1,6] :=
  useNat rel623 nd191 _ (by decide +kernel) (by rw [lowC455]; decide)
theorem lowW1298 : Sufficient (asInt ![1,1,11,23,23,35]) ![1,0,1,3,2,4] :=
  useNat rel623 nd191 _ (by decide +kernel) (by rw [lowC456]; decide)
theorem lowW1299 : Sufficient (asInt ![1,1,11,11,23,35]) ![1,0,2,1,2,4] :=
  useNat rel210 nd72 _ (by decide +kernel) (by rw [lowC457]; decide)
theorem lowW1300 : Sufficient (asInt ![1,1,11,11,23,47]) ![1,0,2,1,3,0] :=
  useNat rel624 nd192 _ (by decide +kernel) (by rw [lowC458]; decide)
theorem lowW1301 : Sufficient (asInt ![1,1,11,11,23,47]) ![1,0,3,2,1,0] :=
  useNat rel624 nd192 _ (by decide +kernel) (by rw [lowC459]; decide)
theorem lowW1302 : Sufficient (asInt ![1,1,13,23,23,35]) ![1,0,1,2,1,4] :=
  useNat rel625 nd193 _ (by decide +kernel) (by rw [lowC460]; decide)
theorem lowW1303 : Sufficient (asInt ![1,1,13,23,23,35]) ![1,0,1,3,2,2] :=
  useNat rel625 nd193 _ (by decide +kernel) (by rw [lowC461]; decide)
theorem lowW1304 : Sufficient (asInt ![1,1,13,29,43,43]) ![1,0,1,1,6,2] :=
  useNat rel626 nd176 _ (by decide +kernel) (by rw [lowC421]; decide)
theorem lowW1305 : Sufficient (asInt ![1,1,13,29,43,43]) ![1,0,1,1,7,1] :=
  useNat rel626 nd176 _ (by decide +kernel) (by rw [lowC422]; decide)
theorem lowW1306 : Sufficient (asInt ![1,1,13,29,29,43]) ![1,0,1,2,1,4] :=
  useNat rel627 nd194 _ (by decide +kernel) (by rw [lowC462]; decide)
theorem lowW1307 : Sufficient (asInt ![1,1,13,29,29,43]) ![1,0,1,3,2,2] :=
  useNat rel627 nd194 _ (by decide +kernel) (by rw [lowC463]; decide)
theorem lowW1308 : Sufficient (asInt ![1,1,13,29,29,29]) ![1,0,0,6,3,0] :=
  useNat rel628 nd175 _ (by decide +kernel) (by rw [lowC420]; decide)
theorem lowW1309 : Sufficient (asInt ![1,1,13,33,33,47]) ![1,0,1,2,1,4] :=
  useNat rel629 nd185 _ (by decide +kernel) (by rw [lowC446]; decide)
theorem lowW1310 : Sufficient (asInt ![1,1,13,33,33,47]) ![1,0,1,3,2,2] :=
  useNat rel629 nd185 _ (by decide +kernel) (by rw [lowC447]; decide)
theorem lowW1311 : Sufficient (asInt ![1,1,13,13,25,39]) ![1,0,2,1,3,3] :=
  useNat rel630 nd195 _ (by decide +kernel) (by rw [lowC464]; decide)
theorem lowW1312 : Sufficient (asInt ![1,1,13,13,25,39]) ![1,0,3,2,2,2] :=
  useNat rel630 nd195 _ (by decide +kernel) (by rw [lowC465]; decide)
theorem lowW1313 : Sufficient (asInt ![1,1,13,13,13,39]) ![1,0,4,3,2,3] :=
  useNat rel238 nd65 _ (by decide +kernel) (by rw [lowC173]; decide)
theorem lowW1314 : Sufficient (asInt ![1,1,13,13,13,51]) ![1,0,4,3,2,0] :=
  useNat rel631 nd16 _ (by decide +kernel) (by rw [lowC172]; decide)
theorem lowW1315 : Sufficient (asInt ![1,1,13,13,13,39]) ![1,0,5,4,3,0] :=
  useNat rel238 nd65 _ (by decide +kernel) (by rw [lowC174]; decide)
theorem lowW1316 : Sufficient (asInt ![1,1,13,13,13,25]) ![1,0,5,4,3,3] :=
  useNat rel236 nd17 _ (by decide +kernel) (by rw [lowC466]; decide)
theorem lowW1317 : Sufficient (asInt ![1,1,15,29,43,57]) ![1,0,1,1,2,5] :=
  useNat rel632 nd196 _ (by decide +kernel) (by rw [lowC467]; decide)
theorem lowW1318 : Sufficient (asInt ![1,1,15,29,43,57]) ![1,0,1,1,3,4] :=
  useNat rel632 nd196 _ (by decide +kernel) (by rw [lowC468]; decide)
theorem lowW1319 : Sufficient (asInt ![1,1,15,29,43,43]) ![1,0,1,1,4,2] :=
  useNat rel633 nd184 _ (by decide +kernel) (by rw [lowC443]; decide)
theorem lowW1320 : Sufficient (asInt ![1,1,15,29,29,57]) ![1,0,1,2,1,2] :=
  useNat rel634 nd197 _ (by decide +kernel) (by rw [lowC469]; decide)
theorem lowW1321 : Sufficient (asInt ![1,1,15,29,29,43]) ![1,0,1,2,1,6] :=
  useNat rel635 nd198 _ (by decide +kernel) (by rw [lowC470]; decide)
theorem lowW1322 : Sufficient (asInt ![1,1,15,29,29,57]) ![1,0,1,3,2,0] :=
  useNat rel634 nd197 _ (by decide +kernel) (by rw [lowC471]; decide)
theorem lowW1323 : Sufficient (asInt ![1,1,15,29,29,43]) ![1,0,1,3,2,4] :=
  useNat rel635 nd198 _ (by decide +kernel) (by rw [lowC472]; decide)
theorem lowW1324 : Sufficient (asInt ![1,1,15,15,43,57]) ![1,0,2,1,2,3] :=
  useNat rel244 nd71 _ (by decide +kernel) (by rw [lowC473]; decide)
theorem lowW1325 : Sufficient (asInt ![1,1,15,15,29,57]) ![1,0,2,1,2,1] :=
  useNat rel243 nd79 _ (by decide +kernel) (by rw [lowC474]; decide)
theorem lowW1326 : Sufficient (asInt ![1,1,15,15,29,43]) ![1,0,2,1,2,4] :=
  useNat rel242 nd78 _ (by decide +kernel) (by rw [lowC475]; decide)
theorem lowW1327 : Sufficient (asInt ![1,1,15,15,29,43]) ![1,0,3,2,0,4] :=
  useNat rel242 nd78 _ (by decide +kernel) (by rw [lowC476]; decide)
theorem lowW1328 : Sufficient (asInt ![1,3,3,39,41,43]) ![0,1,0,1,3,3] :=
  useNat rel636 nd199 _ (by decide +kernel) (by rw [lowC477]; decide)
theorem lowW1329 : Sufficient (asInt ![1,3,3,3,5,59]) ![0,3,2,0,1,0] :=
  useNat rel637 nd41 _ (by decide +kernel) (by rw [lowC95]; decide)
theorem lowW1330 : Sufficient (asInt ![1,3,3,3,5,11]) ![0,3,2,1,2,1] :=
  useNat rel638 nd145 _ (by decide +kernel) (by rw [lowC349]; decide)
theorem lowW1331 : Sufficient (asInt ![1,7,7,15,15,45]) ![0,1,0,3,2,1] :=
  useNat rel639 nd200 _ (by decide +kernel) (by rw [lowC478]; decide)
theorem lowW1332 : Sufficient (asInt ![1,7,7,7,15,31]) ![0,2,1,0,3,0] :=
  useNat rel640 nd51 _ (by decide +kernel) (by rw [lowC347]; decide)
theorem lowW1333 : Sufficient (asInt ![1,7,7,7,15,31]) ![0,3,2,0,1,0] :=
  useNat rel640 nd51 _ (by decide +kernel) (by rw [lowC118]; decide)
theorem lowW1334 : Sufficient (asInt ![1,7,7,7,15,37]) ![0,3,2,1,1,0] :=
  useNat rel641 nd201 _ (by decide +kernel) (by rw [lowC479]; decide)
theorem lowW1335 : Sufficient (asInt ![1,9,19,19,19,39]) ![0,0,2,1,0,3] :=
  useNat rel642 nd202 _ (by decide +kernel) (by rw [lowC480]; decide)
theorem lowW1336 : Sufficient (asInt ![1,9,19,19,19,39]) ![0,0,3,2,0,1] :=
  useNat rel642 nd202 _ (by decide +kernel) (by rw [lowC481]; decide)
theorem lowW1337 : Sufficient (asInt ![1,9,29,29,29,59]) ![0,0,2,1,0,3] :=
  useNat rel643 nd202 _ (by decide +kernel) (by rw [lowC480]; decide)
theorem lowW1338 : Sufficient (asInt ![1,9,29,29,29,49]) ![0,0,3,2,1,1] :=
  useNat rel644 nd203 _ (by decide +kernel) (by rw [lowC482]; decide)
theorem lowW1339 : Sufficient (asInt ![1,9,9,17,17,43]) ![0,1,0,3,2,2] :=
  useNat rel645 nd204 _ (by decide +kernel) (by rw [lowC483]; decide)
theorem lowW1340 : Sufficient (asInt ![1,9,9,19,29,39]) ![0,1,0,1,3,3] :=
  useNat rel646 nd205 _ (by decide +kernel) (by rw [lowC484]; decide)
theorem lowW1341 : Sufficient (asInt ![1,9,9,19,29,49]) ![0,1,0,1,3,2] :=
  useNat rel647 nd206 _ (by decide +kernel) (by rw [lowC485]; decide)
theorem lowW1342 : Sufficient (asInt ![1,9,9,19,39,39]) ![0,1,0,1,3,2] :=
  useNat rel648 nd137 _ (by decide +kernel) (by rw [lowC334]; decide)
theorem lowW1343 : Sufficient (asInt ![1,9,9,19,29,39]) ![0,1,0,2,2,3] :=
  useNat rel646 nd205 _ (by decide +kernel) (by rw [lowC486]; decide)
theorem lowW1344 : Sufficient (asInt ![1,9,9,19,29,39]) ![0,1,0,2,3,2] :=
  useNat rel646 nd205 _ (by decide +kernel) (by rw [lowC487]; decide)
theorem lowW1345 : Sufficient (asInt ![1,9,9,19,19,39]) ![0,1,0,3,2,3] :=
  useNat rel649 nd207 _ (by decide +kernel) (by rw [lowC488]; decide)
theorem lowW1346 : Sufficient (asInt ![1,9,9,19,19,49]) ![0,1,0,3,2,0] :=
  useNat rel650 nd208 _ (by decide +kernel) (by rw [lowC489]; decide)
theorem lowW1347 : Sufficient (asInt ![1,9,9,25,25,43]) ![0,1,0,3,1,1] :=
  useNat rel651 nd209 _ (by decide +kernel) (by rw [lowC490]; decide)
theorem lowW1348 : Sufficient (asInt ![1,9,9,27,27,37]) ![0,1,0,3,2,3] :=
  useNat rel652 nd210 _ (by decide +kernel) (by rw [lowC491]; decide)
theorem lowW1349 : Sufficient (asInt ![1,9,9,29,39,49]) ![0,1,0,1,3,1] :=
  useNat rel653 nd211 _ (by decide +kernel) (by rw [lowC492]; decide)
theorem lowW1350 : Sufficient (asInt ![1,9,9,29,29,49]) ![0,1,0,2,1,2] :=
  useNat rel654 nd212 _ (by decide +kernel) (by rw [lowC493]; decide)
theorem lowW1351 : Sufficient (asInt ![1,9,9,29,29,49]) ![0,1,0,3,2,0] :=
  useNat rel654 nd212 _ (by decide +kernel) (by rw [lowC494]; decide)
theorem lowW1352 : Sufficient (asInt ![1,9,9,29,29,39]) ![0,1,0,3,2,3] :=
  useNat rel655 nd213 _ (by decide +kernel) (by rw [lowC495]; decide)
theorem lowW1353 : Sufficient (asInt ![1,9,9,9,25,43]) ![0,2,1,0,1,2] :=
  useNat rel656 nd214 _ (by decide +kernel) (by rw [lowC496]; decide)
theorem lowW1354 : Sufficient (asInt ![1,9,9,9,43,51]) ![0,2,1,0,3,3] :=
  useNat rel657 nd159 _ (by decide +kernel) (by rw [lowC385]; decide)
theorem lowW1355 : Sufficient (asInt ![1,9,9,9,17,43]) ![0,2,1,0,3,1] :=
  useNat rel510 nd138 _ (by decide +kernel) (by rw [lowC497]; decide)
theorem lowW1356 : Sufficient (asInt ![1,9,9,9,27,55]) ![0,2,1,0,2,0] :=
  useNat rel658 nd215 _ (by decide +kernel) (by rw [lowC498]; decide)
theorem lowW1357 : Sufficient (asInt ![1,9,9,9,27,45]) ![0,2,1,0,3,1] :=
  useNat rel659 nd216 _ (by decide +kernel) (by rw [lowC499]; decide)
theorem lowW1358 : Sufficient (asInt ![1,9,9,9,19,45]) ![0,3,2,1,1,0] :=
  useNat rel660 nd217 _ (by decide +kernel) (by rw [lowC500]; decide)
theorem lowW1359 : Sufficient (asInt ![1,9,9,9,27,37]) ![0,3,2,1,1,3] :=
  useNat rel514 nd139 _ (by decide +kernel) (by rw [lowC501]; decide)
theorem lowW1360 : Sufficient (asInt ![1,9,9,9,27,37]) ![0,3,2,1,2,2] :=
  useNat rel514 nd139 _ (by decide +kernel) (by rw [lowC502]; decide)
theorem lowW1361 : Sufficient (asInt ![1,11,19,19,19,39]) ![0,0,2,1,0,3] :=
  useNat rel661 nd202 _ (by decide +kernel) (by rw [lowC480]; decide)
theorem lowW1362 : Sufficient (asInt ![1,11,19,19,19,39]) ![0,0,3,2,0,1] :=
  useNat rel661 nd202 _ (by decide +kernel) (by rw [lowC481]; decide)
theorem lowW1363 : Sufficient (asInt ![1,11,11,21,21,53]) ![0,1,0,3,2,2] :=
  useNat rel662 nd204 _ (by decide +kernel) (by rw [lowC483]; decide)
theorem lowW1364 : Sufficient (asInt ![1,11,11,23,23,47]) ![0,1,0,3,2,3] :=
  useNat rel663 nd207 _ (by decide +kernel) (by rw [lowC488]; decide)
theorem lowW1365 : Sufficient (asInt ![1,11,11,11,21,43]) ![0,2,1,0,3,3] :=
  useNat rel530 nd145 _ (by decide +kernel) (by rw [lowC503]; decide)
theorem lowW1366 : Sufficient (asInt ![1,11,11,11,35,47]) ![0,2,1,0,3,3] :=
  useNat rel664 nd129 _ (by decide +kernel) (by rw [lowC335]; decide)
theorem lowW1367 : Sufficient (asInt ![1,11,11,11,23,47]) ![0,2,1,0,3,0] :=
  useNat rel531 nd51 _ (by decide +kernel) (by rw [lowC347]; decide)
theorem lowW1368 : Sufficient (asInt ![1,13,13,15,29,43]) ![0,1,0,1,3,3] :=
  useNat rel665 nd218 _ (by decide +kernel) (by rw [lowC504]; decide)
theorem lowW1369 : Sufficient (asInt ![1,13,25,25,25,39]) ![0,1,3,2,1,3] :=
  useNat rel666 nd219 _ (by decide +kernel) (by rw [lowC505]; decide)
theorem lowW1370 : Sufficient (asInt ![1,13,13,13,39,63]) ![0,2,1,0,3,1] :=
  useNat rel667 nd220 _ (by decide +kernel) (by rw [lowC506]; decide)
theorem lowW1371 : Sufficient (asInt ![1,13,13,13,25,51]) ![0,2,1,0,3,3] :=
  useNat rel547 nd145 _ (by decide +kernel) (by rw [lowC503]; decide)
theorem lowW1372 : Sufficient (asInt ![1,13,13,13,25,51]) ![0,3,2,1,1,2] :=
  useNat rel547 nd145 _ (by decide +kernel) (by rw [lowC507]; decide)
theorem lowW1373 : Sufficient (asInt ![1,15,15,15,27,29]) ![0,2,1,0,0,3] :=
  useNat rel668 nd170 _ (by decide +kernel) (by rw [lowC508]; decide)
theorem lowW1374 : Sufficient (asInt ![1,15,15,15,27,29]) ![0,3,2,0,0,1] :=
  useNat rel668 nd170 _ (by decide +kernel) (by rw [lowC413]; decide)
theorem lowW1375 : Sufficient (asInt ![1,19,19,29,39,39]) ![0,1,0,0,3,2] :=
  useNat rel669 nd221 _ (by decide +kernel) (by rw [lowC509]; decide)
theorem lowW1376 : Sufficient (asInt ![1,19,19,29,29,59]) ![0,1,0,2,1,3] :=
  useNat rel670 nd222 _ (by decide +kernel) (by rw [lowC510]; decide)
theorem lowW1377 : Sufficient (asInt ![1,19,19,29,29,39]) ![0,1,0,3,2,3] :=
  useNat rel671 nd223 _ (by decide +kernel) (by rw [lowC511]; decide)
theorem lowW1378 : Sufficient (asInt ![1,1,3,39,43,45]) ![1,0,1,1,3,3] :=
  useNat rel672 nd224 _ (by decide +kernel) (by rw [lowC512]; decide)
theorem lowW1379 : Sufficient (asInt ![1,1,3,39,41,45]) ![1,0,1,1,3,3] :=
  useNat rel673 nd225 _ (by decide +kernel) (by rw [lowC513]; decide)
theorem lowW1380 : Sufficient (asInt ![1,1,39,41,41,45]) ![1,0,1,3,2,2] :=
  useNat rel674 nd226 _ (by decide +kernel) (by rw [lowC514]; decide)
theorem lowW1381 : Sufficient (asInt ![1,1,5,59,61,61]) ![1,0,1,1,3,2] :=
  useNat rel675 nd227 _ (by decide +kernel) (by rw [lowC515]; decide)
theorem lowW1382 : Sufficient (asInt ![1,1,3,5,5,11]) ![1,0,2,3,2,1] :=
  useNat rel676 nd228 _ (by decide +kernel) (by rw [lowC516]; decide)
theorem lowW1383 : Sufficient (asInt ![1,3,3,3,5,59]) ![1,3,2,0,0,0] :=
  useNat rel637 nd41 _ (by decide +kernel) (by rw [lowC517]; decide)
theorem lowW1384 : Sufficient (asInt ![1,1,3,59,61,61]) ![1,0,3,1,3,2] :=
  useNat rel677 nd229 _ (by decide +kernel) (by rw [lowC518]; decide)
theorem lowW1385 : Sufficient (asInt ![1,1,3,5,7,11]) ![1,0,3,2,3,1] :=
  useNat rel678 nd230 _ (by decide +kernel) (by rw [lowC519]; decide)
theorem lowW1386 : Sufficient (asInt ![1,1,3,5,5,11]) ![1,0,3,3,2,0] :=
  useNat rel676 nd228 _ (by decide +kernel) (by rw [lowC520]; decide)
theorem lowW1387 : Sufficient (asInt ![1,1,11,23,23,47]) ![1,0,0,2,1,2] :=
  useNat rel679 nd231 _ (by decide +kernel) (by rw [lowC521]; decide)
theorem lowW1388 : Sufficient (asInt ![1,1,11,23,23,47]) ![1,0,0,3,2,0] :=
  useNat rel679 nd231 _ (by decide +kernel) (by rw [lowC522]; decide)
theorem lowW1389 : Sufficient (asInt ![1,1,11,11,23,47]) ![1,0,2,1,2,1] :=
  useNat rel624 nd192 _ (by decide +kernel) (by rw [lowC523]; decide)
theorem lowW1390 : Sufficient (asInt ![1,1,13,13,39,51]) ![1,0,2,1,3,1] :=
  useNat rel680 nd67 _ (by decide +kernel) (by rw [lowC155]; decide)
theorem lowW1391 : Sufficient (asInt ![1,1,13,13,25,51]) ![1,0,2,1,2,3] :=
  useNat rel681 nd232 _ (by decide +kernel) (by rw [lowC524]; decide)
theorem lowW1392 : Sufficient (asInt ![1,1,13,13,25,63]) ![1,0,2,1,2,0] :=
  useNat rel682 nd233 _ (by decide +kernel) (by rw [lowC525]; decide)
theorem lowW1393 : Sufficient (asInt ![1,1,13,13,25,51]) ![1,0,2,1,3,2] :=
  useNat rel681 nd232 _ (by decide +kernel) (by rw [lowC526]; decide)
theorem lowW1394 : Sufficient (asInt ![1,1,13,13,25,51]) ![1,0,3,2,1,2] :=
  useNat rel681 nd232 _ (by decide +kernel) (by rw [lowC527]; decide)
theorem lowW1395 : Sufficient (asInt ![1,1,1,41,43,47]) ![2,1,0,1,3,0] :=
  useNat rel683 nd234 _ (by decide +kernel) (by rw [lowC528]; decide)
theorem lowW1396 : Sufficient (asInt ![1,1,1,39,41,45]) ![2,1,0,0,3,1] :=
  useNat rel684 nd235 _ (by decide +kernel) (by rw [lowC529]; decide)
theorem lowW1397 : Sufficient (asInt ![1,1,1,39,41,43]) ![2,1,0,0,3,3] :=
  useNat rel685 nd236 _ (by decide +kernel) (by rw [lowC530]; decide)
theorem lowW1398 : Sufficient (asInt ![1,1,1,39,45,47]) ![2,1,0,1,3,0] :=
  useNat rel686 nd237 _ (by decide +kernel) (by rw [lowC531]; decide)
theorem lowW1399 : Sufficient (asInt ![1,1,1,39,41,45]) ![2,1,0,1,2,1] :=
  useNat rel684 nd235 _ (by decide +kernel) (by rw [lowC532]; decide)
theorem lowW1400 : Sufficient (asInt ![1,1,1,39,41,43]) ![2,1,0,1,2,3] :=
  useNat rel685 nd236 _ (by decide +kernel) (by rw [lowC533]; decide)
theorem lowW1401 : Sufficient (asInt ![1,1,1,39,41,45]) ![2,1,0,1,3,0] :=
  useNat rel684 nd235 _ (by decide +kernel) (by rw [lowC534]; decide)
theorem lowW1402 : Sufficient (asInt ![1,1,1,39,41,43]) ![2,1,0,1,3,2] :=
  useNat rel685 nd236 _ (by decide +kernel) (by rw [lowC535]; decide)
theorem lowW1403 : Sufficient (asInt ![1,1,1,3,39,45]) ![2,1,0,1,0,1] :=
  useNat rel687 nd238 _ (by decide +kernel) (by rw [lowC536]; decide)
theorem lowW1404 : Sufficient (asInt ![1,1,1,3,39,45]) ![2,1,0,1,1,0] :=
  useNat rel687 nd238 _ (by decide +kernel) (by rw [lowC537]; decide)
theorem lowW1405 : Sufficient (asInt ![1,1,1,3,39,45]) ![3,2,0,0,0,0] :=
  useNat rel687 nd238 _ (by decide +kernel) (by rw [lowC538]; decide)
theorem lowW1406 : Sufficient (asInt ![1,1,1,3,39,43]) ![3,2,1,0,1,3] :=
  useNat rel317 nd97 _ (by decide +kernel) (by rw [lowC539]; decide)
theorem lowW1407 : Sufficient (asInt ![1,1,1,3,39,43]) ![3,2,1,1,0,3] :=
  useNat rel317 nd97 _ (by decide +kernel) (by rw [lowC540]; decide)
theorem lowW1408 : Sufficient (asInt ![1,1,1,3,39,43]) ![3,2,1,1,1,2] :=
  useNat rel317 nd97 _ (by decide +kernel) (by rw [lowC541]; decide)
theorem lowW1409 : Sufficient (asInt ![1,1,1,31,61,63]) ![2,1,0,0,0,3] :=
  useNat rel688 nd239 _ (by decide +kernel) (by rw [lowC542]; decide)
theorem lowW1410 : Sufficient (asInt ![1,1,1,31,33,61]) ![2,1,0,2,3,0] :=
  useNat rel689 nd240 _ (by decide +kernel) (by rw [lowC543]; decide)
theorem lowW1411 : Sufficient (asInt ![1,1,1,31,33,61]) ![2,1,0,3,2,0] :=
  useNat rel689 nd240 _ (by decide +kernel) (by rw [lowC544]; decide)
theorem lowW1412 : Sufficient (asInt ![1,1,1,31,33,35]) ![2,1,0,3,3,0] :=
  useNat rel690 nd236 _ (by decide +kernel) (by rw [lowC545]; decide)
theorem lowW1413 : Sufficient (asInt ![1,1,1,3,31,61]) ![3,1,0,0,0,0] :=
  useNat rel691 nd241 _ (by decide +kernel) (by rw [lowC546]; decide)
theorem lowW1414 : Sufficient (asInt ![1,1,1,19,21,43]) ![3,2,1,0,1,0] :=
  useNat rel692 nd242 _ (by decide +kernel) (by rw [lowC547]; decide)
theorem lowW1415 : Sufficient (asInt ![1,1,1,29,61,63]) ![2,1,0,0,0,3] :=
  useNat rel693 nd239 _ (by decide +kernel) (by rw [lowC542]; decide)
theorem lowW1416 : Sufficient (asInt ![1,1,1,29,31,63]) ![2,1,0,0,3,1] :=
  useNat rel694 nd242 _ (by decide +kernel) (by rw [lowC548]; decide)
theorem lowW1417 : Sufficient (asInt ![1,1,1,29,31,33]) ![2,1,0,0,3,3] :=
  useNat rel695 nd236 _ (by decide +kernel) (by rw [lowC530]; decide)
theorem lowW1418 : Sufficient (asInt ![1,1,1,29,31,63]) ![2,1,0,1,3,0] :=
  useNat rel694 nd242 _ (by decide +kernel) (by rw [lowC549]; decide)
theorem lowW1419 : Sufficient (asInt ![1,1,1,3,29,61]) ![3,1,0,0,0,0] :=
  useNat rel696 nd241 _ (by decide +kernel) (by rw [lowC546]; decide)
theorem lowW1420 : Sufficient (asInt ![1,1,1,29,33,35]) ![2,1,0,0,3,0] :=
  useNat rel697 nd239 _ (by decide +kernel) (by rw [lowC550]; decide)
theorem lowW1421 : Sufficient (asInt ![1,1,1,29,31,35]) ![2,1,0,0,3,0] :=
  useNat rel698 nd243 _ (by decide +kernel) (by rw [lowC551]; decide)
theorem lowW1422 : Sufficient (asInt ![1,1,1,29,31,33]) ![3,2,1,0,1,2] :=
  useNat rel695 nd236 _ (by decide +kernel) (by rw [lowC552]; decide)
theorem lowW1423 : Sufficient (asInt ![1,1,1,29,31,33]) ![3,2,1,0,2,1] :=
  useNat rel695 nd236 _ (by decide +kernel) (by rw [lowC553]; decide)
theorem lowW1424 : Sufficient (asInt ![1,1,1,3,29,35]) ![3,2,0,0,0,0] :=
  useNat rel699 nd238 _ (by decide +kernel) (by rw [lowC538]; decide)
theorem lowW1425 : Sufficient (asInt ![1,1,1,25,27,49]) ![2,1,0,2,1,1] :=
  useNat rel700 nd244 _ (by decide +kernel) (by rw [lowC554]; decide)
theorem lowW1426 : Sufficient (asInt ![1,1,1,25,27,49]) ![2,1,0,3,0,1] :=
  useNat rel700 nd244 _ (by decide +kernel) (by rw [lowC555]; decide)
theorem lowW1427 : Sufficient (asInt ![1,1,1,25,27,49]) ![2,1,0,3,1,0] :=
  useNat rel700 nd244 _ (by decide +kernel) (by rw [lowC556]; decide)
theorem lowW1428 : Sufficient (asInt ![1,1,1,3,25,49]) ![3,1,0,0,0,0] :=
  useNat rel701 nd241 _ (by decide +kernel) (by rw [lowC546]; decide)
theorem lowW1429 : Sufficient (asInt ![1,1,1,3,25,51]) ![3,1,0,0,0,0] :=
  useNat rel702 nd241 _ (by decide +kernel) (by rw [lowC546]; decide)
theorem lowW1430 : Sufficient (asInt ![1,1,1,3,5,57]) ![3,2,1,1,0,0] :=
  useNat rel703 nd245 _ (by decide +kernel) (by rw [lowC557]; decide)
theorem lowW1431 : Sufficient (asInt ![1,1,1,3,5,55]) ![3,2,1,1,0,0] :=
  useNat rel704 nd245 _ (by decide +kernel) (by rw [lowC557]; decide)
theorem lowW1432 : Sufficient (asInt ![1,1,1,3,5,37]) ![3,2,1,1,0,0] :=
  useNat rel705 nd245 _ (by decide +kernel) (by rw [lowC557]; decide)
theorem lowW1433 : Sufficient (asInt ![1,1,1,3,5,39]) ![3,2,1,1,0,0] :=
  useNat rel706 nd245 _ (by decide +kernel) (by rw [lowC557]; decide)
theorem lowW1434 : Sufficient (asInt ![1,1,1,5,39,41]) ![3,2,1,0,0,1] :=
  useNat rel707 nd246 _ (by decide +kernel) (by rw [lowC558]; decide)
theorem lowW1435 : Sufficient (asInt ![1,1,1,3,41,47]) ![2,1,0,1,1,0] :=
  useNat rel708 nd238 _ (by decide +kernel) (by rw [lowC537]; decide)
theorem lowW1436 : Sufficient (asInt ![1,1,1,3,41,45]) ![3,2,1,0,3,1] :=
  useNat rel709 nd97 _ (by decide +kernel) (by rw [lowC559]; decide)
theorem lowW1437 : Sufficient (asInt ![1,1,1,3,5,41]) ![3,2,1,1,0,0] :=
  useNat rel710 nd245 _ (by decide +kernel) (by rw [lowC557]; decide)
theorem lowW1438 : Sufficient (asInt ![1,1,1,5,39,41]) ![2,1,0,0,1,3] :=
  useNat rel707 nd246 _ (by decide +kernel) (by rw [lowC560]; decide)
theorem lowW1439 : Sufficient (asInt ![1,1,1,17,35,37]) ![2,1,0,0,1,2] :=
  useNat rel711 nd239 _ (by decide +kernel) (by rw [lowC561]; decide)
theorem lowW1440 : Sufficient (asInt ![1,1,1,17,35,37]) ![2,1,0,0,0,3] :=
  useNat rel711 nd239 _ (by decide +kernel) (by rw [lowC542]; decide)
theorem lowW1441 : Sufficient (asInt ![1,1,1,17,19,53]) ![2,1,0,0,3,0] :=
  useNat rel712 nd243 _ (by decide +kernel) (by rw [lowC551]; decide)
theorem lowW1442 : Sufficient (asInt ![1,1,1,17,19,53]) ![2,1,0,1,2,0] :=
  useNat rel712 nd243 _ (by decide +kernel) (by rw [lowC562]; decide)
theorem lowW1443 : Sufficient (asInt ![1,1,1,17,35,37]) ![3,2,0,0,1,0] :=
  useNat rel711 nd239 _ (by decide +kernel) (by rw [lowC563]; decide)
theorem lowW1444 : Sufficient (asInt ![1,1,1,17,19,53]) ![3,2,0,0,1,0] :=
  useNat rel712 nd243 _ (by decide +kernel) (by rw [lowC564]; decide)
theorem lowW1445 : Sufficient (asInt ![1,1,1,17,19,53]) ![3,2,0,1,0,0] :=
  useNat rel712 nd243 _ (by decide +kernel) (by rw [lowC565]; decide)
theorem lowW1446 : Sufficient (asInt ![1,1,1,17,19,37]) ![2,3,1,1,2,3] :=
  useNat rel386 nd109 _ (by decide +kernel) (by rw [lowC566]; decide)
theorem lowW1447 : Sufficient (asInt ![1,1,1,17,19,37]) ![2,3,1,1,3,2] :=
  useNat rel386 nd109 _ (by decide +kernel) (by rw [lowC567]; decide)
theorem lowW1448 : Sufficient (asInt ![1,1,1,17,19,39]) ![3,2,1,0,1,0] :=
  useNat rel713 nd242 _ (by decide +kernel) (by rw [lowC547]; decide)
theorem lowW1449 : Sufficient (asInt ![1,1,1,3,23,49]) ![3,1,0,0,0,0] :=
  useNat rel714 nd241 _ (by decide +kernel) (by rw [lowC546]; decide)
theorem lowW1450 : Sufficient (asInt ![1,1,1,23,27,51]) ![2,1,0,0,3,3] :=
  useNat rel715 nd105 _ (by decide +kernel) (by rw [lowC568]; decide)
theorem lowW1451 : Sufficient (asInt ![1,1,1,23,27,53]) ![2,1,0,0,1,0] :=
  useNat rel716 nd247 _ (by decide +kernel) (by rw [lowC569]; decide)
theorem lowW1452 : Sufficient (asInt ![1,1,1,23,25,51]) ![2,1,0,0,3,1] :=
  useNat rel717 nd242 _ (by decide +kernel) (by rw [lowC548]; decide)
theorem lowW1453 : Sufficient (asInt ![1,1,1,23,25,27]) ![2,1,0,0,3,3] :=
  useNat rel718 nd236 _ (by decide +kernel) (by rw [lowC530]; decide)
theorem lowW1454 : Sufficient (asInt ![1,1,1,23,27,51]) ![3,2,0,0,2,2] :=
  useNat rel715 nd105 _ (by decide +kernel) (by rw [lowC570]; decide)
theorem lowW1455 : Sufficient (asInt ![1,1,1,23,27,27]) ![2,3,0,0,3,2] :=
  useNat rel719 nd104 _ (by decide +kernel) (by rw [lowC571]; decide)
theorem lowW1456 : Sufficient (asInt ![1,1,1,23,25,51]) ![3,2,1,0,1,0] :=
  useNat rel717 nd242 _ (by decide +kernel) (by rw [lowC547]; decide)
theorem lowW1457 : Sufficient (asInt ![1,1,1,23,25,27]) ![3,2,1,0,1,2] :=
  useNat rel718 nd236 _ (by decide +kernel) (by rw [lowC552]; decide)
theorem lowW1458 : Sufficient (asInt ![1,1,1,23,25,27]) ![3,2,1,0,2,1] :=
  useNat rel718 nd236 _ (by decide +kernel) (by rw [lowC553]; decide)
theorem lowW1459 : Sufficient (asInt ![1,1,1,3,23,51]) ![3,1,0,0,0,0] :=
  useNat rel720 nd241 _ (by decide +kernel) (by rw [lowC546]; decide)
theorem lowW1460 : Sufficient (asInt ![1,1,1,13,15,41]) ![3,2,0,0,1,0] :=
  useNat rel721 nd243 _ (by decide +kernel) (by rw [lowC564]; decide)
theorem lowW1461 : Sufficient (asInt ![1,1,1,13,15,41]) ![3,2,0,1,0,0] :=
  useNat rel721 nd243 _ (by decide +kernel) (by rw [lowC565]; decide)
theorem lowW1462 : Sufficient (asInt ![1,1,1,3,5,9]) ![2,3,1,3,3,1] :=
  useNat rel722 nd248 _ (by decide +kernel) (by rw [lowC572]; decide)
theorem lowW1463 : Sufficient (asInt ![1,1,1,3,7,59]) ![3,1,0,0,0,0] :=
  useNat rel723 nd241 _ (by decide +kernel) (by rw [lowC546]; decide)
theorem lowW1464 : Sufficient (asInt ![1,1,1,3,5,59]) ![3,2,1,1,0,0] :=
  useNat rel724 nd245 _ (by decide +kernel) (by rw [lowC557]; decide)
theorem lowW1465 : Sufficient (asInt ![1,1,1,5,7,9]) ![2,1,0,3,3,1] :=
  useNat rel725 nd249 _ (by decide +kernel) (by rw [lowC573]; decide)
theorem lowW1466 : Sufficient (asInt ![1,1,1,3,7,13]) ![2,1,0,1,1,0] :=
  useNat rel726 nd238 _ (by decide +kernel) (by rw [lowC537]; decide)
theorem lowW1467 : Sufficient (asInt ![1,1,1,3,5,11]) ![2,1,0,1,3,1] :=
  useNat rel727 nd250 _ (by decide +kernel) (by rw [lowC574]; decide)
theorem lowW1468 : Sufficient (asInt ![1,1,1,3,5,13]) ![2,1,0,1,3,0] :=
  useNat rel728 nd245 _ (by decide +kernel) (by rw [lowC575]; decide)
theorem lowW1469 : Sufficient (asInt ![1,1,1,3,7,13]) ![2,1,0,2,0,0] :=
  useNat rel726 nd238 _ (by decide +kernel) (by rw [lowC576]; decide)
theorem lowW1470 : Sufficient (asInt ![1,1,1,3,5,11]) ![2,1,0,2,2,1] :=
  useNat rel727 nd250 _ (by decide +kernel) (by rw [lowC577]; decide)
theorem lowW1471 : Sufficient (asInt ![1,1,1,3,5,13]) ![2,1,0,2,2,0] :=
  useNat rel728 nd245 _ (by decide +kernel) (by rw [lowC578]; decide)
theorem lowW1472 : Sufficient (asInt ![1,1,1,3,5,11]) ![2,1,0,2,3,0] :=
  useNat rel727 nd250 _ (by decide +kernel) (by rw [lowC579]; decide)
theorem lowW1473 : Sufficient (asInt ![1,1,1,3,7,11]) ![2,1,0,3,3,1] :=
  useNat rel729 nd97 _ (by decide +kernel) (by rw [lowC255]; decide)
theorem lowW1474 : Sufficient (asInt ![1,1,1,3,5,11]) ![2,1,0,3,1,1] :=
  useNat rel727 nd250 _ (by decide +kernel) (by rw [lowC580]; decide)
theorem lowW1475 : Sufficient (asInt ![1,1,1,3,5,13]) ![2,1,0,3,1,0] :=
  useNat rel728 nd245 _ (by decide +kernel) (by rw [lowC581]; decide)
theorem lowW1476 : Sufficient (asInt ![1,1,1,3,5,11]) ![3,2,1,0,1,1] :=
  useNat rel727 nd250 _ (by decide +kernel) (by rw [lowC582]; decide)
theorem lowW1477 : Sufficient (asInt ![1,1,1,3,5,11]) ![3,2,0,0,3,0] :=
  useNat rel727 nd250 _ (by decide +kernel) (by rw [lowC583]; decide)
theorem lowW1478 : Sufficient (asInt ![1,1,1,3,5,11]) ![3,2,1,1,1,0] :=
  useNat rel727 nd250 _ (by decide +kernel) (by rw [lowC584]; decide)
theorem lowW1479 : Sufficient (asInt ![1,1,1,3,5,11]) ![3,2,1,2,0,0] :=
  useNat rel727 nd250 _ (by decide +kernel) (by rw [lowC585]; decide)
theorem lowW1480 : Sufficient (asInt ![1,1,1,3,5,13]) ![3,2,1,1,0,0] :=
  useNat rel728 nd245 _ (by decide +kernel) (by rw [lowC557]; decide)
theorem lowW1481 : Sufficient (asInt ![1,1,1,3,7,11]) ![3,2,1,3,1,0] :=
  useNat rel729 nd97 _ (by decide +kernel) (by rw [lowC586]; decide)
theorem lowW1482 : Sufficient (asInt ![1,1,1,3,5,15]) ![3,2,1,1,0,0] :=
  useNat rel730 nd245 _ (by decide +kernel) (by rw [lowC557]; decide)
theorem lowW1483 : Sufficient (asInt ![1,1,1,5,41,43]) ![2,1,0,0,3,1] :=
  useNat rel731 nd246 _ (by decide +kernel) (by rw [lowC587]; decide)
theorem lowW1484 : Sufficient (asInt ![1,1,1,3,39,47]) ![2,1,0,1,0,0] :=
  useNat rel732 nd241 _ (by decide +kernel) (by rw [lowC588]; decide)
theorem lowW1485 : Sufficient (asInt ![1,1,1,3,7,57]) ![2,1,0,1,0,0] :=
  useNat rel733 nd241 _ (by decide +kernel) (by rw [lowC588]; decide)
theorem lowW1486 : Sufficient (asInt ![1,1,1,3,5,57]) ![3,2,1,0,1,0] :=
  useNat rel703 nd245 _ (by decide +kernel) (by rw [lowC589]; decide)
#print axioms lowW1486
