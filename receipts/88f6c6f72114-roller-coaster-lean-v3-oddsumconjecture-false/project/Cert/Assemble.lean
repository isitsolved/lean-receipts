import RollerCoaster.KSound
import Cert.K0
import Cert.K1
import Cert.K2
import Cert.K3
import Cert.K4
import Cert.K5
import Cert.K6
import Cert.K7
import Cert.K8
import Cert.K9
import Cert.K10
import Cert.K11
import Cert.K12
import Cert.K13
import Cert.K14
import Cert.K15
import Cert.K16
import Cert.K17
import Cert.K18
import Cert.K19
import Cert.K20
import Cert.K21
import Cert.K22
import Cert.K23
import Cert.K24
import Cert.K25
import Cert.K26
import Cert.K27
import Cert.K28
import Cert.K29
import Cert.K30
import Cert.K31
import Cert.K32
import Cert.K33
import Cert.K34
import Cert.K35
import Cert.K36
import Cert.K37
import Cert.K38
import Cert.K39
import Cert.K40
import Cert.K41
import Cert.K42
import Cert.K43
import Cert.K44
import Cert.K45
import Cert.K46
import Cert.K47
import Cert.K48
import Cert.K49
import Cert.K50
import Cert.K51
import Cert.K52
import Cert.K53
import Cert.K54
import Cert.K55
import Cert.K56
import Cert.K57
import Cert.K58
import Cert.K59
import Cert.K60
import Cert.K61
import Cert.K62
import Cert.K63
import Cert.K64
import Cert.K65
import Cert.K66
import Cert.K67
import Cert.K68
import Cert.K69
import Cert.K70
import Cert.K71
import Cert.K72
import Cert.K73
import Cert.K74
import Cert.K75
import Cert.K76
import Cert.K77
import Cert.K78
import Cert.K79
import Cert.K80
import Cert.K81
import Cert.K82
import Cert.K83
import Cert.K84
import Cert.K85
import Cert.K86
import Cert.K87
import Cert.K88
import Cert.K89
import Cert.K90
import Cert.K91
import Cert.K92
import Cert.K93
import Cert.K94
import Cert.K95
import Cert.K96
import Cert.K97
import Cert.K98
import Cert.K99
import Cert.K100
import Cert.K101
import Cert.K102
import Cert.K103
import Cert.K104
import Cert.K105
import Cert.K106
import Cert.K107
import Cert.K108
import Cert.K109
import Cert.K110
import Cert.K111
import Cert.K112
import Cert.K113
import Cert.K114
import Cert.K115
import Cert.K116
import Cert.K117
import Cert.K118
import Cert.K119
import Cert.K120
import Cert.K121
import Cert.K122
import Cert.K123
import Cert.K124
import Cert.K125
import Cert.K126
import Cert.K127
import Cert.K128
import Cert.K129
import Cert.K130
import Cert.K131
import Cert.K132
import Cert.K133
import Cert.K134
import Cert.K135
import Cert.K136
import Cert.K137
import Cert.K138
import Cert.K139
import Cert.K140
import Cert.K141
import Cert.K142
import Cert.K143
import Cert.K144
import Cert.K145
import Cert.K146
import Cert.K147
import Cert.K148
import Cert.K149
import Cert.K150
import Cert.K151
import Cert.K152
import Cert.K153
import Cert.K154
import Cert.K155
import Cert.K156
import Cert.K157
import Cert.K158
import Cert.K159

/-! The certificate. `tools/gen_cert.py` makes this file. This file puts the kernel checks together. -/

namespace RC

theorem good233 (H : Hyp 12) : Good 12 (7, (mkSt [6, 5, 1, 3, 2, 0, 4]), 8253) :=
  expand_sound H 3 7 (mkSt [6, 5, 1, 3, 2, 0, 4]) 8253 _ E233 (app_good (leaf_good H L0) nil_good)

theorem good232 (H : Hyp 12) : Good 12 (6, (mkSt [0, 4, 5, 2, 1, 3]), 8945) :=
  expand_sound H 4 6 (mkSt [0, 4, 5, 2, 1, 3]) 8945 _ E232 (app_good (leaf_good H L1) nil_good)

theorem good231 (H : Hyp 12) : Good 12 (6, (mkSt [4, 0, 5, 2, 3, 1]), 8972) :=
  expand_sound H 4 6 (mkSt [4, 0, 5, 2, 3, 1]) 8972 _ E231 (app_good (leaf_good H L2) nil_good)

theorem good230 (H : Hyp 12) : Good 12 (6, (mkSt [1, 4, 3, 5, 0, 2]), 9044) :=
  expand_sound H 4 6 (mkSt [1, 4, 3, 5, 0, 2]) 9044 _ E230 (app_good (leaf_good H L3) nil_good)

theorem good229 (H : Hyp 12) : Good 12 (6, (mkSt [4, 1, 3, 0, 2, 5]), 9456) :=
  expand_sound H 4 6 (mkSt [4, 1, 3, 0, 2, 5]) 9456 _ E229 (app_good (leaf_good H L4) nil_good)

theorem good228 (H : Hyp 12) : Good 12 (6, (mkSt [4, 1, 3, 0, 5, 2]), 9208) :=
  expand_sound H 4 6 (mkSt [4, 1, 3, 0, 5, 2]) 9208 _ E228 (app_good (leaf_good H L5) nil_good)

theorem good227 (H : Hyp 12) : Good 12 (6, (mkSt [4, 1, 3, 5, 0, 2]), 9146) :=
  expand_sound H 4 6 (mkSt [4, 1, 3, 5, 0, 2]) 9146 _ E227 (app_good (leaf_good H L6) nil_good)

theorem good226 (H : Hyp 12) : Good 12 (6, (mkSt [3, 1, 0, 2, 4, 5]), 9714) :=
  expand_sound H 4 6 (mkSt [3, 1, 0, 2, 4, 5]) 9714 _ E226 (app_good (leaf_good H L7) nil_good)

theorem good225 (H : Hyp 12) : Good 12 (6, (mkSt [3, 1, 0, 4, 2, 5]), 9482) :=
  expand_sound H 4 6 (mkSt [3, 1, 0, 4, 2, 5]) 9482 _ E225 (app_good (leaf_good H L8) nil_good)

theorem good224 (H : Hyp 12) : Good 12 (6, (mkSt [3, 1, 0, 4, 5, 2]), 9235) :=
  expand_sound H 4 6 (mkSt [3, 1, 0, 4, 5, 2]) 9235 _ E224 (app_good (leaf_good H L9) (app_good (leaf_good H L10) nil_good))

theorem good223 (H : Hyp 12) : Good 12 (6, (mkSt [3, 1, 4, 5, 0, 2]), 9149) :=
  expand_sound H 4 6 (mkSt [3, 1, 4, 5, 0, 2]) 9149 _ E223 (app_good (leaf_good H L11) nil_good)

theorem good222 (H : Hyp 12) : Good 12 (6, (mkSt [1, 3, 2, 5, 0, 4]), 8972) :=
  expand_sound H 4 6 (mkSt [1, 3, 2, 5, 0, 4]) 8972 _ E222 (app_good (leaf_good H L12) nil_good)

theorem good221 (H : Hyp 12) : Good 12 (6, (mkSt [3, 1, 2, 5, 4, 0]), 8945) :=
  expand_sound H 4 6 (mkSt [3, 1, 2, 5, 4, 0]) 8945 _ E221 (app_good (leaf_good H L13) nil_good)

theorem good220 (H : Hyp 12) : Good 12 (5, (mkSt [4, 3, 0, 1, 2]), 10970) :=
  expand_sound H 5 5 (mkSt [4, 3, 0, 1, 2]) 10970 _ E220 (app_good (leaf_good H L14) nil_good)

theorem good219 (H : Hyp 12) : Good 12 (5, (mkSt [2, 0, 1, 3, 4]), 11020) :=
  expand_sound H 5 5 (mkSt [2, 0, 1, 3, 4]) 11020 _ E219 (app_good (leaf_good H L15) nil_good)

theorem good218 (H : Hyp 12) : Good 12 (5, (mkSt [2, 0, 3, 1, 4]), 10800) :=
  expand_sound H 5 5 (mkSt [2, 0, 3, 1, 4]) 10800 _ E218 (app_good (leaf_good H L16) nil_good)

theorem good217 (H : Hyp 12) : Good 12 (5, (mkSt [4, 1, 3, 0, 2]), 10800) :=
  expand_sound H 5 5 (mkSt [4, 1, 3, 0, 2]) 10800 _ E217 (app_good (leaf_good H L17) nil_good)

theorem good216 (H : Hyp 12) : Good 12 (5, (mkSt [4, 3, 1, 0, 2]), 11020) :=
  expand_sound H 5 5 (mkSt [4, 3, 1, 0, 2]) 11020 _ E216 (app_good (leaf_good H L18) nil_good)

theorem good215 (H : Hyp 12) : Good 12 (5, (mkSt [2, 1, 0, 3, 4]), 10970) :=
  expand_sound H 5 5 (mkSt [2, 1, 0, 3, 4]) 10970 _ E215 (app_good (leaf_good H L19) nil_good)

theorem good214 (H : Hyp 12) : Good 12 (4, (mkSt [0, 3, 1, 2]), 11570) :=
  expand_sound H 6 4 (mkSt [0, 3, 1, 2]) 11570 _ E214 (app_good (leaf_good H L20) nil_good)

theorem good213 (H : Hyp 12) : Good 12 (4, (mkSt [3, 0, 1, 2]), 11739) :=
  expand_sound H 5 4 (mkSt [3, 0, 1, 2]) 11739 _ E213 (app_good (leaf_good H L21) nil_good)

theorem good212 (H : Hyp 12) : Good 12 (4, (mkSt [2, 1, 0, 3]), 11739) :=
  expand_sound H 5 4 (mkSt [2, 1, 0, 3]) 11739 _ E212 (app_good (leaf_good H L22) nil_good)

theorem good211 (H : Hyp 12) : Good 12 (4, (mkSt [2, 1, 3, 0]), 11570) :=
  expand_sound H 6 4 (mkSt [2, 1, 3, 0]) 11570 _ E211 (app_good (leaf_good H L23) nil_good)

theorem good210 (H : Hyp 12) : Good 12 (3, (mkSt [0, 1, 2]), 12763) :=
  expand_sound H 6 3 (mkSt [0, 1, 2]) 12763 _ E210 (app_good (leaf_good H L24) nil_good)

theorem good209 (H : Hyp 12) : Good 12 (3, (mkSt [0, 2, 1]), 12369) :=
  expand_sound H 7 3 (mkSt [0, 2, 1]) 12369 _ E209 (app_good (leaf_good H L25) nil_good)

theorem good208 (H : Hyp 12) : Good 12 (3, (mkSt [1, 2, 0]), 12369) :=
  expand_sound H 7 3 (mkSt [1, 2, 0]) 12369 _ E208 (app_good (leaf_good H L26) nil_good)

theorem good207 (H : Hyp 12) : Good 12 (3, (mkSt [2, 1, 0]), 12763) :=
  expand_sound H 6 3 (mkSt [2, 1, 0]) 12763 _ E207 (app_good (leaf_good H L27) nil_good)

theorem good206 (H : Hyp 17) : Good 17 (6, [(4, 15), (0, 0), (2, 2), (1, 0), (3, 0), (5, 0)], 563417) :=
  expand_sound H 3 6 [(4, 15), (0, 0), (2, 2), (1, 0), (3, 0), (5, 0)] 563417 _ E206 (app_good (leaf_good H L28) nil_good)

theorem good205 (H : Hyp 17) : Good 17 (6, [(4, 15), (0, 0), (2, 2), (3, 2), (1, 0), (5, 0)], 559321) :=
  expand_sound H 3 6 [(4, 15), (0, 0), (2, 2), (3, 2), (1, 0), (5, 0)] 559321 _ E205 (app_good (leaf_good H L29) nil_good)

theorem good204 (H : Hyp 17) : Good 17 (6, [(5, 31), (3, 7), (0, 0), (2, 2), (1, 0), (4, 0)], 563417) :=
  expand_sound H 3 6 [(5, 31), (3, 7), (0, 0), (2, 2), (1, 0), (4, 0)] 563417 _ E204 (app_good (leaf_good H L30) nil_good)

theorem good203 (H : Hyp 17) : Good 17 (6, [(2, 3), (5, 27), (0, 0), (1, 0), (4, 8), (3, 0)], 549081) :=
  expand_sound H 3 6 [(2, 3), (5, 27), (0, 0), (1, 0), (4, 8), (3, 0)] 549081 _ E203 (app_good (leaf_good H L31) (app_good (leaf_good H L32) nil_good))

theorem good202 (H : Hyp 17) : Good 17 (6, [(5, 31), (2, 3), (0, 0), (1, 0), (4, 8), (3, 0)], 555225) :=
  expand_sound H 3 6 [(5, 31), (2, 3), (0, 0), (1, 0), (4, 8), (3, 0)] 555225 _ E202 (app_good (leaf_good H L33) (app_good (leaf_good H L34) nil_good))

theorem good201 (H : Hyp 17) : Good 17 (6, [(2, 3), (0, 0), (4, 10), (1, 0), (3, 0), (5, 0)], 555225) :=
  expand_sound H 3 6 [(2, 3), (0, 0), (4, 10), (1, 0), (3, 0), (5, 0)] 555225 _ E201 (app_good (leaf_good H L35) (app_good (leaf_good H L36) (app_good (leaf_good H L37) (app_good (leaf_good H L38) (app_good (leaf_good H L39) nil_good)))))

theorem good200 (H : Hyp 17) : Good 17 (6, [(2, 3), (0, 0), (4, 10), (1, 0), (5, 8), (3, 0)], 540889) :=
  expand_sound H 3 6 [(2, 3), (0, 0), (4, 10), (1, 0), (5, 8), (3, 0)] 540889 _ E200 (app_good (leaf_good H L40) (app_good (leaf_good H L41) (app_good (leaf_good H L42) (app_good (leaf_good H L43) (app_good (leaf_good H L44) (app_good (leaf_good H L45) (app_good (leaf_good H L46) (app_good (leaf_good H L47) (app_good (leaf_good H L48) (app_good (leaf_good H L49) (app_good (leaf_good H L50) nil_good)))))))))))

theorem good199 (H : Hyp 17) : Good 17 (6, [(2, 3), (0, 0), (4, 10), (5, 10), (1, 0), (3, 0)], 538841) :=
  expand_sound H 3 6 [(2, 3), (0, 0), (4, 10), (5, 10), (1, 0), (3, 0)] 538841 _ E199 (app_good (leaf_good H L51) (app_good (leaf_good H L52) (app_good (leaf_good H L53) (app_good (leaf_good H L54) (app_good (leaf_good H L55) (app_good (leaf_good H L56) (app_good (leaf_good H L57) (app_good (leaf_good H L58) (app_good (leaf_good H L59) (app_good (leaf_good H L60) (app_good (leaf_good H L61) nil_good)))))))))))

theorem good198 (H : Hyp 17) : Good 17 (6, [(2, 3), (0, 0), (5, 26), (4, 10), (1, 0), (3, 0)], 549081) :=
  expand_sound H 3 6 [(2, 3), (0, 0), (5, 26), (4, 10), (1, 0), (3, 0)] 549081 _ E198 (app_good (leaf_good H L62) (app_good (leaf_good H L63) nil_good))

theorem good197 (H : Hyp 17) : Good 17 (6, [(2, 3), (5, 27), (0, 0), (4, 10), (1, 0), (3, 0)], 549081) :=
  expand_sound H 3 6 [(2, 3), (5, 27), (0, 0), (4, 10), (1, 0), (3, 0)] 549081 _ E197 (app_good (leaf_good H L64) (app_good (leaf_good H L65) (app_good (leaf_good H L66) (app_good (leaf_good H L67) nil_good))))

theorem good196 (H : Hyp 17) : Good 17 (6, [(5, 31), (2, 3), (0, 0), (4, 10), (1, 0), (3, 0)], 555225) :=
  expand_sound H 3 6 [(5, 31), (2, 3), (0, 0), (4, 10), (1, 0), (3, 0)] 555225 _ E196 (app_good (leaf_good H L68) (app_good (leaf_good H L69) (app_good (leaf_good H L70) (app_good (leaf_good H L71) (app_good (leaf_good H L72) nil_good)))))

theorem good195 (H : Hyp 17) : Good 17 (9, [(6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (1, 0), (7, 40), (3, 0), (5, 0)], 398297) :=
  expand_sound H 4 9 [(6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (1, 0), (7, 40), (3, 0), (5, 0)] 398297 _ E195 (app_good (leaf_good H L73) nil_good)

theorem good194 (H : Hyp 17) : Good 17 (9, [(6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (1, 0), (7, 40), (3, 0), (5, 0)], 398297) :=
  expand_sound H 3 9 [(6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (1, 0), (7, 40), (3, 0), (5, 0)] 398297 _ E194 (app_good (leaf_good H L74) (app_good (leaf_good H L75) nil_good))

theorem good193 (H : Hyp 17) : Good 17 (9, [(6, 63), (2, 3), (8, 187), (4, 11), (0, 0), (1, 0), (7, 40), (3, 0), (5, 0)], 400089) :=
  expand_sound H 3 9 [(6, 63), (2, 3), (8, 187), (4, 11), (0, 0), (1, 0), (7, 40), (3, 0), (5, 0)] 400089 _ E193 (app_good (leaf_good H L76) nil_good)

theorem good192 (H : Hyp 17) : Good 17 (9, [(6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (7, 42), (1, 0), (3, 0), (5, 0)], 398297) :=
  expand_sound H 3 9 [(6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (7, 42), (1, 0), (3, 0), (5, 0)] 398297 _ E192 (app_good (leaf_good H L77) (app_good (leaf_good H L78) nil_good))

theorem good191 (H : Hyp 17) : Good 17 (9, [(6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (7, 42), (1, 0), (3, 0), (5, 0)], 398297) :=
  expand_sound H 3 9 [(6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (7, 42), (1, 0), (3, 0), (5, 0)] 398297 _ E191 (app_good (leaf_good H L79) (app_good (leaf_good H L80) (app_good (leaf_good H L81) nil_good)))

theorem good190 (H : Hyp 17) : Good 17 (9, [(6, 63), (2, 3), (8, 187), (4, 11), (0, 0), (7, 42), (1, 0), (3, 0), (5, 0)], 400089) :=
  expand_sound H 3 9 [(6, 63), (2, 3), (8, 187), (4, 11), (0, 0), (7, 42), (1, 0), (3, 0), (5, 0)] 400089 _ E190 (app_good (leaf_good H L82) (app_good (leaf_good H L83) nil_good))

theorem good189 (H : Hyp 17) : Good 17 (6, [(2, 3), (4, 11), (0, 0), (1, 0), (3, 0), (5, 0)], 553177) :=
  expand_sound H 3 6 [(2, 3), (4, 11), (0, 0), (1, 0), (3, 0), (5, 0)] 553177 _ E189 (app_good (leaf_good H L84) (app_good (leaf_good H L85) (app_good (leaf_good H L86) (app_good (leaf_good H L87) (app_good (single_good (good190 H)) (app_good (single_good (good191 H)) (app_good (single_good (good192 H)) (app_good (leaf_good H L88) (app_good (single_good (good193 H)) (app_good (single_good (good194 H)) (app_good (single_good (good195 H)) (app_good (leaf_good H L89) (app_good (leaf_good H L90) (app_good (leaf_good H L91) (app_good (leaf_good H L92) (app_good (leaf_good H L93) (app_good (leaf_good H L94) (app_good (leaf_good H L95) nil_good))))))))))))))))))

theorem good188 (H : Hyp 17) : Good 17 (9, [(6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (1, 0), (5, 8), (3, 0), (7, 0)], 399321) :=
  expand_sound H 3 9 [(6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (1, 0), (5, 8), (3, 0), (7, 0)] 399321 _ E188 (app_good (leaf_good H L96) (app_good (leaf_good H L97) (app_good (leaf_good H L98) (app_good (leaf_good H L99) (app_good (leaf_good H L100) (app_good (leaf_good H L101) (app_good (leaf_good H L102) (app_good (leaf_good H L103) (app_good (leaf_good H L104) (app_good (leaf_good H L105) (app_good (leaf_good H L106) (app_good (leaf_good H L107) nil_good))))))))))))

theorem good187 (H : Hyp 17) : Good 17 (9, [(6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (1, 0), (5, 8), (3, 0), (7, 0)], 399321) :=
  expand_sound H 3 9 [(6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (1, 0), (5, 8), (3, 0), (7, 0)] 399321 _ E187 (app_good (leaf_good H L108) (app_good (leaf_good H L109) (app_good (leaf_good H L110) (app_good (leaf_good H L111) (app_good (leaf_good H L112) (app_good (leaf_good H L113) (app_good (leaf_good H L114) (app_good (leaf_good H L115) (app_good (leaf_good H L116) (app_good (leaf_good H L117) (app_good (leaf_good H L118) (app_good (leaf_good H L119) (app_good (leaf_good H L120) (app_good (leaf_good H L121) (app_good (leaf_good H L122) (app_good (leaf_good H L123) (app_good (leaf_good H L124) (app_good (leaf_good H L125) (app_good (leaf_good H L126) nil_good)))))))))))))))))))

theorem good186 (H : Hyp 17) : Good 17 (9, [(6, 63), (2, 3), (8, 187), (4, 11), (0, 0), (1, 0), (5, 8), (3, 0), (7, 0)], 401113) :=
  expand_sound H 3 9 [(6, 63), (2, 3), (8, 187), (4, 11), (0, 0), (1, 0), (5, 8), (3, 0), (7, 0)] 401113 _ E186 (app_good (leaf_good H L127) (app_good (leaf_good H L128) (app_good (leaf_good H L129) (app_good (leaf_good H L130) (app_good (leaf_good H L131) (app_good (leaf_good H L132) (app_good (leaf_good H L133) (app_good (leaf_good H L134) (app_good (leaf_good H L135) nil_good)))))))))

theorem good185 (H : Hyp 17) : Good 17 (9, [(6, 63), (8, 191), (2, 3), (4, 11), (0, 0), (1, 0), (5, 8), (3, 0), (7, 0)], 401881) :=
  expand_sound H 3 9 [(6, 63), (8, 191), (2, 3), (4, 11), (0, 0), (1, 0), (5, 8), (3, 0), (7, 0)] 401881 _ E185 (app_good (leaf_good H L136) (app_good (leaf_good H L137) nil_good))

theorem good184 (H : Hyp 17) : Good 17 (9, [(6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (1, 0), (5, 8), (7, 8), (3, 0)], 397785) :=
  expand_sound H 4 9 [(6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (1, 0), (5, 8), (7, 8), (3, 0)] 397785 _ E184 (app_good (leaf_good H L138) (app_good (leaf_good H L139) (app_good (leaf_good H L140) nil_good)))

theorem good183 (H : Hyp 17) : Good 17 (9, [(6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (1, 0), (5, 8), (7, 8), (3, 0)], 397785) :=
  expand_sound H 3 9 [(6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (1, 0), (5, 8), (7, 8), (3, 0)] 397785 _ E183 (app_good (leaf_good H L141) (app_good (leaf_good H L142) (app_good (leaf_good H L143) (app_good (leaf_good H L144) (app_good (leaf_good H L145) (app_good (leaf_good H L146) nil_good))))))

theorem good182 (H : Hyp 17) : Good 17 (9, [(6, 63), (2, 3), (8, 187), (4, 11), (0, 0), (1, 0), (5, 8), (7, 8), (3, 0)], 399577) :=
  expand_sound H 3 9 [(6, 63), (2, 3), (8, 187), (4, 11), (0, 0), (1, 0), (5, 8), (7, 8), (3, 0)] 399577 _ E182 (app_good (leaf_good H L147) (app_good (leaf_good H L148) nil_good))

theorem good181 (H : Hyp 17) : Good 17 (9, [(6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (7, 42), (1, 0), (5, 8), (3, 0)], 398297) :=
  expand_sound H 4 9 [(6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (7, 42), (1, 0), (5, 8), (3, 0)] 398297 _ E181 (app_good (leaf_good H L149) nil_good)

theorem good180 (H : Hyp 17) : Good 17 (6, [(2, 3), (4, 11), (0, 0), (1, 0), (5, 8), (3, 0)], 538841) :=
  expand_sound H 3 6 [(2, 3), (4, 11), (0, 0), (1, 0), (5, 8), (3, 0)] 538841 _ E180 (app_good (leaf_good H L150) (app_good (leaf_good H L151) (app_good (leaf_good H L152) (app_good (single_good (good181 H)) (app_good (leaf_good H L153) (app_good (leaf_good H L154) (app_good (leaf_good H L155) (app_good (leaf_good H L156) (app_good (leaf_good H L157) (app_good (single_good (good182 H)) (app_good (single_good (good183 H)) (app_good (single_good (good184 H)) (app_good (leaf_good H L158) (app_good (single_good (good185 H)) (app_good (single_good (good186 H)) (app_good (single_good (good187 H)) (app_good (single_good (good188 H)) (app_good (leaf_good H L159) (app_good (leaf_good H L160) (app_good (leaf_good H L161) (app_good (leaf_good H L162) (app_good (leaf_good H L163) (app_good (leaf_good H L164) (app_good (leaf_good H L165) (app_good (leaf_good H L166) (app_good (leaf_good H L167) (app_good (leaf_good H L168) (app_good (leaf_good H L169) (app_good (leaf_good H L170) (app_good (leaf_good H L171) (app_good (leaf_good H L172) (app_good (leaf_good H L173) nil_good))))))))))))))))))))))))))))))))

theorem good179 (H : Hyp 17) : Good 17 (9, [(2, 3), (6, 59), (4, 11), (0, 0), (8, 170), (5, 10), (1, 0), (3, 0), (7, 0)], 398809) :=
  expand_sound H 3 9 [(2, 3), (6, 59), (4, 11), (0, 0), (8, 170), (5, 10), (1, 0), (3, 0), (7, 0)] 398809 _ E179 (app_good (leaf_good H L174) (app_good (leaf_good H L175) (app_good (leaf_good H L176) (app_good (leaf_good H L177) (app_good (leaf_good H L178) (app_good (leaf_good H L179) (app_good (leaf_good H L180) (app_good (leaf_good H L181) (app_good (leaf_good H L182) nil_good)))))))))

theorem good178 (H : Hyp 17) : Good 17 (9, [(2, 3), (6, 59), (4, 11), (8, 171), (0, 0), (5, 10), (1, 0), (3, 0), (7, 0)], 398809) :=
  expand_sound H 3 9 [(2, 3), (6, 59), (4, 11), (8, 171), (0, 0), (5, 10), (1, 0), (3, 0), (7, 0)] 398809 _ E178 (app_good (leaf_good H L183) (app_good (leaf_good H L184) (app_good (leaf_good H L185) (app_good (leaf_good H L186) (app_good (leaf_good H L187) (app_good (leaf_good H L188) (app_good (leaf_good H L189) (app_good (leaf_good H L190) (app_good (leaf_good H L191) (app_good (leaf_good H L192) (app_good (leaf_good H L193) (app_good (leaf_good H L194) (app_good (leaf_good H L195) (app_good (leaf_good H L196) (app_good (leaf_good H L197) (app_good (leaf_good H L198) (app_good (leaf_good H L199) nil_good)))))))))))))))))

theorem good177 (H : Hyp 17) : Good 17 (9, [(2, 3), (6, 59), (8, 187), (4, 11), (0, 0), (5, 10), (1, 0), (3, 0), (7, 0)], 400601) :=
  expand_sound H 3 9 [(2, 3), (6, 59), (8, 187), (4, 11), (0, 0), (5, 10), (1, 0), (3, 0), (7, 0)] 400601 _ E177 (app_good (leaf_good H L200) (app_good (leaf_good H L201) (app_good (leaf_good H L202) (app_good (leaf_good H L203) (app_good (leaf_good H L204) (app_good (leaf_good H L205) (app_good (leaf_good H L206) nil_good)))))))

theorem good176 (H : Hyp 17) : Good 17 (9, [(2, 3), (6, 59), (4, 11), (0, 0), (8, 170), (5, 10), (1, 0), (7, 8), (3, 0)], 397273) :=
  expand_sound H 4 9 [(2, 3), (6, 59), (4, 11), (0, 0), (8, 170), (5, 10), (1, 0), (7, 8), (3, 0)] 397273 _ E176 (app_good (leaf_good H L207) (app_good (leaf_good H L208) nil_good))

theorem good175 (H : Hyp 17) : Good 17 (9, [(2, 3), (6, 59), (4, 11), (8, 171), (0, 0), (5, 10), (1, 0), (7, 8), (3, 0)], 397273) :=
  expand_sound H 4 9 [(2, 3), (6, 59), (4, 11), (8, 171), (0, 0), (5, 10), (1, 0), (7, 8), (3, 0)] 397273 _ E175 (app_good (leaf_good H L209) (app_good (leaf_good H L210) (app_good (leaf_good H L211) nil_good)))

theorem good174 (H : Hyp 17) : Good 17 (9, [(2, 3), (6, 59), (8, 187), (4, 11), (0, 0), (5, 10), (1, 0), (7, 8), (3, 0)], 399065) :=
  expand_sound H 4 9 [(2, 3), (6, 59), (8, 187), (4, 11), (0, 0), (5, 10), (1, 0), (7, 8), (3, 0)] 399065 _ E174 (app_good (leaf_good H L212) nil_good)

theorem good173 (H : Hyp 17) : Good 17 (9, [(2, 3), (6, 59), (4, 11), (8, 171), (0, 0), (5, 10), (7, 10), (1, 0), (3, 0)], 397273) :=
  expand_sound H 4 9 [(2, 3), (6, 59), (4, 11), (8, 171), (0, 0), (5, 10), (7, 10), (1, 0), (3, 0)] 397273 _ E173 (app_good (leaf_good H L213) nil_good)

theorem good172 (H : Hyp 17) : Good 17 (12, [(6, 63), (10, 959), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (1, 0), (9, 136), (3, 0), (11, 128), (7, 0)], 257721) :=
  expand_sound H 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (1, 0), (9, 136), (3, 0), (11, 128), (7, 0)] 257721 _ E172 (app_good (leaf_good H L214) nil_good)

theorem good171 (H : Hyp 17) : Good 17 (12, [(6, 63), (10, 959), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (1, 0), (9, 136), (11, 136), (3, 0), (7, 0)], 257497) :=
  expand_sound H 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (1, 0), (9, 136), (11, 136), (3, 0), (7, 0)] 257497 _ E171 (app_good (leaf_good H L215) nil_good)

theorem good170 (H : Hyp 17) : Good 17 (12, [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (1, 0), (9, 136), (3, 0), (7, 0), (11, 0)], 263769) :=
  expand_sound H 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (1, 0), (9, 136), (3, 0), (7, 0), (11, 0)] 263769 _ E170 (app_good (leaf_good H L216) nil_good)

theorem good169 (H : Hyp 17) : Good 17 (12, [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (1, 0), (9, 136), (3, 0), (11, 128), (7, 0)], 259705) :=
  expand_sound H 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (1, 0), (9, 136), (3, 0), (11, 128), (7, 0)] 259705 _ E169 (app_good (leaf_good H L217) (app_good (leaf_good H L218) nil_good))

theorem good168 (H : Hyp 17) : Good 17 (12, [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (1, 0), (9, 136), (11, 136), (3, 0), (7, 0)], 259481) :=
  expand_sound H 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (1, 0), (9, 136), (11, 136), (3, 0), (7, 0)] 259481 _ E168 (app_good (leaf_good H L219) (app_good (leaf_good H L220) nil_good))

theorem good167 (H : Hyp 17) : Good 17 (12, [(6, 63), (10, 959), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (9, 138), (1, 0), (3, 0), (11, 128), (7, 0)], 257657) :=
  expand_sound H 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (9, 138), (1, 0), (3, 0), (11, 128), (7, 0)] 257657 _ E167 (app_good (leaf_good H L221) nil_good)

theorem good166 (H : Hyp 17) : Good 17 (12, [(6, 63), (10, 959), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (9, 138), (1, 0), (11, 136), (3, 0), (7, 0)], 257433) :=
  expand_sound H 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (9, 138), (1, 0), (11, 136), (3, 0), (7, 0)] 257433 _ E166 (app_good (leaf_good H L222) nil_good)

theorem good165 (H : Hyp 17) : Good 17 (12, [(6, 63), (10, 959), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (9, 138), (11, 138), (1, 0), (3, 0), (7, 0)], 257401) :=
  expand_sound H 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (9, 138), (11, 138), (1, 0), (3, 0), (7, 0)] 257401 _ E165 (app_good (leaf_good H L223) nil_good)

theorem good164 (H : Hyp 17) : Good 17 (12, [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (9, 138), (1, 0), (3, 0), (7, 0), (11, 0)], 263705) :=
  expand_sound H 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (9, 138), (1, 0), (3, 0), (7, 0), (11, 0)] 263705 _ E164 (app_good (leaf_good H L224) nil_good)

theorem good163 (H : Hyp 17) : Good 17 (12, [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (9, 138), (1, 0), (3, 0), (11, 128), (7, 0)], 259641) :=
  expand_sound H 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (9, 138), (1, 0), (3, 0), (11, 128), (7, 0)] 259641 _ E163 (app_good (leaf_good H L225) nil_good)

theorem good162 (H : Hyp 17) : Good 17 (12, [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (9, 138), (1, 0), (11, 136), (3, 0), (7, 0)], 259417) :=
  expand_sound H 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (9, 138), (1, 0), (11, 136), (3, 0), (7, 0)] 259417 _ E162 (app_good (leaf_good H L226) nil_good)

theorem good161 (H : Hyp 17) : Good 17 (12, [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (9, 138), (11, 138), (1, 0), (3, 0), (7, 0)], 259385) :=
  expand_sound H 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (9, 138), (11, 138), (1, 0), (3, 0), (7, 0)] 259385 _ E161 (app_good (leaf_good H L227) nil_good)

theorem good160 (H : Hyp 17) : Good 17 (9, [(6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (1, 0), (3, 0), (7, 0)], 398809) :=
  expand_sound H 3 9 [(6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (1, 0), (3, 0), (7, 0)] 398809 _ E160 (app_good (leaf_good H L228) (app_good (leaf_good H L229) (app_good (leaf_good H L230) (app_good (leaf_good H L231) (app_good (leaf_good H L232) (app_good (leaf_good H L233) (app_good (leaf_good H L234) (app_good (leaf_good H L235) (app_good (leaf_good H L236) (app_good (leaf_good H L237) (app_good (leaf_good H L238) (app_good (single_good (good161 H)) (app_good (single_good (good162 H)) (app_good (single_good (good163 H)) (app_good (single_good (good164 H)) (app_good (leaf_good H L239) (app_good (leaf_good H L240) (app_good (single_good (good165 H)) (app_good (single_good (good166 H)) (app_good (single_good (good167 H)) (app_good (leaf_good H L241) (app_good (leaf_good H L242) (app_good (leaf_good H L243) (app_good (leaf_good H L244) (app_good (leaf_good H L245) (app_good (leaf_good H L246) (app_good (leaf_good H L247) (app_good (leaf_good H L248) (app_good (leaf_good H L249) (app_good (leaf_good H L250) (app_good (leaf_good H L251) (app_good (single_good (good168 H)) (app_good (single_good (good169 H)) (app_good (single_good (good170 H)) (app_good (leaf_good H L252) (app_good (leaf_good H L253) (app_good (leaf_good H L254) (app_good (single_good (good171 H)) (app_good (single_good (good172 H)) (app_good (leaf_good H L255) (app_good (leaf_good H L256) (app_good (leaf_good H L257) (app_good (leaf_good H L258) (app_good (leaf_good H L259) (app_good (leaf_good H L260) (app_good (leaf_good H L261) (app_good (leaf_good H L262) (app_good (leaf_good H L263) (app_good (leaf_good H L264) (app_good (leaf_good H L265) (app_good (leaf_good H L266) (app_good (leaf_good H L267) (app_good (leaf_good H L268) (app_good (leaf_good H L269) (app_good (leaf_good H L270) (app_good (leaf_good H L271) (app_good (leaf_good H L272) nil_good)))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem good159 (H : Hyp 17) : Good 17 (12, [(6, 63), (2, 3), (10, 955), (4, 11), (8, 171), (0, 0), (5, 10), (1, 0), (9, 136), (3, 0), (11, 128), (7, 0)], 257561) :=
  expand_sound H 3 12 [(6, 63), (2, 3), (10, 955), (4, 11), (8, 171), (0, 0), (5, 10), (1, 0), (9, 136), (3, 0), (11, 128), (7, 0)] 257561 _ E159 (app_good (leaf_good H L273) nil_good)

theorem good158 (H : Hyp 17) : Good 17 (12, [(6, 63), (2, 3), (10, 955), (4, 11), (8, 171), (0, 0), (5, 10), (1, 0), (9, 136), (11, 136), (3, 0), (7, 0)], 257337) :=
  expand_sound H 3 12 [(6, 63), (2, 3), (10, 955), (4, 11), (8, 171), (0, 0), (5, 10), (1, 0), (9, 136), (11, 136), (3, 0), (7, 0)] 257337 _ E158 (app_good (leaf_good H L274) nil_good)

theorem good157 (H : Hyp 17) : Good 17 (12, [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (1, 0), (9, 136), (3, 0), (7, 0), (11, 0)], 261689) :=
  expand_sound H 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (1, 0), (9, 136), (3, 0), (7, 0), (11, 0)] 261689 _ E157 (app_good (leaf_good H L275) nil_good)

theorem good156 (H : Hyp 17) : Good 17 (12, [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (1, 0), (9, 136), (3, 0), (11, 128), (7, 0)], 257625) :=
  expand_sound H 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (1, 0), (9, 136), (3, 0), (11, 128), (7, 0)] 257625 _ E156 (app_good (leaf_good H L276) nil_good)

theorem good155 (H : Hyp 17) : Good 17 (12, [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (1, 0), (9, 136), (11, 136), (3, 0), (7, 0)], 257401) :=
  expand_sound H 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (1, 0), (9, 136), (11, 136), (3, 0), (7, 0)] 257401 _ E155 (app_good (leaf_good H L277) nil_good)

theorem good154 (H : Hyp 17) : Good 17 (12, [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (1, 0), (9, 136), (3, 0), (7, 0), (11, 0)], 263673) :=
  expand_sound H 2 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (1, 0), (9, 136), (3, 0), (7, 0), (11, 0)] 263673 _ E154 (app_good (leaf_good H L278) (app_good (leaf_good H L279) nil_good))

theorem good153 (H : Hyp 17) : Good 17 (12, [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (1, 0), (9, 136), (3, 0), (11, 128), (7, 0)], 259609) :=
  expand_sound H 2 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (1, 0), (9, 136), (3, 0), (11, 128), (7, 0)] 259609 _ E153 (app_good (leaf_good H L280) (app_good (leaf_good H L281) nil_good))

theorem good152 (H : Hyp 17) : Good 17 (12, [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (1, 0), (9, 136), (11, 136), (3, 0), (7, 0)], 259385) :=
  expand_sound H 2 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (1, 0), (9, 136), (11, 136), (3, 0), (7, 0)] 259385 _ E152 (app_good (leaf_good H L282) (app_good (leaf_good H L283) nil_good))

theorem good151 (H : Hyp 17) : Good 17 (12, [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (9, 138), (1, 0), (3, 0), (7, 0), (11, 0)], 261625) :=
  expand_sound H 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (9, 138), (1, 0), (3, 0), (7, 0), (11, 0)] 261625 _ E151 (app_good (leaf_good H L284) nil_good)

theorem good150 (H : Hyp 17) : Good 17 (12, [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (9, 138), (1, 0), (3, 0), (11, 128), (7, 0)], 257561) :=
  expand_sound H 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (9, 138), (1, 0), (3, 0), (11, 128), (7, 0)] 257561 _ E150 (app_good (leaf_good H L285) nil_good)

theorem good149 (H : Hyp 17) : Good 17 (12, [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (9, 138), (1, 0), (11, 136), (3, 0), (7, 0)], 257337) :=
  expand_sound H 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (9, 138), (1, 0), (11, 136), (3, 0), (7, 0)] 257337 _ E149 (app_good (leaf_good H L286) nil_good)

theorem good148 (H : Hyp 17) : Good 17 (12, [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (9, 138), (11, 138), (1, 0), (3, 0), (7, 0)], 257305) :=
  expand_sound H 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (9, 138), (11, 138), (1, 0), (3, 0), (7, 0)] 257305 _ E148 (app_good (leaf_good H L287) nil_good)

theorem good147 (H : Hyp 17) : Good 17 (12, [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (9, 138), (1, 0), (3, 0), (7, 0), (11, 0)], 263609) :=
  expand_sound H 2 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (9, 138), (1, 0), (3, 0), (7, 0), (11, 0)] 263609 _ E147 (app_good (leaf_good H L288) (app_good (leaf_good H L289) nil_good))

theorem good146 (H : Hyp 17) : Good 17 (12, [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (9, 138), (1, 0), (3, 0), (11, 128), (7, 0)], 259545) :=
  expand_sound H 2 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (9, 138), (1, 0), (3, 0), (11, 128), (7, 0)] 259545 _ E146 (app_good (leaf_good H L290) (app_good (leaf_good H L291) nil_good))

theorem good145 (H : Hyp 17) : Good 17 (12, [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (9, 138), (1, 0), (11, 136), (3, 0), (7, 0)], 259321) :=
  expand_sound H 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (9, 138), (1, 0), (11, 136), (3, 0), (7, 0)] 259321 _ E145 (app_good (leaf_good H L292) nil_good)

theorem good144 (H : Hyp 17) : Good 17 (12, [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (9, 138), (11, 138), (1, 0), (3, 0), (7, 0)], 259289) :=
  expand_sound H 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (9, 138), (11, 138), (1, 0), (3, 0), (7, 0)] 259289 _ E144 (app_good (leaf_good H L293) nil_good)

theorem good143 (H : Hyp 17) : Good 17 (9, [(6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (1, 0), (3, 0), (7, 0)], 398809) :=
  expand_sound H 3 9 [(6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (1, 0), (3, 0), (7, 0)] 398809 _ E143 (app_good (leaf_good H L294) (app_good (leaf_good H L295) (app_good (leaf_good H L296) (app_good (leaf_good H L297) (app_good (leaf_good H L298) (app_good (leaf_good H L299) (app_good (leaf_good H L300) (app_good (leaf_good H L301) (app_good (leaf_good H L302) (app_good (leaf_good H L303) (app_good (leaf_good H L304) (app_good (leaf_good H L305) (app_good (leaf_good H L306) (app_good (leaf_good H L307) (app_good (leaf_good H L308) (app_good (leaf_good H L309) (app_good (leaf_good H L310) (app_good (leaf_good H L311) (app_good (leaf_good H L312) (app_good (leaf_good H L313) (app_good (leaf_good H L314) (app_good (single_good (good144 H)) (app_good (single_good (good145 H)) (app_good (single_good (good146 H)) (app_good (single_good (good147 H)) (app_good (leaf_good H L315) (app_good (leaf_good H L316) (app_good (leaf_good H L317) (app_good (single_good (good148 H)) (app_good (single_good (good149 H)) (app_good (single_good (good150 H)) (app_good (single_good (good151 H)) (app_good (leaf_good H L318) (app_good (leaf_good H L319) (app_good (leaf_good H L320) (app_good (leaf_good H L321) (app_good (leaf_good H L322) (app_good (leaf_good H L323) (app_good (leaf_good H L324) (app_good (leaf_good H L325) (app_good (leaf_good H L326) (app_good (leaf_good H L327) (app_good (leaf_good H L328) (app_good (single_good (good152 H)) (app_good (single_good (good153 H)) (app_good (single_good (good154 H)) (app_good (leaf_good H L329) (app_good (leaf_good H L330) (app_good (leaf_good H L331) (app_good (single_good (good155 H)) (app_good (single_good (good156 H)) (app_good (single_good (good157 H)) (app_good (leaf_good H L332) (app_good (leaf_good H L333) (app_good (single_good (good158 H)) (app_good (single_good (good159 H)) (app_good (leaf_good H L334) (app_good (leaf_good H L335) (app_good (leaf_good H L336) (app_good (leaf_good H L337) (app_good (leaf_good H L338) (app_good (leaf_good H L339) (app_good (leaf_good H L340) (app_good (leaf_good H L341) (app_good (leaf_good H L342) (app_good (leaf_good H L343) (app_good (leaf_good H L344) (app_good (leaf_good H L345) (app_good (leaf_good H L346) (app_good (leaf_good H L347) (app_good (leaf_good H L348) (app_good (leaf_good H L349) nil_good))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem good142 (H : Hyp 17) : Good 17 (12, [(10, 1023), (6, 63), (2, 3), (8, 187), (4, 11), (0, 0), (5, 10), (1, 0), (9, 136), (3, 0), (11, 128), (7, 0)], 259865) :=
  expand_sound H 2 12 [(10, 1023), (6, 63), (2, 3), (8, 187), (4, 11), (0, 0), (5, 10), (1, 0), (9, 136), (3, 0), (11, 128), (7, 0)] 259865 _ E142 (app_good (leaf_good H L350) nil_good)

theorem good141 (H : Hyp 17) : Good 17 (9, [(6, 63), (2, 3), (8, 187), (4, 11), (0, 0), (5, 10), (1, 0), (3, 0), (7, 0)], 400601) :=
  expand_sound H 3 9 [(6, 63), (2, 3), (8, 187), (4, 11), (0, 0), (5, 10), (1, 0), (3, 0), (7, 0)] 400601 _ E141 (app_good (leaf_good H L351) (app_good (leaf_good H L352) (app_good (leaf_good H L353) (app_good (leaf_good H L354) (app_good (leaf_good H L355) (app_good (leaf_good H L356) (app_good (leaf_good H L357) (app_good (leaf_good H L358) (app_good (leaf_good H L359) (app_good (leaf_good H L360) (app_good (leaf_good H L361) (app_good (leaf_good H L362) (app_good (leaf_good H L363) (app_good (leaf_good H L364) (app_good (leaf_good H L365) (app_good (leaf_good H L366) (app_good (leaf_good H L367) (app_good (leaf_good H L368) (app_good (leaf_good H L369) (app_good (leaf_good H L370) (app_good (leaf_good H L371) (app_good (leaf_good H L372) (app_good (leaf_good H L373) (app_good (leaf_good H L374) (app_good (leaf_good H L375) (app_good (single_good (good142 H)) (app_good (leaf_good H L376) (app_good (leaf_good H L377) (app_good (leaf_good H L378) (app_good (leaf_good H L379) (app_good (leaf_good H L380) (app_good (leaf_good H L381) (app_good (leaf_good H L382) (app_good (leaf_good H L383) (app_good (leaf_good H L384) (app_good (leaf_good H L385) (app_good (leaf_good H L386) (app_good (leaf_good H L387) (app_good (leaf_good H L388) (app_good (leaf_good H L389) (app_good (leaf_good H L390) (app_good (leaf_good H L391) (app_good (leaf_good H L392) (app_good (leaf_good H L393) (app_good (leaf_good H L394) (app_good (leaf_good H L395) nil_good))))))))))))))))))))))))))))))))))))))))))))))

theorem good140 (H : Hyp 17) : Good 17 (9, [(6, 63), (8, 191), (2, 3), (4, 11), (0, 0), (5, 10), (1, 0), (3, 0), (7, 0)], 401369) :=
  expand_sound H 3 9 [(6, 63), (8, 191), (2, 3), (4, 11), (0, 0), (5, 10), (1, 0), (3, 0), (7, 0)] 401369 _ E140 (app_good (leaf_good H L396) (app_good (leaf_good H L397) (app_good (leaf_good H L398) (app_good (leaf_good H L399) (app_good (leaf_good H L400) (app_good (leaf_good H L401) (app_good (leaf_good H L402) (app_good (leaf_good H L403) (app_good (leaf_good H L404) (app_good (leaf_good H L405) (app_good (leaf_good H L406) (app_good (leaf_good H L407) (app_good (leaf_good H L408) (app_good (leaf_good H L409) (app_good (leaf_good H L410) (app_good (leaf_good H L411) nil_good))))))))))))))))

theorem good139 (H : Hyp 17) : Good 17 (12, [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (1, 0), (9, 136), (7, 8), (3, 0), (11, 0)], 263513) :=
  expand_sound H 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (1, 0), (9, 136), (7, 8), (3, 0), (11, 0)] 263513 _ E139 (app_good (leaf_good H L412) nil_good)

theorem good138 (H : Hyp 17) : Good 17 (12, [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (9, 138), (1, 0), (7, 8), (3, 0), (11, 0)], 263449) :=
  expand_sound H 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (9, 138), (1, 0), (7, 8), (3, 0), (11, 0)] 263449 _ E138 (app_good (leaf_good H L413) nil_good)

theorem good137 (H : Hyp 17) : Good 17 (12, [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (9, 138), (1, 0), (7, 8), (11, 8), (3, 0)], 263225) :=
  expand_sound H 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (9, 138), (1, 0), (7, 8), (11, 8), (3, 0)] 263225 _ E137 (app_good (leaf_good H L414) nil_good)

theorem good136 (H : Hyp 17) : Good 17 (9, [(6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (1, 0), (7, 8), (3, 0)], 397273) :=
  expand_sound H 3 9 [(6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (1, 0), (7, 8), (3, 0)] 397273 _ E136 (app_good (leaf_good H L415) (app_good (leaf_good H L416) (app_good (leaf_good H L417) (app_good (leaf_good H L418) (app_good (single_good (good137 H)) (app_good (single_good (good138 H)) (app_good (leaf_good H L419) (app_good (leaf_good H L420) (app_good (leaf_good H L421) (app_good (leaf_good H L422) (app_good (leaf_good H L423) (app_good (leaf_good H L424) (app_good (leaf_good H L425) (app_good (single_good (good139 H)) (app_good (leaf_good H L426) (app_good (leaf_good H L427) (app_good (leaf_good H L428) (app_good (leaf_good H L429) (app_good (leaf_good H L430) (app_good (leaf_good H L431) (app_good (leaf_good H L432) (app_good (leaf_good H L433) (app_good (leaf_good H L434) (app_good (leaf_good H L435) (app_good (leaf_good H L436) (app_good (leaf_good H L437) (app_good (leaf_good H L438) (app_good (leaf_good H L439) (app_good (leaf_good H L440) (app_good (leaf_good H L441) (app_good (leaf_good H L442) (app_good (leaf_good H L443) nil_good))))))))))))))))))))))))))))))))

theorem good135 (H : Hyp 17) : Good 17 (12, [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (1, 0), (9, 136), (7, 8), (3, 0), (11, 0)], 261433) :=
  expand_sound H 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (1, 0), (9, 136), (7, 8), (3, 0), (11, 0)] 261433 _ E135 (app_good (leaf_good H L444) nil_good)

theorem good134 (H : Hyp 17) : Good 17 (12, [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (1, 0), (9, 136), (7, 8), (11, 8), (3, 0)], 261209) :=
  expand_sound H 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (1, 0), (9, 136), (7, 8), (11, 8), (3, 0)] 261209 _ E134 (app_good (leaf_good H L445) nil_good)

theorem good133 (H : Hyp 17) : Good 17 (12, [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (1, 0), (9, 136), (7, 8), (3, 0), (11, 0)], 263417) :=
  expand_sound H 2 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (1, 0), (9, 136), (7, 8), (3, 0), (11, 0)] 263417 _ E133 (app_good (leaf_good H L446) (app_good (leaf_good H L447) nil_good))

theorem good132 (H : Hyp 17) : Good 17 (12, [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (1, 0), (9, 136), (7, 8), (11, 8), (3, 0)], 263193) :=
  expand_sound H 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (1, 0), (9, 136), (7, 8), (11, 8), (3, 0)] 263193 _ E132 (app_good (leaf_good H L448) nil_good)

theorem good131 (H : Hyp 17) : Good 17 (12, [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (9, 138), (1, 0), (7, 8), (3, 0), (11, 0)], 261369) :=
  expand_sound H 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (9, 138), (1, 0), (7, 8), (3, 0), (11, 0)] 261369 _ E131 (app_good (leaf_good H L449) nil_good)

theorem good130 (H : Hyp 17) : Good 17 (12, [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (9, 138), (1, 0), (7, 8), (11, 8), (3, 0)], 261145) :=
  expand_sound H 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (9, 138), (1, 0), (7, 8), (11, 8), (3, 0)] 261145 _ E130 (app_good (leaf_good H L450) nil_good)

theorem good129 (H : Hyp 17) : Good 17 (12, [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (9, 138), (1, 0), (7, 8), (3, 0), (11, 0)], 263353) :=
  expand_sound H 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (9, 138), (1, 0), (7, 8), (3, 0), (11, 0)] 263353 _ E129 (app_good (leaf_good H L451) nil_good)

theorem good128 (H : Hyp 17) : Good 17 (12, [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (9, 138), (1, 0), (7, 8), (11, 8), (3, 0)], 263129) :=
  expand_sound H 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (9, 138), (1, 0), (7, 8), (11, 8), (3, 0)] 263129 _ E128 (app_good (leaf_good H L452) nil_good)

theorem good127 (H : Hyp 17) : Good 17 (9, [(6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (1, 0), (7, 8), (3, 0)], 397273) :=
  expand_sound H 3 9 [(6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (1, 0), (7, 8), (3, 0)] 397273 _ E127 (app_good (leaf_good H L453) (app_good (leaf_good H L454) (app_good (leaf_good H L455) (app_good (leaf_good H L456) (app_good (leaf_good H L457) (app_good (leaf_good H L458) (app_good (leaf_good H L459) (app_good (leaf_good H L460) (app_good (leaf_good H L461) (app_good (leaf_good H L462) (app_good (single_good (good128 H)) (app_good (single_good (good129 H)) (app_good (leaf_good H L463) (app_good (leaf_good H L464) (app_good (single_good (good130 H)) (app_good (single_good (good131 H)) (app_good (leaf_good H L465) (app_good (leaf_good H L466) (app_good (leaf_good H L467) (app_good (leaf_good H L468) (app_good (leaf_good H L469) (app_good (leaf_good H L470) (app_good (single_good (good132 H)) (app_good (single_good (good133 H)) (app_good (leaf_good H L471) (app_good (leaf_good H L472) (app_good (single_good (good134 H)) (app_good (single_good (good135 H)) (app_good (leaf_good H L473) (app_good (leaf_good H L474) (app_good (leaf_good H L475) (app_good (leaf_good H L476) (app_good (leaf_good H L477) (app_good (leaf_good H L478) (app_good (leaf_good H L479) (app_good (leaf_good H L480) (app_good (leaf_good H L481) (app_good (leaf_good H L482) (app_good (leaf_good H L483) (app_good (leaf_good H L484) (app_good (leaf_good H L485) (app_good (leaf_good H L486) (app_good (leaf_good H L487) (app_good (leaf_good H L488) (app_good (leaf_good H L489) (app_good (leaf_good H L490) nil_good))))))))))))))))))))))))))))))))))))))))))))))

theorem good126 (H : Hyp 17) : Good 17 (9, [(6, 63), (2, 3), (8, 187), (4, 11), (0, 0), (5, 10), (1, 0), (7, 8), (3, 0)], 399065) :=
  expand_sound H 3 9 [(6, 63), (2, 3), (8, 187), (4, 11), (0, 0), (5, 10), (1, 0), (7, 8), (3, 0)] 399065 _ E126 (app_good (leaf_good H L491) (app_good (leaf_good H L492) (app_good (leaf_good H L493) (app_good (leaf_good H L494) (app_good (leaf_good H L495) (app_good (leaf_good H L496) (app_good (leaf_good H L497) (app_good (leaf_good H L498) (app_good (leaf_good H L499) (app_good (leaf_good H L500) (app_good (leaf_good H L501) (app_good (leaf_good H L502) (app_good (leaf_good H L503) (app_good (leaf_good H L504) (app_good (leaf_good H L505) (app_good (leaf_good H L506) (app_good (leaf_good H L507) (app_good (leaf_good H L508) (app_good (leaf_good H L509) (app_good (leaf_good H L510) (app_good (leaf_good H L511) (app_good (leaf_good H L512) (app_good (leaf_good H L513) (app_good (leaf_good H L514) nil_good))))))))))))))))))))))))

theorem good125 (H : Hyp 17) : Good 17 (9, [(6, 63), (8, 191), (2, 3), (4, 11), (0, 0), (5, 10), (1, 0), (7, 8), (3, 0)], 399833) :=
  expand_sound H 3 9 [(6, 63), (8, 191), (2, 3), (4, 11), (0, 0), (5, 10), (1, 0), (7, 8), (3, 0)] 399833 _ E125 (app_good (leaf_good H L515) (app_good (leaf_good H L516) (app_good (leaf_good H L517) (app_good (leaf_good H L518) (app_good (leaf_good H L519) (app_good (leaf_good H L520) (app_good (leaf_good H L521) (app_good (leaf_good H L522) nil_good))))))))

theorem good124 (H : Hyp 17) : Good 17 (9, [(6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (7, 10), (1, 0), (3, 0)], 397273) :=
  expand_sound H 3 9 [(6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (5, 10), (7, 10), (1, 0), (3, 0)] 397273 _ E124 (app_good (leaf_good H L523) (app_good (leaf_good H L524) (app_good (leaf_good H L525) (app_good (leaf_good H L526) (app_good (leaf_good H L527) (app_good (leaf_good H L528) (app_good (leaf_good H L529) (app_good (leaf_good H L530) (app_good (leaf_good H L531) (app_good (leaf_good H L532) (app_good (leaf_good H L533) (app_good (leaf_good H L534) (app_good (leaf_good H L535) (app_good (leaf_good H L536) nil_good))))))))))))))

theorem good123 (H : Hyp 17) : Good 17 (9, [(6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (7, 10), (1, 0), (3, 0)], 397273) :=
  expand_sound H 3 9 [(6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (5, 10), (7, 10), (1, 0), (3, 0)] 397273 _ E123 (app_good (leaf_good H L537) (app_good (leaf_good H L538) (app_good (leaf_good H L539) (app_good (leaf_good H L540) (app_good (leaf_good H L541) (app_good (leaf_good H L542) (app_good (leaf_good H L543) (app_good (leaf_good H L544) (app_good (leaf_good H L545) (app_good (leaf_good H L546) (app_good (leaf_good H L547) (app_good (leaf_good H L548) (app_good (leaf_good H L549) (app_good (leaf_good H L550) (app_good (leaf_good H L551) (app_good (leaf_good H L552) (app_good (leaf_good H L553) (app_good (leaf_good H L554) nil_good))))))))))))))))))

theorem good122 (H : Hyp 17) : Good 17 (9, [(6, 63), (2, 3), (8, 187), (4, 11), (0, 0), (5, 10), (7, 10), (1, 0), (3, 0)], 399065) :=
  expand_sound H 3 9 [(6, 63), (2, 3), (8, 187), (4, 11), (0, 0), (5, 10), (7, 10), (1, 0), (3, 0)] 399065 _ E122 (app_good (leaf_good H L555) (app_good (leaf_good H L556) (app_good (leaf_good H L557) (app_good (leaf_good H L558) (app_good (leaf_good H L559) (app_good (leaf_good H L560) (app_good (leaf_good H L561) (app_good (leaf_good H L562) nil_good))))))))

theorem good121 (H : Hyp 17) : Good 17 (9, [(6, 63), (8, 191), (2, 3), (4, 11), (0, 0), (5, 10), (7, 10), (1, 0), (3, 0)], 399833) :=
  expand_sound H 3 9 [(6, 63), (8, 191), (2, 3), (4, 11), (0, 0), (5, 10), (7, 10), (1, 0), (3, 0)] 399833 _ E121 (app_good (leaf_good H L563) (app_good (leaf_good H L564) (app_good (leaf_good H L565) nil_good)))

theorem good120 (H : Hyp 17) : Good 17 (6, [(2, 3), (4, 11), (0, 0), (5, 10), (1, 0), (3, 0)], 536793) :=
  expand_sound H 3 6 [(2, 3), (4, 11), (0, 0), (5, 10), (1, 0), (3, 0)] 536793 _ E120 (app_good (leaf_good H L566) (app_good (leaf_good H L567) (app_good (single_good (good121 H)) (app_good (single_good (good122 H)) (app_good (single_good (good123 H)) (app_good (single_good (good124 H)) (app_good (leaf_good H L568) (app_good (single_good (good125 H)) (app_good (single_good (good126 H)) (app_good (single_good (good127 H)) (app_good (single_good (good136 H)) (app_good (leaf_good H L569) (app_good (single_good (good140 H)) (app_good (single_good (good141 H)) (app_good (single_good (good143 H)) (app_good (single_good (good160 H)) (app_good (leaf_good H L570) (app_good (leaf_good H L571) (app_good (single_good (good173 H)) (app_good (leaf_good H L572) (app_good (single_good (good174 H)) (app_good (single_good (good175 H)) (app_good (single_good (good176 H)) (app_good (leaf_good H L573) (app_good (single_good (good177 H)) (app_good (single_good (good178 H)) (app_good (single_good (good179 H)) (app_good (leaf_good H L574) (app_good (leaf_good H L575) (app_good (leaf_good H L576) (app_good (leaf_good H L577) nil_good)))))))))))))))))))))))))))))))

theorem good119 (H : Hyp 17) : Good 17 (9, [(6, 63), (2, 3), (4, 11), (8, 171), (5, 11), (0, 0), (1, 0), (3, 0), (7, 0)], 399577) :=
  expand_sound H 4 9 [(6, 63), (2, 3), (4, 11), (8, 171), (5, 11), (0, 0), (1, 0), (3, 0), (7, 0)] 399577 _ E119 (app_good (leaf_good H L578) (app_good (leaf_good H L579) (app_good (leaf_good H L580) nil_good)))

theorem good118 (H : Hyp 17) : Good 17 (9, [(6, 63), (2, 3), (8, 187), (4, 11), (5, 11), (0, 0), (1, 0), (3, 0), (7, 0)], 401369) :=
  expand_sound H 4 9 [(6, 63), (2, 3), (8, 187), (4, 11), (5, 11), (0, 0), (1, 0), (3, 0), (7, 0)] 401369 _ E118 (app_good (leaf_good H L581) (app_good (leaf_good H L582) nil_good))

theorem good117 (H : Hyp 17) : Good 17 (6, [(2, 3), (4, 11), (5, 11), (0, 0), (1, 0), (3, 0)], 536793) :=
  expand_sound H 3 6 [(2, 3), (4, 11), (5, 11), (0, 0), (1, 0), (3, 0)] 536793 _ E117 (app_good (leaf_good H L583) (app_good (leaf_good H L584) (app_good (leaf_good H L585) (app_good (leaf_good H L586) (app_good (leaf_good H L587) (app_good (leaf_good H L588) (app_good (leaf_good H L589) (app_good (leaf_good H L590) (app_good (single_good (good118 H)) (app_good (single_good (good119 H)) (app_good (leaf_good H L591) (app_good (leaf_good H L592) (app_good (leaf_good H L593) (app_good (leaf_good H L594) (app_good (leaf_good H L595) (app_good (leaf_good H L596) (app_good (leaf_good H L597) nil_good)))))))))))))))))

theorem good116 (H : Hyp 17) : Good 17 (6, [(2, 3), (5, 27), (4, 11), (0, 0), (1, 0), (3, 0)], 551129) :=
  expand_sound H 3 6 [(2, 3), (5, 27), (4, 11), (0, 0), (1, 0), (3, 0)] 551129 _ E116 (app_good (leaf_good H L598) (app_good (leaf_good H L599) (app_good (leaf_good H L600) nil_good)))

theorem good115 (H : Hyp 17) : Good 17 (6, [(5, 31), (2, 3), (4, 11), (0, 0), (1, 0), (3, 0)], 557273) :=
  expand_sound H 3 6 [(5, 31), (2, 3), (4, 11), (0, 0), (1, 0), (3, 0)] 557273 _ E115 (app_good (leaf_good H L601) (app_good (leaf_good H L602) (app_good (leaf_good H L603) (app_good (leaf_good H L604) (app_good (leaf_good H L605) nil_good)))))

theorem good114 (H : Hyp 17) : Good 17 (6, [(4, 15), (2, 3), (0, 0), (1, 0), (3, 0), (5, 0)], 557273) :=
  expand_sound H 3 6 [(4, 15), (2, 3), (0, 0), (1, 0), (3, 0), (5, 0)] 557273 _ E114 (app_good (leaf_good H L606) (app_good (leaf_good H L607) (app_good (leaf_good H L608) (app_good (leaf_good H L609) (app_good (leaf_good H L610) (app_good (leaf_good H L611) (app_good (leaf_good H L612) nil_good)))))))

theorem good113 (H : Hyp 17) : Good 17 (6, [(4, 15), (2, 3), (0, 0), (1, 0), (5, 8), (3, 0)], 542937) :=
  expand_sound H 3 6 [(4, 15), (2, 3), (0, 0), (1, 0), (5, 8), (3, 0)] 542937 _ E113 (app_good (leaf_good H L613) (app_good (leaf_good H L614) (app_good (leaf_good H L615) (app_good (leaf_good H L616) (app_good (leaf_good H L617) (app_good (leaf_good H L618) (app_good (leaf_good H L619) (app_good (leaf_good H L620) (app_good (leaf_good H L621) (app_good (leaf_good H L622) (app_good (leaf_good H L623) (app_good (leaf_good H L624) (app_good (leaf_good H L625) (app_good (leaf_good H L626) (app_good (leaf_good H L627) (app_good (leaf_good H L628) (app_good (leaf_good H L629) (app_good (leaf_good H L630) (app_good (leaf_good H L631) (app_good (leaf_good H L632) (app_good (leaf_good H L633) nil_good)))))))))))))))))))))

theorem good112 (H : Hyp 17) : Good 17 (6, [(4, 15), (2, 3), (0, 0), (5, 10), (1, 0), (3, 0)], 540889) :=
  expand_sound H 3 6 [(4, 15), (2, 3), (0, 0), (5, 10), (1, 0), (3, 0)] 540889 _ E112 (app_good (leaf_good H L634) (app_good (leaf_good H L635) (app_good (leaf_good H L636) (app_good (leaf_good H L637) (app_good (leaf_good H L638) (app_good (leaf_good H L639) (app_good (leaf_good H L640) (app_good (leaf_good H L641) (app_good (leaf_good H L642) (app_good (leaf_good H L643) (app_good (leaf_good H L644) (app_good (leaf_good H L645) (app_good (leaf_good H L646) (app_good (leaf_good H L647) (app_good (leaf_good H L648) (app_good (leaf_good H L649) (app_good (leaf_good H L650) (app_good (leaf_good H L651) (app_good (leaf_good H L652) (app_good (leaf_good H L653) (app_good (leaf_good H L654) (app_good (leaf_good H L655) (app_good (leaf_good H L656) (app_good (leaf_good H L657) nil_good))))))))))))))))))))))))

theorem good111 (H : Hyp 17) : Good 17 (6, [(4, 15), (2, 3), (5, 11), (0, 0), (1, 0), (3, 0)], 540889) :=
  expand_sound H 3 6 [(4, 15), (2, 3), (5, 11), (0, 0), (1, 0), (3, 0)] 540889 _ E111 (app_good (leaf_good H L658) (app_good (leaf_good H L659) (app_good (leaf_good H L660) (app_good (leaf_good H L661) (app_good (leaf_good H L662) (app_good (leaf_good H L663) (app_good (leaf_good H L664) (app_good (leaf_good H L665) nil_good))))))))

theorem good110 (H : Hyp 17) : Good 17 (6, [(2, 3), (0, 0), (5, 26), (3, 2), (1, 0), (4, 0)], 549081) :=
  expand_sound H 3 6 [(2, 3), (0, 0), (5, 26), (3, 2), (1, 0), (4, 0)] 549081 _ E110 (app_good (leaf_good H L666) nil_good)

theorem good109 (H : Hyp 17) : Good 17 (6, [(2, 3), (5, 27), (0, 0), (3, 2), (1, 0), (4, 0)], 549081) :=
  expand_sound H 3 6 [(2, 3), (5, 27), (0, 0), (3, 2), (1, 0), (4, 0)] 549081 _ E109 (app_good (leaf_good H L667) (app_good (leaf_good H L668) nil_good))

theorem good108 (H : Hyp 17) : Good 17 (6, [(5, 31), (2, 3), (0, 0), (3, 2), (1, 0), (4, 0)], 555225) :=
  expand_sound H 3 6 [(5, 31), (2, 3), (0, 0), (3, 2), (1, 0), (4, 0)] 555225 _ E108 (app_good (leaf_good H L669) (app_good (leaf_good H L670) (app_good (leaf_good H L671) nil_good)))

theorem good107 (H : Hyp 17) : Good 17 (6, [(2, 3), (5, 27), (0, 0), (3, 2), (4, 2), (1, 0)], 549081) :=
  expand_sound H 3 6 [(2, 3), (5, 27), (0, 0), (3, 2), (4, 2), (1, 0)] 549081 _ E107 (app_good (leaf_good H L672) nil_good)

theorem good106 (H : Hyp 17) : Good 17 (6, [(5, 31), (2, 3), (0, 0), (3, 2), (4, 2), (1, 0)], 555225) :=
  expand_sound H 3 6 [(5, 31), (2, 3), (0, 0), (3, 2), (4, 2), (1, 0)] 555225 _ E106 (app_good (leaf_good H L673) (app_good (leaf_good H L674) nil_good))

theorem good105 (H : Hyp 17) : Good 17 (6, [(2, 3), (0, 0), (4, 10), (3, 2), (1, 0), (5, 0)], 551129) :=
  expand_sound H 3 6 [(2, 3), (0, 0), (4, 10), (3, 2), (1, 0), (5, 0)] 551129 _ E105 (app_good (leaf_good H L675) (app_good (leaf_good H L676) (app_good (leaf_good H L677) (app_good (leaf_good H L678) (app_good (leaf_good H L679) (app_good (leaf_good H L680) (app_good (leaf_good H L681) (app_good (leaf_good H L682) (app_good (leaf_good H L683) nil_good)))))))))

theorem good104 (H : Hyp 17) : Good 17 (6, [(2, 3), (0, 0), (4, 10), (3, 2), (5, 2), (1, 0)], 549081) :=
  expand_sound H 3 6 [(2, 3), (0, 0), (4, 10), (3, 2), (5, 2), (1, 0)] 549081 _ E104 (app_good (leaf_good H L684) (app_good (leaf_good H L685) (app_good (leaf_good H L686) (app_good (leaf_good H L687) nil_good))))

theorem good103 (H : Hyp 17) : Good 17 (6, [(2, 3), (5, 27), (0, 0), (4, 10), (3, 2), (1, 0)], 553177) :=
  expand_sound H 3 6 [(2, 3), (5, 27), (0, 0), (4, 10), (3, 2), (1, 0)] 553177 _ E103 (app_good (leaf_good H L688) nil_good)

theorem good102 (H : Hyp 17) : Good 17 (6, [(5, 31), (2, 3), (0, 0), (4, 10), (3, 2), (1, 0)], 559321) :=
  expand_sound H 3 6 [(5, 31), (2, 3), (0, 0), (4, 10), (3, 2), (1, 0)] 559321 _ E102 (app_good (leaf_good H L689) (app_good (leaf_good H L690) nil_good))

theorem good101 (H : Hyp 17) : Good 17 (9, [(2, 3), (6, 59), (4, 11), (0, 0), (8, 170), (3, 2), (1, 0), (7, 32), (5, 0)], 397273) :=
  expand_sound H 4 9 [(2, 3), (6, 59), (4, 11), (0, 0), (8, 170), (3, 2), (1, 0), (7, 32), (5, 0)] 397273 _ E101 (app_good (leaf_good H L691) (app_good (leaf_good H L692) nil_good))

theorem good100 (H : Hyp 17) : Good 17 (9, [(2, 3), (6, 59), (4, 11), (8, 171), (0, 0), (3, 2), (1, 0), (7, 32), (5, 0)], 397273) :=
  expand_sound H 4 9 [(2, 3), (6, 59), (4, 11), (8, 171), (0, 0), (3, 2), (1, 0), (7, 32), (5, 0)] 397273 _ E100 (app_good (leaf_good H L693) (app_good (leaf_good H L694) nil_good))

theorem good99 (H : Hyp 17) : Good 17 (9, [(2, 3), (6, 59), (8, 187), (4, 11), (0, 0), (3, 2), (1, 0), (7, 32), (5, 0)], 399065) :=
  expand_sound H 4 9 [(2, 3), (6, 59), (8, 187), (4, 11), (0, 0), (3, 2), (1, 0), (7, 32), (5, 0)] 399065 _ E99 (app_good (leaf_good H L695) nil_good)

theorem good98 (H : Hyp 17) : Good 17 (9, [(2, 3), (6, 59), (4, 11), (0, 0), (8, 170), (3, 2), (7, 34), (1, 0), (5, 0)], 397273) :=
  expand_sound H 4 9 [(2, 3), (6, 59), (4, 11), (0, 0), (8, 170), (3, 2), (7, 34), (1, 0), (5, 0)] 397273 _ E98 (app_good (leaf_good H L696) (app_good (leaf_good H L697) nil_good))

theorem good97 (H : Hyp 17) : Good 17 (9, [(2, 3), (6, 59), (4, 11), (8, 171), (0, 0), (3, 2), (7, 34), (1, 0), (5, 0)], 397273) :=
  expand_sound H 3 9 [(2, 3), (6, 59), (4, 11), (8, 171), (0, 0), (3, 2), (7, 34), (1, 0), (5, 0)] 397273 _ E97 (app_good (leaf_good H L698) (app_good (leaf_good H L699) (app_good (leaf_good H L700) (app_good (leaf_good H L701) nil_good))))

theorem good96 (H : Hyp 17) : Good 17 (9, [(2, 3), (6, 59), (8, 187), (4, 11), (0, 0), (3, 2), (7, 34), (1, 0), (5, 0)], 399065) :=
  expand_sound H 3 9 [(2, 3), (6, 59), (8, 187), (4, 11), (0, 0), (3, 2), (7, 34), (1, 0), (5, 0)] 399065 _ E96 (app_good (leaf_good H L702) (app_good (leaf_good H L703) nil_good))

theorem good95 (H : Hyp 17) : Good 17 (9, [(2, 3), (6, 59), (4, 11), (0, 0), (8, 170), (7, 42), (3, 2), (1, 0), (5, 0)], 397785) :=
  expand_sound H 4 9 [(2, 3), (6, 59), (4, 11), (0, 0), (8, 170), (7, 42), (3, 2), (1, 0), (5, 0)] 397785 _ E95 (app_good (leaf_good H L704) nil_good)

theorem good94 (H : Hyp 17) : Good 17 (9, [(2, 3), (6, 59), (4, 11), (8, 171), (0, 0), (7, 42), (3, 2), (1, 0), (5, 0)], 397785) :=
  expand_sound H 4 9 [(2, 3), (6, 59), (4, 11), (8, 171), (0, 0), (7, 42), (3, 2), (1, 0), (5, 0)] 397785 _ E94 (app_good (leaf_good H L705) nil_good)

theorem good93 (H : Hyp 17) : Good 17 (9, [(2, 3), (6, 59), (8, 187), (4, 11), (0, 0), (7, 42), (3, 2), (1, 0), (5, 0)], 399577) :=
  expand_sound H 3 9 [(2, 3), (6, 59), (8, 187), (4, 11), (0, 0), (7, 42), (3, 2), (1, 0), (5, 0)] 399577 _ E93 (app_good (leaf_good H L706) nil_good)

theorem good92 (H : Hyp 17) : Good 17 (12, [(6, 63), (10, 959), (2, 3), (4, 11), (0, 0), (8, 170), (11, 682), (3, 2), (1, 0), (7, 32), (5, 0), (9, 0)], 251257) :=
  expand_sound H 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (0, 0), (8, 170), (11, 682), (3, 2), (1, 0), (7, 32), (5, 0), (9, 0)] 251257 _ E92 (app_good (leaf_good H L707) nil_good)

theorem good91 (H : Hyp 17) : Good 17 (12, [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (3, 2), (1, 0), (11, 672), (7, 32), (5, 0), (9, 0)], 253369) :=
  expand_sound H 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (3, 2), (1, 0), (11, 672), (7, 32), (5, 0), (9, 0)] 253369 _ E91 (app_good (leaf_good H L708) nil_good)

theorem good90 (H : Hyp 17) : Good 17 (12, [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (3, 2), (11, 674), (1, 0), (7, 32), (5, 0), (9, 0)], 253337) :=
  expand_sound H 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (3, 2), (11, 674), (1, 0), (7, 32), (5, 0), (9, 0)] 253337 _ E90 (app_good (leaf_good H L709) nil_good)

theorem good89 (H : Hyp 17) : Good 17 (12, [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (11, 682), (3, 2), (1, 0), (7, 32), (5, 0), (9, 0)], 253241) :=
  expand_sound H 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (11, 682), (3, 2), (1, 0), (7, 32), (5, 0), (9, 0)] 253241 _ E89 (app_good (leaf_good H L710) nil_good)

theorem good88 (H : Hyp 17) : Good 17 (12, [(6, 63), (10, 959), (2, 3), (4, 11), (0, 0), (8, 170), (11, 682), (3, 2), (1, 0), (7, 32), (9, 32), (5, 0)], 250361) :=
  expand_sound H 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (0, 0), (8, 170), (11, 682), (3, 2), (1, 0), (7, 32), (9, 32), (5, 0)] 250361 _ E88 (app_good (leaf_good H L711) nil_good)

theorem good87 (H : Hyp 17) : Good 17 (12, [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (11, 682), (3, 2), (1, 0), (7, 32), (9, 32), (5, 0)], 252345) :=
  expand_sound H 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (11, 682), (3, 2), (1, 0), (7, 32), (9, 32), (5, 0)] 252345 _ E87 (app_good (leaf_good H L712) nil_good)

theorem good86 (H : Hyp 17) : Good 17 (9, [(6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (3, 2), (1, 0), (7, 32), (5, 0)], 397273) :=
  expand_sound H 3 9 [(6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (3, 2), (1, 0), (7, 32), (5, 0)] 397273 _ E86 (app_good (single_good (good87 H)) (app_good (leaf_good H L713) (app_good (leaf_good H L714) (app_good (single_good (good88 H)) (app_good (leaf_good H L715) (app_good (leaf_good H L716) (app_good (leaf_good H L717) (app_good (single_good (good89 H)) (app_good (single_good (good90 H)) (app_good (single_good (good91 H)) (app_good (leaf_good H L718) (app_good (single_good (good92 H)) (app_good (leaf_good H L719) (app_good (leaf_good H L720) (app_good (leaf_good H L721) (app_good (leaf_good H L722) (app_good (leaf_good H L723) nil_good)))))))))))))))))

theorem good85 (H : Hyp 17) : Good 17 (12, [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (0, 0), (11, 682), (3, 2), (1, 0), (7, 32), (5, 0), (9, 0)], 251161) :=
  expand_sound H 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (0, 0), (11, 682), (3, 2), (1, 0), (7, 32), (5, 0), (9, 0)] 251161 _ E85 (app_good (leaf_good H L724) nil_good)

theorem good84 (H : Hyp 17) : Good 17 (12, [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (3, 2), (1, 0), (11, 672), (7, 32), (5, 0), (9, 0)], 253273) :=
  expand_sound H 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (3, 2), (1, 0), (11, 672), (7, 32), (5, 0), (9, 0)] 253273 _ E84 (app_good (leaf_good H L725) nil_good)

theorem good83 (H : Hyp 17) : Good 17 (12, [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (3, 2), (11, 674), (1, 0), (7, 32), (5, 0), (9, 0)], 253241) :=
  expand_sound H 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (3, 2), (11, 674), (1, 0), (7, 32), (5, 0), (9, 0)] 253241 _ E83 (app_good (leaf_good H L726) nil_good)

theorem good82 (H : Hyp 17) : Good 17 (12, [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (11, 682), (3, 2), (1, 0), (7, 32), (5, 0), (9, 0)], 253145) :=
  expand_sound H 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (11, 682), (3, 2), (1, 0), (7, 32), (5, 0), (9, 0)] 253145 _ E82 (app_good (leaf_good H L727) nil_good)

theorem good81 (H : Hyp 17) : Good 17 (12, [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (11, 683), (0, 0), (3, 2), (1, 0), (7, 32), (5, 0), (9, 0)], 253145) :=
  expand_sound H 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (11, 683), (0, 0), (3, 2), (1, 0), (7, 32), (5, 0), (9, 0)] 253145 _ E81 (app_good (leaf_good H L728) nil_good)

theorem good80 (H : Hyp 17) : Good 17 (12, [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (0, 0), (11, 682), (3, 2), (1, 0), (7, 32), (9, 32), (5, 0)], 250265) :=
  expand_sound H 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (0, 0), (11, 682), (3, 2), (1, 0), (7, 32), (9, 32), (5, 0)] 250265 _ E80 (app_good (leaf_good H L729) nil_good)

theorem good79 (H : Hyp 17) : Good 17 (12, [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (3, 2), (1, 0), (11, 672), (7, 32), (9, 32), (5, 0)], 252377) :=
  expand_sound H 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (3, 2), (1, 0), (11, 672), (7, 32), (9, 32), (5, 0)] 252377 _ E79 (app_good (leaf_good H L730) nil_good)

theorem good78 (H : Hyp 17) : Good 17 (12, [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (3, 2), (11, 674), (1, 0), (7, 32), (9, 32), (5, 0)], 252345) :=
  expand_sound H 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (3, 2), (11, 674), (1, 0), (7, 32), (9, 32), (5, 0)] 252345 _ E78 (app_good (leaf_good H L731) nil_good)

theorem good77 (H : Hyp 17) : Good 17 (12, [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (11, 682), (3, 2), (1, 0), (7, 32), (9, 32), (5, 0)], 252249) :=
  expand_sound H 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (11, 682), (3, 2), (1, 0), (7, 32), (9, 32), (5, 0)] 252249 _ E77 (app_good (leaf_good H L732) nil_good)

theorem good76 (H : Hyp 17) : Good 17 (12, [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (11, 683), (0, 0), (3, 2), (1, 0), (7, 32), (9, 32), (5, 0)], 252249) :=
  expand_sound H 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (11, 683), (0, 0), (3, 2), (1, 0), (7, 32), (9, 32), (5, 0)] 252249 _ E76 (app_good (leaf_good H L733) nil_good)

theorem good75 (H : Hyp 17) : Good 17 (9, [(6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (3, 2), (1, 0), (7, 32), (5, 0)], 397273) :=
  expand_sound H 3 9 [(6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (3, 2), (1, 0), (7, 32), (5, 0)] 397273 _ E75 (app_good (single_good (good76 H)) (app_good (single_good (good77 H)) (app_good (single_good (good78 H)) (app_good (single_good (good79 H)) (app_good (leaf_good H L734) (app_good (leaf_good H L735) (app_good (single_good (good80 H)) (app_good (leaf_good H L736) (app_good (leaf_good H L737) (app_good (leaf_good H L738) (app_good (leaf_good H L739) (app_good (leaf_good H L740) (app_good (single_good (good81 H)) (app_good (single_good (good82 H)) (app_good (single_good (good83 H)) (app_good (single_good (good84 H)) (app_good (leaf_good H L741) (app_good (leaf_good H L742) (app_good (single_good (good85 H)) (app_good (leaf_good H L743) (app_good (leaf_good H L744) (app_good (leaf_good H L745) (app_good (leaf_good H L746) (app_good (leaf_good H L747) (app_good (leaf_good H L748) nil_good)))))))))))))))))))))))))

theorem good74 (H : Hyp 17) : Good 17 (9, [(6, 63), (2, 3), (8, 187), (4, 11), (0, 0), (3, 2), (1, 0), (7, 32), (5, 0)], 399065) :=
  expand_sound H 3 9 [(6, 63), (2, 3), (8, 187), (4, 11), (0, 0), (3, 2), (1, 0), (7, 32), (5, 0)] 399065 _ E74 (app_good (leaf_good H L749) (app_good (leaf_good H L750) (app_good (leaf_good H L751) (app_good (leaf_good H L752) (app_good (leaf_good H L753) (app_good (leaf_good H L754) (app_good (leaf_good H L755) (app_good (leaf_good H L756) (app_good (leaf_good H L757) (app_good (leaf_good H L758) (app_good (leaf_good H L759) (app_good (leaf_good H L760) (app_good (leaf_good H L761) nil_good)))))))))))))

theorem good73 (H : Hyp 17) : Good 17 (9, [(6, 63), (8, 191), (2, 3), (4, 11), (0, 0), (3, 2), (1, 0), (7, 32), (5, 0)], 399833) :=
  expand_sound H 3 9 [(6, 63), (8, 191), (2, 3), (4, 11), (0, 0), (3, 2), (1, 0), (7, 32), (5, 0)] 399833 _ E73 (app_good (leaf_good H L762) (app_good (leaf_good H L763) (app_good (leaf_good H L764) (app_good (leaf_good H L765) nil_good))))

theorem good72 (H : Hyp 17) : Good 17 (12, [(6, 63), (2, 3), (10, 955), (4, 11), (0, 0), (8, 170), (11, 682), (3, 2), (7, 34), (1, 0), (5, 0), (9, 0)], 251129) :=
  expand_sound H 3 12 [(6, 63), (2, 3), (10, 955), (4, 11), (0, 0), (8, 170), (11, 682), (3, 2), (7, 34), (1, 0), (5, 0), (9, 0)] 251129 _ E72 (app_good (leaf_good H L766) nil_good)

theorem good71 (H : Hyp 17) : Good 17 (12, [(6, 63), (10, 959), (2, 3), (4, 11), (0, 0), (8, 170), (3, 2), (11, 674), (7, 34), (1, 0), (5, 0), (9, 0)], 251289) :=
  expand_sound H 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (0, 0), (8, 170), (3, 2), (11, 674), (7, 34), (1, 0), (5, 0), (9, 0)] 251289 _ E71 (app_good (leaf_good H L767) nil_good)

theorem good70 (H : Hyp 17) : Good 17 (12, [(6, 63), (10, 959), (2, 3), (4, 11), (0, 0), (8, 170), (11, 682), (3, 2), (7, 34), (1, 0), (5, 0), (9, 0)], 251193) :=
  expand_sound H 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (0, 0), (8, 170), (11, 682), (3, 2), (7, 34), (1, 0), (5, 0), (9, 0)] 251193 _ E70 (app_good (leaf_good H L768) nil_good)

theorem good69 (H : Hyp 17) : Good 17 (12, [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (3, 2), (11, 674), (7, 34), (1, 0), (5, 0), (9, 0)], 253273) :=
  expand_sound H 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (3, 2), (11, 674), (7, 34), (1, 0), (5, 0), (9, 0)] 253273 _ E69 (app_good (leaf_good H L769) (app_good (leaf_good H L770) nil_good))

theorem good68 (H : Hyp 17) : Good 17 (12, [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (11, 682), (3, 2), (7, 34), (1, 0), (5, 0), (9, 0)], 253177) :=
  expand_sound H 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (11, 682), (3, 2), (7, 34), (1, 0), (5, 0), (9, 0)] 253177 _ E68 (app_good (leaf_good H L771) (app_good (leaf_good H L772) nil_good))

theorem good67 (H : Hyp 17) : Good 17 (12, [(6, 63), (10, 959), (2, 3), (4, 11), (0, 0), (8, 170), (3, 2), (11, 674), (7, 34), (1, 0), (9, 32), (5, 0)], 250393) :=
  expand_sound H 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (0, 0), (8, 170), (3, 2), (11, 674), (7, 34), (1, 0), (9, 32), (5, 0)] 250393 _ E67 (app_good (leaf_good H L773) nil_good)

theorem good66 (H : Hyp 17) : Good 17 (12, [(6, 63), (10, 959), (2, 3), (4, 11), (0, 0), (8, 170), (11, 682), (3, 2), (7, 34), (1, 0), (9, 32), (5, 0)], 250297) :=
  expand_sound H 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (0, 0), (8, 170), (11, 682), (3, 2), (7, 34), (1, 0), (9, 32), (5, 0)] 250297 _ E66 (app_good (leaf_good H L774) (app_good (leaf_good H L775) nil_good))

theorem good65 (H : Hyp 17) : Good 17 (12, [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (3, 2), (11, 674), (7, 34), (1, 0), (9, 32), (5, 0)], 252377) :=
  expand_sound H 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (3, 2), (11, 674), (7, 34), (1, 0), (9, 32), (5, 0)] 252377 _ E65 (app_good (leaf_good H L776) nil_good)

theorem good64 (H : Hyp 17) : Good 17 (12, [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (11, 682), (3, 2), (7, 34), (1, 0), (9, 32), (5, 0)], 252281) :=
  expand_sound H 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (11, 682), (3, 2), (7, 34), (1, 0), (9, 32), (5, 0)] 252281 _ E64 (app_good (leaf_good H L777) (app_good (leaf_good H L778) nil_good))

theorem good63 (H : Hyp 17) : Good 17 (9, [(6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (3, 2), (7, 34), (1, 0), (5, 0)], 397273) :=
  expand_sound H 3 9 [(6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (3, 2), (7, 34), (1, 0), (5, 0)] 397273 _ E63 (app_good (leaf_good H L779) (app_good (leaf_good H L780) (app_good (leaf_good H L781) (app_good (leaf_good H L782) (app_good (leaf_good H L783) (app_good (single_good (good64 H)) (app_good (single_good (good65 H)) (app_good (leaf_good H L784) (app_good (single_good (good66 H)) (app_good (single_good (good67 H)) (app_good (leaf_good H L785) (app_good (leaf_good H L786) (app_good (single_good (good68 H)) (app_good (single_good (good69 H)) (app_good (leaf_good H L787) (app_good (single_good (good70 H)) (app_good (single_good (good71 H)) (app_good (leaf_good H L788) (app_good (single_good (good72 H)) (app_good (leaf_good H L789) (app_good (leaf_good H L790) nil_good)))))))))))))))))))))

theorem good62 (H : Hyp 17) : Good 17 (12, [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (0, 0), (3, 2), (11, 674), (7, 34), (1, 0), (5, 0), (9, 0)], 251193) :=
  expand_sound H 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (0, 0), (3, 2), (11, 674), (7, 34), (1, 0), (5, 0), (9, 0)] 251193 _ E62 (app_good (leaf_good H L791) nil_good)

theorem good61 (H : Hyp 17) : Good 17 (12, [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (0, 0), (11, 682), (3, 2), (7, 34), (1, 0), (5, 0), (9, 0)], 251097) :=
  expand_sound H 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (0, 0), (11, 682), (3, 2), (7, 34), (1, 0), (5, 0), (9, 0)] 251097 _ E61 (app_good (leaf_good H L792) nil_good)

theorem good60 (H : Hyp 17) : Good 17 (12, [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (11, 683), (0, 0), (3, 2), (7, 34), (1, 0), (5, 0), (9, 0)], 251097) :=
  expand_sound H 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (11, 683), (0, 0), (3, 2), (7, 34), (1, 0), (5, 0), (9, 0)] 251097 _ E60 (app_good (leaf_good H L793) nil_good)

theorem good59 (H : Hyp 17) : Good 17 (12, [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (3, 2), (11, 674), (7, 34), (1, 0), (5, 0), (9, 0)], 253177) :=
  expand_sound H 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (3, 2), (11, 674), (7, 34), (1, 0), (5, 0), (9, 0)] 253177 _ E59 (app_good (leaf_good H L794) nil_good)

theorem good58 (H : Hyp 17) : Good 17 (12, [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (11, 682), (3, 2), (7, 34), (1, 0), (5, 0), (9, 0)], 253081) :=
  expand_sound H 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (11, 682), (3, 2), (7, 34), (1, 0), (5, 0), (9, 0)] 253081 _ E58 (app_good (leaf_good H L795) nil_good)

theorem good57 (H : Hyp 17) : Good 17 (12, [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (11, 683), (0, 0), (3, 2), (7, 34), (1, 0), (5, 0), (9, 0)], 253081) :=
  expand_sound H 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (11, 683), (0, 0), (3, 2), (7, 34), (1, 0), (5, 0), (9, 0)] 253081 _ E57 (app_good (leaf_good H L796) (app_good (leaf_good H L797) nil_good))

theorem good56 (H : Hyp 17) : Good 17 (12, [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (0, 0), (3, 2), (11, 674), (7, 34), (1, 0), (9, 32), (5, 0)], 250297) :=
  expand_sound H 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (0, 0), (3, 2), (11, 674), (7, 34), (1, 0), (9, 32), (5, 0)] 250297 _ E56 (app_good (leaf_good H L798) nil_good)

theorem good55 (H : Hyp 17) : Good 17 (12, [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (0, 0), (11, 682), (3, 2), (7, 34), (1, 0), (9, 32), (5, 0)], 250201) :=
  expand_sound H 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (0, 0), (11, 682), (3, 2), (7, 34), (1, 0), (9, 32), (5, 0)] 250201 _ E55 (app_good (leaf_good H L799) nil_good)

theorem good54 (H : Hyp 17) : Good 17 (12, [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (11, 683), (0, 0), (3, 2), (7, 34), (1, 0), (9, 32), (5, 0)], 250201) :=
  expand_sound H 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (11, 683), (0, 0), (3, 2), (7, 34), (1, 0), (9, 32), (5, 0)] 250201 _ E54 (app_good (leaf_good H L800) nil_good)

theorem good53 (H : Hyp 17) : Good 17 (12, [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (3, 2), (11, 674), (7, 34), (1, 0), (9, 32), (5, 0)], 252281) :=
  expand_sound H 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (3, 2), (11, 674), (7, 34), (1, 0), (9, 32), (5, 0)] 252281 _ E53 (app_good (leaf_good H L801) (app_good (leaf_good H L802) nil_good))

theorem good52 (H : Hyp 17) : Good 17 (12, [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (11, 682), (3, 2), (7, 34), (1, 0), (9, 32), (5, 0)], 252185) :=
  expand_sound H 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (11, 682), (3, 2), (7, 34), (1, 0), (9, 32), (5, 0)] 252185 _ E52 (app_good (leaf_good H L803) (app_good (leaf_good H L804) nil_good))

theorem good51 (H : Hyp 17) : Good 17 (12, [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (11, 683), (0, 0), (3, 2), (7, 34), (1, 0), (9, 32), (5, 0)], 252185) :=
  expand_sound H 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (11, 683), (0, 0), (3, 2), (7, 34), (1, 0), (9, 32), (5, 0)] 252185 _ E51 (app_good (leaf_good H L805) (app_good (leaf_good H L806) nil_good))

theorem good50 (H : Hyp 17) : Good 17 (12, [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (0, 0), (11, 682), (3, 2), (7, 34), (9, 34), (1, 0), (5, 0)], 250265) :=
  expand_sound H 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (0, 0), (11, 682), (3, 2), (7, 34), (9, 34), (1, 0), (5, 0)] 250265 _ E50 (app_good (leaf_good H L807) nil_good)

theorem good49 (H : Hyp 17) : Good 17 (12, [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (11, 683), (0, 0), (3, 2), (7, 34), (9, 34), (1, 0), (5, 0)], 250265) :=
  expand_sound H 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (11, 683), (0, 0), (3, 2), (7, 34), (9, 34), (1, 0), (5, 0)] 250265 _ E49 (app_good (leaf_good H L808) nil_good)

theorem good48 (H : Hyp 17) : Good 17 (12, [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (3, 2), (11, 674), (7, 34), (9, 34), (1, 0), (5, 0)], 252345) :=
  expand_sound H 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (3, 2), (11, 674), (7, 34), (9, 34), (1, 0), (5, 0)] 252345 _ E48 (app_good (leaf_good H L809) nil_good)

theorem good47 (H : Hyp 17) : Good 17 (12, [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (11, 682), (3, 2), (7, 34), (9, 34), (1, 0), (5, 0)], 252249) :=
  expand_sound H 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (11, 682), (3, 2), (7, 34), (9, 34), (1, 0), (5, 0)] 252249 _ E47 (app_good (leaf_good H L810) nil_good)

theorem good46 (H : Hyp 17) : Good 17 (12, [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (11, 683), (0, 0), (3, 2), (7, 34), (9, 34), (1, 0), (5, 0)], 252249) :=
  expand_sound H 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (11, 683), (0, 0), (3, 2), (7, 34), (9, 34), (1, 0), (5, 0)] 252249 _ E46 (app_good (leaf_good H L811) nil_good)

theorem good45 (H : Hyp 17) : Good 17 (9, [(6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (3, 2), (7, 34), (1, 0), (5, 0)], 397273) :=
  expand_sound H 3 9 [(6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (3, 2), (7, 34), (1, 0), (5, 0)] 397273 _ E45 (app_good (single_good (good46 H)) (app_good (single_good (good47 H)) (app_good (single_good (good48 H)) (app_good (leaf_good H L812) (app_good (single_good (good49 H)) (app_good (single_good (good50 H)) (app_good (leaf_good H L813) (app_good (leaf_good H L814) (app_good (single_good (good51 H)) (app_good (single_good (good52 H)) (app_good (single_good (good53 H)) (app_good (leaf_good H L815) (app_good (single_good (good54 H)) (app_good (single_good (good55 H)) (app_good (single_good (good56 H)) (app_good (leaf_good H L816) (app_good (leaf_good H L817) (app_good (leaf_good H L818) (app_good (leaf_good H L819) (app_good (single_good (good57 H)) (app_good (single_good (good58 H)) (app_good (single_good (good59 H)) (app_good (leaf_good H L820) (app_good (leaf_good H L821) (app_good (single_good (good60 H)) (app_good (single_good (good61 H)) (app_good (single_good (good62 H)) (app_good (leaf_good H L822) (app_good (leaf_good H L823) (app_good (leaf_good H L824) (app_good (leaf_good H L825) (app_good (leaf_good H L826) (app_good (leaf_good H L827) nil_good)))))))))))))))))))))))))))))))))

theorem good44 (H : Hyp 17) : Good 17 (9, [(6, 63), (2, 3), (8, 187), (4, 11), (0, 0), (3, 2), (7, 34), (1, 0), (5, 0)], 399065) :=
  expand_sound H 3 9 [(6, 63), (2, 3), (8, 187), (4, 11), (0, 0), (3, 2), (7, 34), (1, 0), (5, 0)] 399065 _ E44 (app_good (leaf_good H L828) (app_good (leaf_good H L829) (app_good (leaf_good H L830) (app_good (leaf_good H L831) (app_good (leaf_good H L832) (app_good (leaf_good H L833) (app_good (leaf_good H L834) (app_good (leaf_good H L835) (app_good (leaf_good H L836) (app_good (leaf_good H L837) (app_good (leaf_good H L838) (app_good (leaf_good H L839) (app_good (leaf_good H L840) (app_good (leaf_good H L841) (app_good (leaf_good H L842) (app_good (leaf_good H L843) (app_good (leaf_good H L844) (app_good (leaf_good H L845) nil_good))))))))))))))))))

theorem good43 (H : Hyp 17) : Good 17 (9, [(6, 63), (8, 191), (2, 3), (4, 11), (0, 0), (3, 2), (7, 34), (1, 0), (5, 0)], 399833) :=
  expand_sound H 3 9 [(6, 63), (8, 191), (2, 3), (4, 11), (0, 0), (3, 2), (7, 34), (1, 0), (5, 0)] 399833 _ E43 (app_good (leaf_good H L846) (app_good (leaf_good H L847) (app_good (leaf_good H L848) (app_good (leaf_good H L849) nil_good))))

theorem good42 (H : Hyp 17) : Good 17 (12, [(6, 63), (10, 959), (2, 3), (4, 11), (0, 0), (8, 170), (7, 42), (3, 2), (11, 546), (1, 0), (5, 0), (9, 0)], 252921) :=
  expand_sound H 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (0, 0), (8, 170), (7, 42), (3, 2), (11, 546), (1, 0), (5, 0), (9, 0)] 252921 _ E42 (app_good (leaf_good H L850) nil_good)

theorem good41 (H : Hyp 17) : Good 17 (12, [(6, 63), (10, 959), (2, 3), (4, 11), (0, 0), (8, 170), (7, 42), (11, 554), (3, 2), (1, 0), (5, 0), (9, 0)], 252825) :=
  expand_sound H 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (0, 0), (8, 170), (7, 42), (11, 554), (3, 2), (1, 0), (5, 0), (9, 0)] 252825 _ E41 (app_good (leaf_good H L851) (app_good (leaf_good H L852) nil_good))

theorem good40 (H : Hyp 17) : Good 17 (12, [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (7, 42), (3, 2), (1, 0), (11, 544), (5, 0), (9, 0)], 254937) :=
  expand_sound H 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (7, 42), (3, 2), (1, 0), (11, 544), (5, 0), (9, 0)] 254937 _ E40 (app_good (leaf_good H L853) nil_good)

theorem good39 (H : Hyp 17) : Good 17 (12, [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (7, 42), (3, 2), (11, 546), (1, 0), (5, 0), (9, 0)], 254905) :=
  expand_sound H 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (7, 42), (3, 2), (11, 546), (1, 0), (5, 0), (9, 0)] 254905 _ E39 (app_good (leaf_good H L854) (app_good (leaf_good H L855) nil_good))

theorem good38 (H : Hyp 17) : Good 17 (12, [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (7, 42), (11, 554), (3, 2), (1, 0), (5, 0), (9, 0)], 254809) :=
  expand_sound H 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (7, 42), (11, 554), (3, 2), (1, 0), (5, 0), (9, 0)] 254809 _ E38 (app_good (leaf_good H L856) (app_good (leaf_good H L857) nil_good))

theorem good37 (H : Hyp 17) : Good 17 (9, [(6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (7, 42), (3, 2), (1, 0), (5, 0)], 397785) :=
  expand_sound H 3 9 [(6, 63), (2, 3), (4, 11), (0, 0), (8, 170), (7, 42), (3, 2), (1, 0), (5, 0)] 397785 _ E37 (app_good (leaf_good H L858) (app_good (leaf_good H L859) (app_good (leaf_good H L860) (app_good (leaf_good H L861) (app_good (leaf_good H L862) (app_good (leaf_good H L863) (app_good (leaf_good H L864) (app_good (leaf_good H L865) (app_good (leaf_good H L866) (app_good (leaf_good H L867) (app_good (leaf_good H L868) (app_good (leaf_good H L869) (app_good (leaf_good H L870) (app_good (leaf_good H L871) (app_good (leaf_good H L872) (app_good (single_good (good38 H)) (app_good (single_good (good39 H)) (app_good (single_good (good40 H)) (app_good (leaf_good H L873) (app_good (single_good (good41 H)) (app_good (single_good (good42 H)) (app_good (leaf_good H L874) (app_good (leaf_good H L875) (app_good (leaf_good H L876) (app_good (leaf_good H L877) nil_good)))))))))))))))))))))))))

theorem good36 (H : Hyp 17) : Good 17 (12, [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (0, 0), (7, 42), (11, 554), (3, 2), (1, 0), (5, 0), (9, 0)], 252729) :=
  expand_sound H 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (0, 0), (7, 42), (11, 554), (3, 2), (1, 0), (5, 0), (9, 0)] 252729 _ E36 (app_good (leaf_good H L878) nil_good)

theorem good35 (H : Hyp 17) : Good 17 (12, [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (7, 42), (3, 2), (11, 546), (1, 0), (5, 0), (9, 0)], 254809) :=
  expand_sound H 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (7, 42), (3, 2), (11, 546), (1, 0), (5, 0), (9, 0)] 254809 _ E35 (app_good (leaf_good H L879) nil_good)

theorem good34 (H : Hyp 17) : Good 17 (12, [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (7, 42), (11, 554), (3, 2), (1, 0), (5, 0), (9, 0)], 254713) :=
  expand_sound H 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (7, 42), (11, 554), (3, 2), (1, 0), (5, 0), (9, 0)] 254713 _ E34 (app_good (leaf_good H L880) (app_good (leaf_good H L881) nil_good))

theorem good33 (H : Hyp 17) : Good 17 (12, [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (0, 0), (7, 42), (3, 2), (11, 546), (1, 0), (9, 32), (5, 0)], 251929) :=
  expand_sound H 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (0, 0), (7, 42), (3, 2), (11, 546), (1, 0), (9, 32), (5, 0)] 251929 _ E33 (app_good (leaf_good H L882) nil_good)

theorem good32 (H : Hyp 17) : Good 17 (12, [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (0, 0), (7, 42), (11, 554), (3, 2), (1, 0), (9, 32), (5, 0)], 251833) :=
  expand_sound H 3 12 [(6, 63), (10, 959), (2, 3), (4, 11), (8, 171), (0, 0), (7, 42), (11, 554), (3, 2), (1, 0), (9, 32), (5, 0)] 251833 _ E32 (app_good (leaf_good H L883) nil_good)

theorem good31 (H : Hyp 17) : Good 17 (12, [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (7, 42), (3, 2), (1, 0), (11, 544), (9, 32), (5, 0)], 253945) :=
  expand_sound H 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (7, 42), (3, 2), (1, 0), (11, 544), (9, 32), (5, 0)] 253945 _ E31 (app_good (leaf_good H L884) nil_good)

theorem good30 (H : Hyp 17) : Good 17 (12, [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (7, 42), (3, 2), (11, 546), (1, 0), (9, 32), (5, 0)], 253913) :=
  expand_sound H 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (7, 42), (3, 2), (11, 546), (1, 0), (9, 32), (5, 0)] 253913 _ E30 (app_good (leaf_good H L885) nil_good)

theorem good29 (H : Hyp 17) : Good 17 (12, [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (7, 42), (11, 554), (3, 2), (1, 0), (9, 32), (5, 0)], 253817) :=
  expand_sound H 3 12 [(10, 1023), (6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (7, 42), (11, 554), (3, 2), (1, 0), (9, 32), (5, 0)] 253817 _ E29 (app_good (leaf_good H L886) nil_good)

theorem good28 (H : Hyp 17) : Good 17 (9, [(6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (7, 42), (3, 2), (1, 0), (5, 0)], 397785) :=
  expand_sound H 3 9 [(6, 63), (2, 3), (4, 11), (8, 171), (0, 0), (7, 42), (3, 2), (1, 0), (5, 0)] 397785 _ E28 (app_good (leaf_good H L887) (app_good (leaf_good H L888) (app_good (leaf_good H L889) (app_good (leaf_good H L890) (app_good (leaf_good H L891) (app_good (leaf_good H L892) (app_good (leaf_good H L893) (app_good (leaf_good H L894) (app_good (single_good (good29 H)) (app_good (single_good (good30 H)) (app_good (single_good (good31 H)) (app_good (leaf_good H L895) (app_good (single_good (good32 H)) (app_good (single_good (good33 H)) (app_good (leaf_good H L896) (app_good (leaf_good H L897) (app_good (leaf_good H L898) (app_good (leaf_good H L899) (app_good (leaf_good H L900) (app_good (leaf_good H L901) (app_good (single_good (good34 H)) (app_good (single_good (good35 H)) (app_good (leaf_good H L902) (app_good (leaf_good H L903) (app_good (single_good (good36 H)) (app_good (leaf_good H L904) (app_good (leaf_good H L905) (app_good (leaf_good H L906) (app_good (leaf_good H L907) nil_good)))))))))))))))))))))))))))))

theorem good27 (H : Hyp 17) : Good 17 (9, [(6, 63), (2, 3), (8, 187), (4, 11), (0, 0), (7, 42), (3, 2), (1, 0), (5, 0)], 399577) :=
  expand_sound H 3 9 [(6, 63), (2, 3), (8, 187), (4, 11), (0, 0), (7, 42), (3, 2), (1, 0), (5, 0)] 399577 _ E27 (app_good (leaf_good H L908) (app_good (leaf_good H L909) (app_good (leaf_good H L910) (app_good (leaf_good H L911) (app_good (leaf_good H L912) (app_good (leaf_good H L913) (app_good (leaf_good H L914) nil_good)))))))

theorem good26 (H : Hyp 17) : Good 17 (9, [(6, 63), (8, 191), (2, 3), (4, 11), (0, 0), (7, 42), (3, 2), (1, 0), (5, 0)], 400345) :=
  expand_sound H 3 9 [(6, 63), (8, 191), (2, 3), (4, 11), (0, 0), (7, 42), (3, 2), (1, 0), (5, 0)] 400345 _ E26 (app_good (leaf_good H L915) (app_good (leaf_good H L916) (app_good (leaf_good H L917) nil_good)))

theorem good25 (H : Hyp 17) : Good 17 (9, [(6, 63), (2, 3), (4, 11), (8, 171), (7, 43), (0, 0), (3, 2), (1, 0), (5, 0)], 398041) :=
  expand_sound H 3 9 [(6, 63), (2, 3), (4, 11), (8, 171), (7, 43), (0, 0), (3, 2), (1, 0), (5, 0)] 398041 _ E25 (app_good (leaf_good H L918) (app_good (leaf_good H L919) (app_good (leaf_good H L920) (app_good (leaf_good H L921) (app_good (leaf_good H L922) (app_good (leaf_good H L923) (app_good (leaf_good H L924) (app_good (leaf_good H L925) (app_good (leaf_good H L926) (app_good (leaf_good H L927) (app_good (leaf_good H L928) nil_good)))))))))))

theorem good24 (H : Hyp 17) : Good 17 (9, [(6, 63), (2, 3), (8, 187), (4, 11), (7, 43), (0, 0), (3, 2), (1, 0), (5, 0)], 399833) :=
  expand_sound H 3 9 [(6, 63), (2, 3), (8, 187), (4, 11), (7, 43), (0, 0), (3, 2), (1, 0), (5, 0)] 399833 _ E24 (app_good (leaf_good H L929) (app_good (leaf_good H L930) (app_good (leaf_good H L931) (app_good (leaf_good H L932) nil_good))))

theorem good23 (H : Hyp 17) : Good 17 (9, [(6, 63), (8, 191), (2, 3), (4, 11), (7, 43), (0, 0), (3, 2), (1, 0), (5, 0)], 400601) :=
  expand_sound H 3 9 [(6, 63), (8, 191), (2, 3), (4, 11), (7, 43), (0, 0), (3, 2), (1, 0), (5, 0)] 400601 _ E23 (app_good (leaf_good H L933) (app_good (leaf_good H L934) nil_good))

theorem good22 (H : Hyp 17) : Good 17 (6, [(2, 3), (4, 11), (0, 0), (3, 2), (1, 0), (5, 0)], 549081) :=
  expand_sound H 3 6 [(2, 3), (4, 11), (0, 0), (3, 2), (1, 0), (5, 0)] 549081 _ E22 (app_good (leaf_good H L935) (app_good (single_good (good23 H)) (app_good (single_good (good24 H)) (app_good (single_good (good25 H)) (app_good (leaf_good H L936) (app_good (single_good (good26 H)) (app_good (single_good (good27 H)) (app_good (single_good (good28 H)) (app_good (single_good (good37 H)) (app_good (leaf_good H L937) (app_good (single_good (good43 H)) (app_good (single_good (good44 H)) (app_good (single_good (good45 H)) (app_good (single_good (good63 H)) (app_good (leaf_good H L938) (app_good (single_good (good73 H)) (app_good (single_good (good74 H)) (app_good (single_good (good75 H)) (app_good (single_good (good86 H)) (app_good (leaf_good H L939) (app_good (leaf_good H L940) (app_good (leaf_good H L941) (app_good (leaf_good H L942) (app_good (single_good (good93 H)) (app_good (single_good (good94 H)) (app_good (single_good (good95 H)) (app_good (leaf_good H L943) (app_good (single_good (good96 H)) (app_good (single_good (good97 H)) (app_good (single_good (good98 H)) (app_good (leaf_good H L944) (app_good (single_good (good99 H)) (app_good (single_good (good100 H)) (app_good (single_good (good101 H)) (app_good (leaf_good H L945) (app_good (leaf_good H L946) (app_good (leaf_good H L947) nil_good)))))))))))))))))))))))))))))))))))))

theorem good21 (H : Hyp 17) : Good 17 (6, [(2, 3), (4, 11), (0, 0), (3, 2), (5, 2), (1, 0)], 547033) :=
  expand_sound H 3 6 [(2, 3), (4, 11), (0, 0), (3, 2), (5, 2), (1, 0)] 547033 _ E21 (app_good (leaf_good H L948) (app_good (leaf_good H L949) (app_good (leaf_good H L950) (app_good (leaf_good H L951) (app_good (leaf_good H L952) (app_good (leaf_good H L953) (app_good (leaf_good H L954) (app_good (leaf_good H L955) nil_good))))))))

theorem good20 (H : Hyp 17) : Good 17 (6, [(2, 3), (4, 11), (0, 0), (5, 10), (3, 2), (1, 0)], 540889) :=
  expand_sound H 3 6 [(2, 3), (4, 11), (0, 0), (5, 10), (3, 2), (1, 0)] 540889 _ E20 (app_good (leaf_good H L956) (app_good (leaf_good H L957) nil_good))

theorem good19 (H : Hyp 17) : Good 17 (6, [(5, 31), (2, 3), (4, 11), (0, 0), (3, 2), (1, 0)], 561369) :=
  expand_sound H 3 6 [(5, 31), (2, 3), (4, 11), (0, 0), (3, 2), (1, 0)] 561369 _ E19 (app_good (leaf_good H L958) (app_good (leaf_good H L959) nil_good))

theorem good18 (H : Hyp 17) : Good 17 (6, [(4, 15), (2, 3), (0, 0), (3, 2), (1, 0), (5, 0)], 553177) :=
  expand_sound H 3 6 [(4, 15), (2, 3), (0, 0), (3, 2), (1, 0), (5, 0)] 553177 _ E18 (app_good (leaf_good H L960) (app_good (leaf_good H L961) (app_good (leaf_good H L962) (app_good (leaf_good H L963) (app_good (leaf_good H L964) (app_good (leaf_good H L965) (app_good (leaf_good H L966) (app_good (leaf_good H L967) (app_good (leaf_good H L968) (app_good (leaf_good H L969) (app_good (leaf_good H L970) (app_good (leaf_good H L971) (app_good (leaf_good H L972) nil_good)))))))))))))

theorem good17 (H : Hyp 17) : Good 17 (6, [(4, 15), (2, 3), (0, 0), (3, 2), (5, 2), (1, 0)], 551129) :=
  expand_sound H 3 6 [(4, 15), (2, 3), (0, 0), (3, 2), (5, 2), (1, 0)] 551129 _ E17 (app_good (leaf_good H L973) (app_good (leaf_good H L974) (app_good (leaf_good H L975) nil_good)))

theorem good16 (H : Hyp 17) : Good 17 (6, [(4, 15), (2, 3), (0, 0), (5, 10), (3, 2), (1, 0)], 544985) :=
  expand_sound H 3 6 [(4, 15), (2, 3), (0, 0), (5, 10), (3, 2), (1, 0)] 544985 _ E16 (app_good (leaf_good H L976) nil_good)

theorem good15 (H : Hyp 17) : Good 17 (6, [(2, 3), (5, 27), (3, 3), (0, 0), (1, 0), (4, 0)], 547033) :=
  expand_sound H 3 6 [(2, 3), (5, 27), (3, 3), (0, 0), (1, 0), (4, 0)] 547033 _ E15 (app_good (leaf_good H L977) (app_good (leaf_good H L978) (app_good (leaf_good H L979) nil_good)))

theorem good14 (H : Hyp 17) : Good 17 (6, [(5, 31), (2, 3), (3, 3), (0, 0), (1, 0), (4, 0)], 553177) :=
  expand_sound H 3 6 [(5, 31), (2, 3), (3, 3), (0, 0), (1, 0), (4, 0)] 553177 _ E14 (app_good (leaf_good H L980) (app_good (leaf_good H L981) (app_good (leaf_good H L982) (app_good (leaf_good H L983) (app_good (leaf_good H L984) nil_good)))))

theorem good13 (H : Hyp 17) : Good 17 (6, [(2, 3), (5, 27), (3, 3), (0, 0), (4, 2), (1, 0)], 547033) :=
  expand_sound H 3 6 [(2, 3), (5, 27), (3, 3), (0, 0), (4, 2), (1, 0)] 547033 _ E13 (app_good (leaf_good H L985) (app_good (leaf_good H L986) nil_good))

theorem good12 (H : Hyp 17) : Good 17 (6, [(5, 31), (2, 3), (3, 3), (0, 0), (4, 2), (1, 0)], 553177) :=
  expand_sound H 3 6 [(5, 31), (2, 3), (3, 3), (0, 0), (4, 2), (1, 0)] 553177 _ E12 (app_good (leaf_good H L987) (app_good (leaf_good H L988) (app_good (leaf_good H L989) nil_good)))

theorem good11 (H : Hyp 17) : Good 17 (6, [(2, 3), (5, 27), (3, 3), (4, 3), (0, 0), (1, 0)], 549081) :=
  expand_sound H 3 6 [(2, 3), (5, 27), (3, 3), (4, 3), (0, 0), (1, 0)] 549081 _ E11 (app_good (leaf_good H L990) nil_good)

theorem good10 (H : Hyp 17) : Good 17 (6, [(5, 31), (2, 3), (3, 3), (4, 3), (0, 0), (1, 0)], 555225) :=
  expand_sound H 3 6 [(5, 31), (2, 3), (3, 3), (4, 3), (0, 0), (1, 0)] 555225 _ E10 (app_good (leaf_good H L991) (app_good (leaf_good H L992) nil_good))

theorem good9 (H : Hyp 17) : Good 17 (6, [(2, 3), (4, 11), (3, 3), (0, 0), (1, 0), (5, 0)], 551129) :=
  expand_sound H 3 6 [(2, 3), (4, 11), (3, 3), (0, 0), (1, 0), (5, 0)] 551129 _ E9 (app_good (leaf_good H L993) (app_good (leaf_good H L994) (app_good (leaf_good H L995) (app_good (leaf_good H L996) (app_good (leaf_good H L997) nil_good)))))

theorem good8 (H : Hyp 17) : Good 17 (6, [(2, 3), (4, 11), (3, 3), (0, 0), (5, 2), (1, 0)], 549081) :=
  expand_sound H 3 6 [(2, 3), (4, 11), (3, 3), (0, 0), (5, 2), (1, 0)] 549081 _ E8 (app_good (leaf_good H L998) (app_good (leaf_good H L999) nil_good))

theorem good7 (H : Hyp 17) : Good 17 (6, [(2, 3), (4, 11), (3, 3), (5, 3), (0, 0), (1, 0)], 549081) :=
  expand_sound H 3 6 [(2, 3), (4, 11), (3, 3), (5, 3), (0, 0), (1, 0)] 549081 _ E7 (app_good (leaf_good H L1000) nil_good)

theorem good6 (H : Hyp 17) : Good 17 (6, [(4, 15), (2, 3), (3, 3), (0, 0), (1, 0), (5, 0)], 555225) :=
  expand_sound H 3 6 [(4, 15), (2, 3), (3, 3), (0, 0), (1, 0), (5, 0)] 555225 _ E6 (app_good (leaf_good H L1001) (app_good (leaf_good H L1002) (app_good (leaf_good H L1003) nil_good)))

theorem good5 (H : Hyp 17) : Good 17 (6, [(4, 15), (2, 3), (3, 3), (0, 0), (5, 2), (1, 0)], 553177) :=
  expand_sound H 3 6 [(4, 15), (2, 3), (3, 3), (0, 0), (5, 2), (1, 0)] 553177 _ E5 (app_good (leaf_good H L1004) nil_good)

theorem good4 (H : Hyp 17) : Good 17 (2, (mkSt [0, 1]), 667865) :=
  expand_sound H 4 2 (mkSt [0, 1]) 667865 _ E4 (app_good (leaf_good H L1005) (app_good (leaf_good H L1006) (app_good (leaf_good H L1007) (app_good (single_good (good5 H)) (app_good (single_good (good6 H)) (app_good (leaf_good H L1008) (app_good (single_good (good7 H)) (app_good (single_good (good8 H)) (app_good (single_good (good9 H)) (app_good (single_good (good10 H)) (app_good (single_good (good11 H)) (app_good (leaf_good H L1009) (app_good (single_good (good12 H)) (app_good (single_good (good13 H)) (app_good (leaf_good H L1010) (app_good (single_good (good14 H)) (app_good (single_good (good15 H)) (app_good (leaf_good H L1011) (app_good (leaf_good H L1012) (app_good (single_good (good16 H)) (app_good (single_good (good17 H)) (app_good (single_good (good18 H)) (app_good (single_good (good19 H)) (app_good (leaf_good H L1013) (app_good (leaf_good H L1014) (app_good (single_good (good20 H)) (app_good (single_good (good21 H)) (app_good (single_good (good22 H)) (app_good (single_good (good102 H)) (app_good (single_good (good103 H)) (app_good (leaf_good H L1015) (app_good (leaf_good H L1016) (app_good (single_good (good104 H)) (app_good (single_good (good105 H)) (app_good (single_good (good106 H)) (app_good (single_good (good107 H)) (app_good (leaf_good H L1017) (app_good (single_good (good108 H)) (app_good (single_good (good109 H)) (app_good (single_good (good110 H)) (app_good (leaf_good H L1018) (app_good (single_good (good111 H)) (app_good (single_good (good112 H)) (app_good (single_good (good113 H)) (app_good (single_good (good114 H)) (app_good (single_good (good115 H)) (app_good (single_good (good116 H)) (app_good (single_good (good117 H)) (app_good (single_good (good120 H)) (app_good (single_good (good180 H)) (app_good (single_good (good189 H)) (app_good (single_good (good196 H)) (app_good (single_good (good197 H)) (app_good (single_good (good198 H)) (app_good (single_good (good199 H)) (app_good (single_good (good200 H)) (app_good (single_good (good201 H)) (app_good (single_good (good202 H)) (app_good (single_good (good203 H)) (app_good (leaf_good H L1019) (app_good (leaf_good H L1020) (app_good (leaf_good H L1021) (app_good (leaf_good H L1022) (app_good (leaf_good H L1023) (app_good (leaf_good H L1024) (app_good (leaf_good H L1025) (app_good (single_good (good204 H)) (app_good (leaf_good H L1026) (app_good (leaf_good H L1027) (app_good (leaf_good H L1028) (app_good (leaf_good H L1029) (app_good (single_good (good205 H)) (app_good (leaf_good H L1030) (app_good (leaf_good H L1031) (app_good (leaf_good H L1032) (app_good (leaf_good H L1033) (app_good (single_good (good206 H)) (app_good (leaf_good H L1034) (app_good (leaf_good H L1035) (app_good (leaf_good H L1036) (app_good (leaf_good H L1037) (app_good (leaf_good H L1038) (app_good (leaf_good H L1039) (app_good (leaf_good H L1040) (app_good (leaf_good H L1041) (app_good (leaf_good H L1042) (app_good (leaf_good H L1043) (app_good (leaf_good H L1044) (app_good (leaf_good H L1045) (app_good (leaf_good H L1046) (app_good (leaf_good H L1047) (app_good (leaf_good H L1048) nil_good))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem good3 (H : Hyp 12) : Good 12 (2, (mkSt [0, 1]), 13106) :=
  expand_sound H 8 2 (mkSt [0, 1]) 13106 _ E3 (app_good (leaf_good H L1049) nil_good)

theorem good2 (H : Hyp 12) : Good 12 (2, (mkSt [1, 0]), 13106) :=
  expand_sound H 8 2 (mkSt [1, 0]) 13106 _ E2 (app_good (leaf_good H L1050) nil_good)

theorem good1 (H : Hyp 12) : Good 12 (1, (mkSt [0]), 13106) :=
  expand_sound H 6 1 (mkSt [0]) 13106 _ E1 (app_good (leaf_good H L1051) (app_good (leaf_good H L1052) nil_good))

theorem good0 (H : Hyp 11) : Good 11 (1, (mkSt [0]), 5787) :=
  expand_sound H 7 1 (mkSt [0]) 5787 _ E0 (app_good (leaf_good H L1053) nil_good)

theorem eg_1_1 : ∀ key ∈ allOrds 1, EG 1 key := by
  rw [ords_eq_1]
  have h0 : ∀ x ∈ ords1.take 0, EG 1 x := cover_nil _ _
  have h1 : ∀ x ∈ ords1.take (0 + 1), EG 1 x := cover_step h0 (slice_ok S_1_1_0)
  exact cover_done h1 (by rw [ords_len_1])

theorem eg_1_2 : ∀ key ∈ allOrds 1, EG 2 key := by
  rw [ords_eq_1]
  have h0 : ∀ x ∈ ords1.take 0, EG 2 x := cover_nil _ _
  have h1 : ∀ x ∈ ords1.take (0 + 1), EG 2 x := cover_step h0 (slice_ok S_1_2_0)
  exact cover_done h1 (by rw [ords_len_1])

theorem eg_1_3 : ∀ key ∈ allOrds 1, EG 3 key := by
  rw [ords_eq_1]
  have h0 : ∀ x ∈ ords1.take 0, EG 3 x := cover_nil _ _
  have h1 : ∀ x ∈ ords1.take (0 + 1), EG 3 x := cover_step h0 (slice_ok S_1_3_0)
  exact cover_done h1 (by rw [ords_len_1])

theorem eg_1_4 : ∀ key ∈ allOrds 1, EG 4 key := by
  rw [ords_eq_1]
  have h0 : ∀ x ∈ ords1.take 0, EG 4 x := cover_nil _ _
  have h1 : ∀ x ∈ ords1.take (0 + 1), EG 4 x := cover_step h0 (slice_ok S_1_4_0)
  exact cover_done h1 (by rw [ords_len_1])

theorem eg_1_5 : ∀ key ∈ allOrds 1, EG 5 key := by
  rw [ords_eq_1]
  have h0 : ∀ x ∈ ords1.take 0, EG 5 x := cover_nil _ _
  have h1 : ∀ x ∈ ords1.take (0 + 1), EG 5 x := cover_step h0 (slice_ok S_1_5_0)
  exact cover_done h1 (by rw [ords_len_1])

theorem eg_1_6 : ∀ key ∈ allOrds 1, EG 6 key := by
  rw [ords_eq_1]
  have h0 : ∀ x ∈ ords1.take 0, EG 6 x := cover_nil _ _
  have h1 : ∀ x ∈ ords1.take (0 + 1), EG 6 x := cover_step h0 (slice_ok S_1_6_0)
  exact cover_done h1 (by rw [ords_len_1])

theorem eg_1_7 : ∀ key ∈ allOrds 1, EG 7 key := by
  rw [ords_eq_1]
  have h0 : ∀ x ∈ ords1.take 0, EG 7 x := cover_nil _ _
  have h1 : ∀ x ∈ ords1.take (0 + 1), EG 7 x := cover_step h0 (slice_ok S_1_7_0)
  exact cover_done h1 (by rw [ords_len_1])

theorem eg_1_8 : ∀ key ∈ allOrds 1, EG 8 key := by
  rw [ords_eq_1]
  have h0 : ∀ x ∈ ords1.take 0, EG 8 x := cover_nil _ _
  have h1 : ∀ x ∈ ords1.take (0 + 1), EG 8 x := cover_step h0 (slice_ok S_1_8_0)
  exact cover_done h1 (by rw [ords_len_1])

theorem eg_1_9 : ∀ key ∈ allOrds 1, EG 9 key := by
  rw [ords_eq_1]
  have h0 : ∀ x ∈ ords1.take 0, EG 9 x := cover_nil _ _
  have h1 : ∀ x ∈ ords1.take (0 + 1), EG 9 x := cover_step h0 (slice_ok S_1_9_0)
  exact cover_done h1 (by rw [ords_len_1])

theorem big_1_10_0 : ∀ x ∈ (ords1.drop 0).take 1, EG 10 x := by
  intro x hx
  rw [B_1_10_0_key] at hx
  rw [List.mem_singleton.1 hx]
  intro v hv H
  rw [B_1_10_0_val] at hv
  have e : 5787 = v := by simpa using hv
  subst e
  exact good0 H

theorem eg_1_10 : ∀ key ∈ allOrds 1, EG 10 key := by
  rw [ords_eq_1]
  have h0 : ∀ x ∈ ords1.take 0, EG 10 x := cover_nil _ _
  have h1 : ∀ x ∈ ords1.take (0 + 1), EG 10 x := cover_step h0 big_1_10_0
  exact cover_done h1 (by rw [ords_len_1])

theorem big_1_11_0 : ∀ x ∈ (ords1.drop 0).take 1, EG 11 x := by
  intro x hx
  rw [B_1_11_0_key] at hx
  rw [List.mem_singleton.1 hx]
  intro v hv H
  rw [B_1_11_0_val] at hv
  have e : 13106 = v := by simpa using hv
  subst e
  exact good1 H

theorem eg_1_11 : ∀ key ∈ allOrds 1, EG 11 key := by
  rw [ords_eq_1]
  have h0 : ∀ x ∈ ords1.take 0, EG 11 x := cover_nil _ _
  have h1 : ∀ x ∈ ords1.take (0 + 1), EG 11 x := cover_step h0 big_1_11_0
  exact cover_done h1 (by rw [ords_len_1])

theorem eg_2_0 : ∀ key ∈ allOrds 2, EG 0 key := by
  rw [ords_eq_2]
  have h0 : ∀ x ∈ ords2.take 0, EG 0 x := cover_nil _ _
  have h1 : ∀ x ∈ ords2.take (0 + 2), EG 0 x := cover_step h0 (slice_ok S_2_0_0)
  exact cover_done h1 (by rw [ords_len_2])

theorem eg_2_1 : ∀ key ∈ allOrds 2, EG 1 key := by
  rw [ords_eq_2]
  have h0 : ∀ x ∈ ords2.take 0, EG 1 x := cover_nil _ _
  have h1 : ∀ x ∈ ords2.take (0 + 2), EG 1 x := cover_step h0 (slice_ok S_2_1_0)
  exact cover_done h1 (by rw [ords_len_2])

theorem eg_2_2 : ∀ key ∈ allOrds 2, EG 2 key := by
  rw [ords_eq_2]
  have h0 : ∀ x ∈ ords2.take 0, EG 2 x := cover_nil _ _
  have h1 : ∀ x ∈ ords2.take (0 + 2), EG 2 x := cover_step h0 (slice_ok S_2_2_0)
  exact cover_done h1 (by rw [ords_len_2])

theorem eg_2_3 : ∀ key ∈ allOrds 2, EG 3 key := by
  rw [ords_eq_2]
  have h0 : ∀ x ∈ ords2.take 0, EG 3 x := cover_nil _ _
  have h1 : ∀ x ∈ ords2.take (0 + 2), EG 3 x := cover_step h0 (slice_ok S_2_3_0)
  exact cover_done h1 (by rw [ords_len_2])

theorem eg_2_4 : ∀ key ∈ allOrds 2, EG 4 key := by
  rw [ords_eq_2]
  have h0 : ∀ x ∈ ords2.take 0, EG 4 x := cover_nil _ _
  have h1 : ∀ x ∈ ords2.take (0 + 2), EG 4 x := cover_step h0 (slice_ok S_2_4_0)
  exact cover_done h1 (by rw [ords_len_2])

theorem eg_2_5 : ∀ key ∈ allOrds 2, EG 5 key := by
  rw [ords_eq_2]
  have h0 : ∀ x ∈ ords2.take 0, EG 5 x := cover_nil _ _
  have h1 : ∀ x ∈ ords2.take (0 + 2), EG 5 x := cover_step h0 (slice_ok S_2_5_0)
  exact cover_done h1 (by rw [ords_len_2])

theorem eg_2_6 : ∀ key ∈ allOrds 2, EG 6 key := by
  rw [ords_eq_2]
  have h0 : ∀ x ∈ ords2.take 0, EG 6 x := cover_nil _ _
  have h1 : ∀ x ∈ ords2.take (0 + 2), EG 6 x := cover_step h0 (slice_ok S_2_6_0)
  exact cover_done h1 (by rw [ords_len_2])

theorem eg_2_7 : ∀ key ∈ allOrds 2, EG 7 key := by
  rw [ords_eq_2]
  have h0 : ∀ x ∈ ords2.take 0, EG 7 x := cover_nil _ _
  have h1 : ∀ x ∈ ords2.take (0 + 2), EG 7 x := cover_step h0 (slice_ok S_2_7_0)
  exact cover_done h1 (by rw [ords_len_2])

theorem eg_2_8 : ∀ key ∈ allOrds 2, EG 8 key := by
  rw [ords_eq_2]
  have h0 : ∀ x ∈ ords2.take 0, EG 8 x := cover_nil _ _
  have h1 : ∀ x ∈ ords2.take (0 + 2), EG 8 x := cover_step h0 (slice_ok S_2_8_0)
  exact cover_done h1 (by rw [ords_len_2])

theorem eg_2_9 : ∀ key ∈ allOrds 2, EG 9 key := by
  rw [ords_eq_2]
  have h0 : ∀ x ∈ ords2.take 0, EG 9 x := cover_nil _ _
  have h1 : ∀ x ∈ ords2.take (0 + 1), EG 9 x := cover_step h0 (slice_ok S_2_9_0)
  have h2 : ∀ x ∈ ords2.take (1 + 1), EG 9 x := cover_step h1 (slice_ok S_2_9_1)
  exact cover_done h2 (by rw [ords_len_2])

theorem big_2_10_0 : ∀ x ∈ (ords2.drop 0).take 1, EG 10 x := by
  intro x hx
  rw [B_2_10_0_key] at hx
  rw [List.mem_singleton.1 hx]
  intro v hv H
  rw [B_2_10_0_val] at hv
  have e : 13106 = v := by simpa using hv
  subst e
  exact good2 H

theorem big_2_10_1 : ∀ x ∈ (ords2.drop 1).take 1, EG 10 x := by
  intro x hx
  rw [B_2_10_1_key] at hx
  rw [List.mem_singleton.1 hx]
  intro v hv H
  rw [B_2_10_1_val] at hv
  have e : 13106 = v := by simpa using hv
  subst e
  exact good3 H

theorem eg_2_10 : ∀ key ∈ allOrds 2, EG 10 key := by
  rw [ords_eq_2]
  have h0 : ∀ x ∈ ords2.take 0, EG 10 x := cover_nil _ _
  have h1 : ∀ x ∈ ords2.take (0 + 1), EG 10 x := cover_step h0 big_2_10_0
  have h2 : ∀ x ∈ ords2.take (1 + 1), EG 10 x := cover_step h1 big_2_10_1
  exact cover_done h2 (by rw [ords_len_2])

theorem big_2_15_1 : ∀ x ∈ (ords2.drop 1).take 1, EG 15 x := by
  intro x hx
  rw [B_2_15_1_key] at hx
  rw [List.mem_singleton.1 hx]
  intro v hv H
  rw [B_2_15_1_val] at hv
  have e : 667865 = v := by simpa using hv
  subst e
  exact good4 H

theorem eg_2_15 : ∀ key ∈ allOrds 2, EG 15 key := by
  rw [ords_eq_2]
  have h0 : ∀ x ∈ ords2.take 0, EG 15 x := cover_nil _ _
  have h1 : ∀ x ∈ ords2.take (0 + 1), EG 15 x := cover_step h0 (slice_ok S_2_15_0)
  have h2 : ∀ x ∈ ords2.take (1 + 1), EG 15 x := cover_step h1 big_2_15_1
  exact cover_done h2 (by rw [ords_len_2])

theorem eg_3_1 : ∀ key ∈ allOrds 3, EG 1 key := by
  rw [ords_eq_3]
  have h0 : ∀ x ∈ ords3.take 0, EG 1 x := cover_nil _ _
  have h1 : ∀ x ∈ ords3.take (0 + 6), EG 1 x := cover_step h0 (slice_ok S_3_1_0)
  exact cover_done h1 (by rw [ords_len_3])

theorem eg_3_2 : ∀ key ∈ allOrds 3, EG 2 key := by
  rw [ords_eq_3]
  have h0 : ∀ x ∈ ords3.take 0, EG 2 x := cover_nil _ _
  have h1 : ∀ x ∈ ords3.take (0 + 6), EG 2 x := cover_step h0 (slice_ok S_3_2_0)
  exact cover_done h1 (by rw [ords_len_3])

theorem eg_3_3 : ∀ key ∈ allOrds 3, EG 3 key := by
  rw [ords_eq_3]
  have h0 : ∀ x ∈ ords3.take 0, EG 3 x := cover_nil _ _
  have h1 : ∀ x ∈ ords3.take (0 + 6), EG 3 x := cover_step h0 (slice_ok S_3_3_0)
  exact cover_done h1 (by rw [ords_len_3])

theorem eg_3_4 : ∀ key ∈ allOrds 3, EG 4 key := by
  rw [ords_eq_3]
  have h0 : ∀ x ∈ ords3.take 0, EG 4 x := cover_nil _ _
  have h1 : ∀ x ∈ ords3.take (0 + 6), EG 4 x := cover_step h0 (slice_ok S_3_4_0)
  exact cover_done h1 (by rw [ords_len_3])

theorem eg_3_5 : ∀ key ∈ allOrds 3, EG 5 key := by
  rw [ords_eq_3]
  have h0 : ∀ x ∈ ords3.take 0, EG 5 x := cover_nil _ _
  have h1 : ∀ x ∈ ords3.take (0 + 6), EG 5 x := cover_step h0 (slice_ok S_3_5_0)
  exact cover_done h1 (by rw [ords_len_3])

theorem eg_3_6 : ∀ key ∈ allOrds 3, EG 6 key := by
  rw [ords_eq_3]
  have h0 : ∀ x ∈ ords3.take 0, EG 6 x := cover_nil _ _
  have h1 : ∀ x ∈ ords3.take (0 + 3), EG 6 x := cover_step h0 (slice_ok S_3_6_0)
  have h2 : ∀ x ∈ ords3.take (3 + 3), EG 6 x := cover_step h1 (slice_ok S_3_6_3)
  exact cover_done h2 (by rw [ords_len_3])

theorem eg_3_7 : ∀ key ∈ allOrds 3, EG 7 key := by
  rw [ords_eq_3]
  have h0 : ∀ x ∈ ords3.take 0, EG 7 x := cover_nil _ _
  have h1 : ∀ x ∈ ords3.take (0 + 2), EG 7 x := cover_step h0 (slice_ok S_3_7_0)
  have h2 : ∀ x ∈ ords3.take (2 + 2), EG 7 x := cover_step h1 (slice_ok S_3_7_2)
  have h3 : ∀ x ∈ ords3.take (4 + 2), EG 7 x := cover_step h2 (slice_ok S_3_7_4)
  exact cover_done h3 (by rw [ords_len_3])

theorem eg_3_8 : ∀ key ∈ allOrds 3, EG 8 key := by
  rw [ords_eq_3]
  have h0 : ∀ x ∈ ords3.take 0, EG 8 x := cover_nil _ _
  have h1 : ∀ x ∈ ords3.take (0 + 1), EG 8 x := cover_step h0 (slice_ok S_3_8_0)
  have h2 : ∀ x ∈ ords3.take (1 + 1), EG 8 x := cover_step h1 (slice_ok S_3_8_1)
  have h3 : ∀ x ∈ ords3.take (2 + 1), EG 8 x := cover_step h2 (slice_ok S_3_8_2)
  have h4 : ∀ x ∈ ords3.take (3 + 1), EG 8 x := cover_step h3 (slice_ok S_3_8_3)
  have h5 : ∀ x ∈ ords3.take (4 + 1), EG 8 x := cover_step h4 (slice_ok S_3_8_4)
  have h6 : ∀ x ∈ ords3.take (5 + 1), EG 8 x := cover_step h5 (slice_ok S_3_8_5)
  exact cover_done h6 (by rw [ords_len_3])

theorem big_3_9_0 : ∀ x ∈ (ords3.drop 0).take 1, EG 9 x := by
  intro x hx
  rw [B_3_9_0_key] at hx
  rw [List.mem_singleton.1 hx]
  intro v hv H
  rw [B_3_9_0_val] at hv
  have e : 12763 = v := by simpa using hv
  subst e
  exact good207 H

theorem big_3_9_1 : ∀ x ∈ (ords3.drop 1).take 1, EG 9 x := by
  intro x hx
  rw [B_3_9_1_key] at hx
  rw [List.mem_singleton.1 hx]
  intro v hv H
  rw [B_3_9_1_val] at hv
  have e : 12369 = v := by simpa using hv
  subst e
  exact good208 H

theorem big_3_9_4 : ∀ x ∈ (ords3.drop 4).take 1, EG 9 x := by
  intro x hx
  rw [B_3_9_4_key] at hx
  rw [List.mem_singleton.1 hx]
  intro v hv H
  rw [B_3_9_4_val] at hv
  have e : 12369 = v := by simpa using hv
  subst e
  exact good209 H

theorem big_3_9_5 : ∀ x ∈ (ords3.drop 5).take 1, EG 9 x := by
  intro x hx
  rw [B_3_9_5_key] at hx
  rw [List.mem_singleton.1 hx]
  intro v hv H
  rw [B_3_9_5_val] at hv
  have e : 12763 = v := by simpa using hv
  subst e
  exact good210 H

theorem eg_3_9 : ∀ key ∈ allOrds 3, EG 9 key := by
  rw [ords_eq_3]
  have h0 : ∀ x ∈ ords3.take 0, EG 9 x := cover_nil _ _
  have h1 : ∀ x ∈ ords3.take (0 + 1), EG 9 x := cover_step h0 big_3_9_0
  have h2 : ∀ x ∈ ords3.take (1 + 1), EG 9 x := cover_step h1 big_3_9_1
  have h3 : ∀ x ∈ ords3.take (2 + 1), EG 9 x := cover_step h2 (slice_ok S_3_9_2)
  have h4 : ∀ x ∈ ords3.take (3 + 1), EG 9 x := cover_step h3 (slice_ok S_3_9_3)
  have h5 : ∀ x ∈ ords3.take (4 + 1), EG 9 x := cover_step h4 big_3_9_4
  have h6 : ∀ x ∈ ords3.take (5 + 1), EG 9 x := cover_step h5 big_3_9_5
  exact cover_done h6 (by rw [ords_len_3])

theorem eg_4_1 : ∀ key ∈ allOrds 4, EG 1 key := by
  rw [ords_eq_4]
  have h0 : ∀ x ∈ ords4.take 0, EG 1 x := cover_nil _ _
  have h1 : ∀ x ∈ ords4.take (0 + 24), EG 1 x := cover_step h0 (slice_ok S_4_1_0)
  exact cover_done h1 (by rw [ords_len_4])

theorem eg_4_2 : ∀ key ∈ allOrds 4, EG 2 key := by
  rw [ords_eq_4]
  have h0 : ∀ x ∈ ords4.take 0, EG 2 x := cover_nil _ _
  have h1 : ∀ x ∈ ords4.take (0 + 24), EG 2 x := cover_step h0 (slice_ok S_4_2_0)
  exact cover_done h1 (by rw [ords_len_4])

theorem eg_4_3 : ∀ key ∈ allOrds 4, EG 3 key := by
  rw [ords_eq_4]
  have h0 : ∀ x ∈ ords4.take 0, EG 3 x := cover_nil _ _
  have h1 : ∀ x ∈ ords4.take (0 + 24), EG 3 x := cover_step h0 (slice_ok S_4_3_0)
  exact cover_done h1 (by rw [ords_len_4])

theorem eg_4_4 : ∀ key ∈ allOrds 4, EG 4 key := by
  rw [ords_eq_4]
  have h0 : ∀ x ∈ ords4.take 0, EG 4 x := cover_nil _ _
  have h1 : ∀ x ∈ ords4.take (0 + 18), EG 4 x := cover_step h0 (slice_ok S_4_4_0)
  have h2 : ∀ x ∈ ords4.take (18 + 6), EG 4 x := cover_step h1 (slice_ok S_4_4_18)
  exact cover_done h2 (by rw [ords_len_4])

theorem eg_4_5 : ∀ key ∈ allOrds 4, EG 5 key := by
  rw [ords_eq_4]
  have h0 : ∀ x ∈ ords4.take 0, EG 5 x := cover_nil _ _
  have h1 : ∀ x ∈ ords4.take (0 + 7), EG 5 x := cover_step h0 (slice_ok S_4_5_0)
  have h2 : ∀ x ∈ ords4.take (7 + 8), EG 5 x := cover_step h1 (slice_ok S_4_5_7)
  have h3 : ∀ x ∈ ords4.take (15 + 7), EG 5 x := cover_step h2 (slice_ok S_4_5_15)
  have h4 : ∀ x ∈ ords4.take (22 + 2), EG 5 x := cover_step h3 (slice_ok S_4_5_22)
  exact cover_done h4 (by rw [ords_len_4])

theorem eg_4_6 : ∀ key ∈ allOrds 4, EG 6 key := by
  rw [ords_eq_4]
  have h0 : ∀ x ∈ ords4.take 0, EG 6 x := cover_nil _ _
  have h1 : ∀ x ∈ ords4.take (0 + 4), EG 6 x := cover_step h0 (slice_ok S_4_6_0)
  have h2 : ∀ x ∈ ords4.take (4 + 4), EG 6 x := cover_step h1 (slice_ok S_4_6_4)
  have h3 : ∀ x ∈ ords4.take (8 + 4), EG 6 x := cover_step h2 (slice_ok S_4_6_8)
  have h4 : ∀ x ∈ ords4.take (12 + 4), EG 6 x := cover_step h3 (slice_ok S_4_6_12)
  have h5 : ∀ x ∈ ords4.take (16 + 4), EG 6 x := cover_step h4 (slice_ok S_4_6_16)
  have h6 : ∀ x ∈ ords4.take (20 + 4), EG 6 x := cover_step h5 (slice_ok S_4_6_20)
  exact cover_done h6 (by rw [ords_len_4])

theorem eg_4_7 : ∀ key ∈ allOrds 4, EG 7 key := by
  rw [ords_eq_4]
  have h0 : ∀ x ∈ ords4.take 0, EG 7 x := cover_nil _ _
  have h1 : ∀ x ∈ ords4.take (0 + 3), EG 7 x := cover_step h0 (slice_ok S_4_7_0)
  have h2 : ∀ x ∈ ords4.take (3 + 2), EG 7 x := cover_step h1 (slice_ok S_4_7_3)
  have h3 : ∀ x ∈ ords4.take (5 + 2), EG 7 x := cover_step h2 (slice_ok S_4_7_5)
  have h4 : ∀ x ∈ ords4.take (7 + 1), EG 7 x := cover_step h3 (slice_ok S_4_7_7)
  have h5 : ∀ x ∈ ords4.take (8 + 1), EG 7 x := cover_step h4 (slice_ok S_4_7_8)
  have h6 : ∀ x ∈ ords4.take (9 + 1), EG 7 x := cover_step h5 (slice_ok S_4_7_9)
  have h7 : ∀ x ∈ ords4.take (10 + 2), EG 7 x := cover_step h6 (slice_ok S_4_7_10)
  have h8 : ∀ x ∈ ords4.take (12 + 2), EG 7 x := cover_step h7 (slice_ok S_4_7_12)
  have h9 : ∀ x ∈ ords4.take (14 + 1), EG 7 x := cover_step h8 (slice_ok S_4_7_14)
  have h10 : ∀ x ∈ ords4.take (15 + 1), EG 7 x := cover_step h9 (slice_ok S_4_7_15)
  have h11 : ∀ x ∈ ords4.take (16 + 2), EG 7 x := cover_step h10 (slice_ok S_4_7_16)
  have h12 : ∀ x ∈ ords4.take (18 + 2), EG 7 x := cover_step h11 (slice_ok S_4_7_18)
  have h13 : ∀ x ∈ ords4.take (20 + 1), EG 7 x := cover_step h12 (slice_ok S_4_7_20)
  have h14 : ∀ x ∈ ords4.take (21 + 3), EG 7 x := cover_step h13 (slice_ok S_4_7_21)
  exact cover_done h14 (by rw [ords_len_4])

theorem big_4_8_2 : ∀ x ∈ (ords4.drop 2).take 1, EG 8 x := by
  intro x hx
  rw [B_4_8_2_key] at hx
  rw [List.mem_singleton.1 hx]
  intro v hv H
  rw [B_4_8_2_val] at hv
  have e : 11570 = v := by simpa using hv
  subst e
  exact good211 H

theorem big_4_8_3 : ∀ x ∈ (ords4.drop 3).take 1, EG 8 x := by
  intro x hx
  rw [B_4_8_3_key] at hx
  rw [List.mem_singleton.1 hx]
  intro v hv H
  rw [B_4_8_3_val] at hv
  have e : 11739 = v := by simpa using hv
  subst e
  exact good212 H

theorem big_4_8_20 : ∀ x ∈ (ords4.drop 20).take 1, EG 8 x := by
  intro x hx
  rw [B_4_8_20_key] at hx
  rw [List.mem_singleton.1 hx]
  intro v hv H
  rw [B_4_8_20_val] at hv
  have e : 11739 = v := by simpa using hv
  subst e
  exact good213 H

theorem big_4_8_21 : ∀ x ∈ (ords4.drop 21).take 1, EG 8 x := by
  intro x hx
  rw [B_4_8_21_key] at hx
  rw [List.mem_singleton.1 hx]
  intro v hv H
  rw [B_4_8_21_val] at hv
  have e : 11570 = v := by simpa using hv
  subst e
  exact good214 H

theorem eg_4_8 : ∀ key ∈ allOrds 4, EG 8 key := by
  rw [ords_eq_4]
  have h0 : ∀ x ∈ ords4.take 0, EG 8 x := cover_nil _ _
  have h1 : ∀ x ∈ ords4.take (0 + 1), EG 8 x := cover_step h0 (slice_ok S_4_8_0)
  have h2 : ∀ x ∈ ords4.take (1 + 1), EG 8 x := cover_step h1 (slice_ok S_4_8_1)
  have h3 : ∀ x ∈ ords4.take (2 + 1), EG 8 x := cover_step h2 big_4_8_2
  have h4 : ∀ x ∈ ords4.take (3 + 1), EG 8 x := cover_step h3 big_4_8_3
  have h5 : ∀ x ∈ ords4.take (4 + 1), EG 8 x := cover_step h4 (slice_ok S_4_8_4)
  have h6 : ∀ x ∈ ords4.take (5 + 1), EG 8 x := cover_step h5 (slice_ok S_4_8_5)
  have h7 : ∀ x ∈ ords4.take (6 + 1), EG 8 x := cover_step h6 (slice_ok S_4_8_6)
  have h8 : ∀ x ∈ ords4.take (7 + 1), EG 8 x := cover_step h7 (slice_ok S_4_8_7)
  have h9 : ∀ x ∈ ords4.take (8 + 1), EG 8 x := cover_step h8 (slice_ok S_4_8_8)
  have h10 : ∀ x ∈ ords4.take (9 + 1), EG 8 x := cover_step h9 (slice_ok S_4_8_9)
  have h11 : ∀ x ∈ ords4.take (10 + 1), EG 8 x := cover_step h10 (slice_ok S_4_8_10)
  have h12 : ∀ x ∈ ords4.take (11 + 1), EG 8 x := cover_step h11 (slice_ok S_4_8_11)
  have h13 : ∀ x ∈ ords4.take (12 + 1), EG 8 x := cover_step h12 (slice_ok S_4_8_12)
  have h14 : ∀ x ∈ ords4.take (13 + 1), EG 8 x := cover_step h13 (slice_ok S_4_8_13)
  have h15 : ∀ x ∈ ords4.take (14 + 1), EG 8 x := cover_step h14 (slice_ok S_4_8_14)
  have h16 : ∀ x ∈ ords4.take (15 + 1), EG 8 x := cover_step h15 (slice_ok S_4_8_15)
  have h17 : ∀ x ∈ ords4.take (16 + 1), EG 8 x := cover_step h16 (slice_ok S_4_8_16)
  have h18 : ∀ x ∈ ords4.take (17 + 1), EG 8 x := cover_step h17 (slice_ok S_4_8_17)
  have h19 : ∀ x ∈ ords4.take (18 + 1), EG 8 x := cover_step h18 (slice_ok S_4_8_18)
  have h20 : ∀ x ∈ ords4.take (19 + 1), EG 8 x := cover_step h19 (slice_ok S_4_8_19)
  have h21 : ∀ x ∈ ords4.take (20 + 1), EG 8 x := cover_step h20 big_4_8_20
  have h22 : ∀ x ∈ ords4.take (21 + 1), EG 8 x := cover_step h21 big_4_8_21
  have h23 : ∀ x ∈ ords4.take (22 + 1), EG 8 x := cover_step h22 (slice_ok S_4_8_22)
  have h24 : ∀ x ∈ ords4.take (23 + 1), EG 8 x := cover_step h23 (slice_ok S_4_8_23)
  exact cover_done h24 (by rw [ords_len_4])

theorem eg_5_1 : ∀ key ∈ allOrds 5, EG 1 key := by
  rw [ords_eq_5]
  have h0 : ∀ x ∈ ords5.take 0, EG 1 x := cover_nil _ _
  have h1 : ∀ x ∈ ords5.take (0 + 120), EG 1 x := cover_step h0 (slice_ok S_5_1_0)
  exact cover_done h1 (by rw [ords_len_5])

theorem eg_5_2 : ∀ key ∈ allOrds 5, EG 2 key := by
  rw [ords_eq_5]
  have h0 : ∀ x ∈ ords5.take 0, EG 2 x := cover_nil _ _
  have h1 : ∀ x ∈ ords5.take (0 + 100), EG 2 x := cover_step h0 (slice_ok S_5_2_0)
  have h2 : ∀ x ∈ ords5.take (100 + 20), EG 2 x := cover_step h1 (slice_ok S_5_2_100)
  exact cover_done h2 (by rw [ords_len_5])

theorem eg_5_3 : ∀ key ∈ allOrds 5, EG 3 key := by
  rw [ords_eq_5]
  have h0 : ∀ x ∈ ords5.take 0, EG 3 x := cover_nil _ _
  have h1 : ∀ x ∈ ords5.take (0 + 30), EG 3 x := cover_step h0 (slice_ok S_5_3_0)
  have h2 : ∀ x ∈ ords5.take (30 + 32), EG 3 x := cover_step h1 (slice_ok S_5_3_30)
  have h3 : ∀ x ∈ ords5.take (62 + 33), EG 3 x := cover_step h2 (slice_ok S_5_3_62)
  have h4 : ∀ x ∈ ords5.take (95 + 25), EG 3 x := cover_step h3 (slice_ok S_5_3_95)
  exact cover_done h4 (by rw [ords_len_5])

theorem eg_5_4 : ∀ key ∈ allOrds 5, EG 4 key := by
  rw [ords_eq_5]
  have h0 : ∀ x ∈ ords5.take 0, EG 4 x := cover_nil _ _
  have h1 : ∀ x ∈ ords5.take (0 + 13), EG 4 x := cover_step h0 (slice_ok S_5_4_0)
  have h2 : ∀ x ∈ ords5.take (13 + 13), EG 4 x := cover_step h1 (slice_ok S_5_4_13)
  have h3 : ∀ x ∈ ords5.take (26 + 16), EG 4 x := cover_step h2 (slice_ok S_5_4_26)
  have h4 : ∀ x ∈ ords5.take (42 + 13), EG 4 x := cover_step h3 (slice_ok S_5_4_42)
  have h5 : ∀ x ∈ ords5.take (55 + 17), EG 4 x := cover_step h4 (slice_ok S_5_4_55)
  have h6 : ∀ x ∈ ords5.take (72 + 13), EG 4 x := cover_step h5 (slice_ok S_5_4_72)
  have h7 : ∀ x ∈ ords5.take (85 + 16), EG 4 x := cover_step h6 (slice_ok S_5_4_85)
  have h8 : ∀ x ∈ ords5.take (101 + 14), EG 4 x := cover_step h7 (slice_ok S_5_4_101)
  have h9 : ∀ x ∈ ords5.take (115 + 5), EG 4 x := cover_step h8 (slice_ok S_5_4_115)
  exact cover_done h9 (by rw [ords_len_5])

theorem eg_5_5 : ∀ key ∈ allOrds 5, EG 5 key := by
  rw [ords_eq_5]
  have h0 : ∀ x ∈ ords5.take 0, EG 5 x := cover_nil _ _
  have h1 : ∀ x ∈ ords5.take (0 + 6), EG 5 x := cover_step h0 (slice_ok S_5_5_0)
  have h2 : ∀ x ∈ ords5.take (6 + 7), EG 5 x := cover_step h1 (slice_ok S_5_5_6)
  have h3 : ∀ x ∈ ords5.take (13 + 6), EG 5 x := cover_step h2 (slice_ok S_5_5_13)
  have h4 : ∀ x ∈ ords5.take (19 + 5), EG 5 x := cover_step h3 (slice_ok S_5_5_19)
  have h5 : ∀ x ∈ ords5.take (24 + 7), EG 5 x := cover_step h4 (slice_ok S_5_5_24)
  have h6 : ∀ x ∈ ords5.take (31 + 8), EG 5 x := cover_step h5 (slice_ok S_5_5_31)
  have h7 : ∀ x ∈ ords5.take (39 + 6), EG 5 x := cover_step h6 (slice_ok S_5_5_39)
  have h8 : ∀ x ∈ ords5.take (45 + 8), EG 5 x := cover_step h7 (slice_ok S_5_5_45)
  have h9 : ∀ x ∈ ords5.take (53 + 9), EG 5 x := cover_step h8 (slice_ok S_5_5_53)
  have h10 : ∀ x ∈ ords5.take (62 + 7), EG 5 x := cover_step h9 (slice_ok S_5_5_62)
  have h11 : ∀ x ∈ ords5.take (69 + 8), EG 5 x := cover_step h10 (slice_ok S_5_5_69)
  have h12 : ∀ x ∈ ords5.take (77 + 6), EG 5 x := cover_step h11 (slice_ok S_5_5_77)
  have h13 : ∀ x ∈ ords5.take (83 + 7), EG 5 x := cover_step h12 (slice_ok S_5_5_83)
  have h14 : ∀ x ∈ ords5.take (90 + 7), EG 5 x := cover_step h13 (slice_ok S_5_5_90)
  have h15 : ∀ x ∈ ords5.take (97 + 7), EG 5 x := cover_step h14 (slice_ok S_5_5_97)
  have h16 : ∀ x ∈ ords5.take (104 + 6), EG 5 x := cover_step h15 (slice_ok S_5_5_104)
  have h17 : ∀ x ∈ ords5.take (110 + 6), EG 5 x := cover_step h16 (slice_ok S_5_5_110)
  have h18 : ∀ x ∈ ords5.take (116 + 4), EG 5 x := cover_step h17 (slice_ok S_5_5_116)
  exact cover_done h18 (by rw [ords_len_5])

theorem eg_5_6 : ∀ key ∈ allOrds 5, EG 6 key := by
  rw [ords_eq_5]
  have h0 : ∀ x ∈ ords5.take 0, EG 6 x := cover_nil _ _
  have h1 : ∀ x ∈ ords5.take (0 + 3), EG 6 x := cover_step h0 (slice_ok S_5_6_0)
  have h2 : ∀ x ∈ ords5.take (3 + 3), EG 6 x := cover_step h1 (slice_ok S_5_6_3)
  have h3 : ∀ x ∈ ords5.take (6 + 4), EG 6 x := cover_step h2 (slice_ok S_5_6_6)
  have h4 : ∀ x ∈ ords5.take (10 + 3), EG 6 x := cover_step h3 (slice_ok S_5_6_10)
  have h5 : ∀ x ∈ ords5.take (13 + 2), EG 6 x := cover_step h4 (slice_ok S_5_6_13)
  have h6 : ∀ x ∈ ords5.take (15 + 2), EG 6 x := cover_step h5 (slice_ok S_5_6_15)
  have h7 : ∀ x ∈ ords5.take (17 + 3), EG 6 x := cover_step h6 (slice_ok S_5_6_17)
  have h8 : ∀ x ∈ ords5.take (20 + 3), EG 6 x := cover_step h7 (slice_ok S_5_6_20)
  have h9 : ∀ x ∈ ords5.take (23 + 2), EG 6 x := cover_step h8 (slice_ok S_5_6_23)
  have h10 : ∀ x ∈ ords5.take (25 + 3), EG 6 x := cover_step h9 (slice_ok S_5_6_25)
  have h11 : ∀ x ∈ ords5.take (28 + 2), EG 6 x := cover_step h10 (slice_ok S_5_6_28)
  have h12 : ∀ x ∈ ords5.take (30 + 2), EG 6 x := cover_step h11 (slice_ok S_5_6_30)
  have h13 : ∀ x ∈ ords5.take (32 + 3), EG 6 x := cover_step h12 (slice_ok S_5_6_32)
  have h14 : ∀ x ∈ ords5.take (35 + 2), EG 6 x := cover_step h13 (slice_ok S_5_6_35)
  have h15 : ∀ x ∈ ords5.take (37 + 2), EG 6 x := cover_step h14 (slice_ok S_5_6_37)
  have h16 : ∀ x ∈ ords5.take (39 + 2), EG 6 x := cover_step h15 (slice_ok S_5_6_39)
  have h17 : ∀ x ∈ ords5.take (41 + 2), EG 6 x := cover_step h16 (slice_ok S_5_6_41)
  have h18 : ∀ x ∈ ords5.take (43 + 2), EG 6 x := cover_step h17 (slice_ok S_5_6_43)
  have h19 : ∀ x ∈ ords5.take (45 + 2), EG 6 x := cover_step h18 (slice_ok S_5_6_45)
  have h20 : ∀ x ∈ ords5.take (47 + 3), EG 6 x := cover_step h19 (slice_ok S_5_6_47)
  have h21 : ∀ x ∈ ords5.take (50 + 3), EG 6 x := cover_step h20 (slice_ok S_5_6_50)
  have h22 : ∀ x ∈ ords5.take (53 + 3), EG 6 x := cover_step h21 (slice_ok S_5_6_53)
  have h23 : ∀ x ∈ ords5.take (56 + 2), EG 6 x := cover_step h22 (slice_ok S_5_6_56)
  have h24 : ∀ x ∈ ords5.take (58 + 3), EG 6 x := cover_step h23 (slice_ok S_5_6_58)
  have h25 : ∀ x ∈ ords5.take (61 + 2), EG 6 x := cover_step h24 (slice_ok S_5_6_61)
  have h26 : ∀ x ∈ ords5.take (63 + 2), EG 6 x := cover_step h25 (slice_ok S_5_6_63)
  have h27 : ∀ x ∈ ords5.take (65 + 3), EG 6 x := cover_step h26 (slice_ok S_5_6_65)
  have h28 : ∀ x ∈ ords5.take (68 + 2), EG 6 x := cover_step h27 (slice_ok S_5_6_68)
  have h29 : ∀ x ∈ ords5.take (70 + 3), EG 6 x := cover_step h28 (slice_ok S_5_6_70)
  have h30 : ∀ x ∈ ords5.take (73 + 2), EG 6 x := cover_step h29 (slice_ok S_5_6_73)
  have h31 : ∀ x ∈ ords5.take (75 + 3), EG 6 x := cover_step h30 (slice_ok S_5_6_75)
  have h32 : ∀ x ∈ ords5.take (78 + 2), EG 6 x := cover_step h31 (slice_ok S_5_6_78)
  have h33 : ∀ x ∈ ords5.take (80 + 2), EG 6 x := cover_step h32 (slice_ok S_5_6_80)
  have h34 : ∀ x ∈ ords5.take (82 + 2), EG 6 x := cover_step h33 (slice_ok S_5_6_82)
  have h35 : ∀ x ∈ ords5.take (84 + 3), EG 6 x := cover_step h34 (slice_ok S_5_6_84)
  have h36 : ∀ x ∈ ords5.take (87 + 2), EG 6 x := cover_step h35 (slice_ok S_5_6_87)
  have h37 : ∀ x ∈ ords5.take (89 + 2), EG 6 x := cover_step h36 (slice_ok S_5_6_89)
  have h38 : ∀ x ∈ ords5.take (91 + 3), EG 6 x := cover_step h37 (slice_ok S_5_6_91)
  have h39 : ∀ x ∈ ords5.take (94 + 2), EG 6 x := cover_step h38 (slice_ok S_5_6_94)
  have h40 : ∀ x ∈ ords5.take (96 + 3), EG 6 x := cover_step h39 (slice_ok S_5_6_96)
  have h41 : ∀ x ∈ ords5.take (99 + 3), EG 6 x := cover_step h40 (slice_ok S_5_6_99)
  have h42 : ∀ x ∈ ords5.take (102 + 2), EG 6 x := cover_step h41 (slice_ok S_5_6_102)
  have h43 : ∀ x ∈ ords5.take (104 + 2), EG 6 x := cover_step h42 (slice_ok S_5_6_104)
  have h44 : ∀ x ∈ ords5.take (106 + 2), EG 6 x := cover_step h43 (slice_ok S_5_6_106)
  have h45 : ∀ x ∈ ords5.take (108 + 3), EG 6 x := cover_step h44 (slice_ok S_5_6_108)
  have h46 : ∀ x ∈ ords5.take (111 + 4), EG 6 x := cover_step h45 (slice_ok S_5_6_111)
  have h47 : ∀ x ∈ ords5.take (115 + 3), EG 6 x := cover_step h46 (slice_ok S_5_6_115)
  have h48 : ∀ x ∈ ords5.take (118 + 2), EG 6 x := cover_step h47 (slice_ok S_5_6_118)
  exact cover_done h48 (by rw [ords_len_5])

theorem big_5_7_19 : ∀ x ∈ (ords5.drop 19).take 1, EG 7 x := by
  intro x hx
  rw [B_5_7_19_key] at hx
  rw [List.mem_singleton.1 hx]
  intro v hv H
  rw [B_5_7_19_val] at hv
  have e : 10970 = v := by simpa using hv
  subst e
  exact good215 H

theorem big_5_7_40 : ∀ x ∈ (ords5.drop 40).take 1, EG 7 x := by
  intro x hx
  rw [B_5_7_40_key] at hx
  rw [List.mem_singleton.1 hx]
  intro v hv H
  rw [B_5_7_40_val] at hv
  have e : 11020 = v := by simpa using hv
  subst e
  exact good216 H

theorem big_5_7_45 : ∀ x ∈ (ords5.drop 45).take 1, EG 7 x := by
  intro x hx
  rw [B_5_7_45_key] at hx
  rw [List.mem_singleton.1 hx]
  intro v hv H
  rw [B_5_7_45_val] at hv
  have e : 10800 = v := by simpa using hv
  subst e
  exact good217 H

theorem big_5_7_74 : ∀ x ∈ (ords5.drop 74).take 1, EG 7 x := by
  intro x hx
  rw [B_5_7_74_key] at hx
  rw [List.mem_singleton.1 hx]
  intro v hv H
  rw [B_5_7_74_val] at hv
  have e : 10800 = v := by simpa using hv
  subst e
  exact good218 H

theorem big_5_7_79 : ∀ x ∈ (ords5.drop 79).take 1, EG 7 x := by
  intro x hx
  rw [B_5_7_79_key] at hx
  rw [List.mem_singleton.1 hx]
  intro v hv H
  rw [B_5_7_79_val] at hv
  have e : 11020 = v := by simpa using hv
  subst e
  exact good219 H

theorem big_5_7_100 : ∀ x ∈ (ords5.drop 100).take 1, EG 7 x := by
  intro x hx
  rw [B_5_7_100_key] at hx
  rw [List.mem_singleton.1 hx]
  intro v hv H
  rw [B_5_7_100_val] at hv
  have e : 10970 = v := by simpa using hv
  subst e
  exact good220 H

theorem eg_5_7 : ∀ key ∈ allOrds 5, EG 7 key := by
  rw [ords_eq_5]
  have h0 : ∀ x ∈ ords5.take 0, EG 7 x := cover_nil _ _
  have h1 : ∀ x ∈ ords5.take (0 + 7), EG 7 x := cover_step h0 (slice_ok S_5_7_0)
  have h2 : ∀ x ∈ ords5.take (7 + 2), EG 7 x := cover_step h1 (slice_ok S_5_7_7)
  have h3 : ∀ x ∈ ords5.take (9 + 2), EG 7 x := cover_step h2 (slice_ok S_5_7_9)
  have h4 : ∀ x ∈ ords5.take (11 + 2), EG 7 x := cover_step h3 (slice_ok S_5_7_11)
  have h5 : ∀ x ∈ ords5.take (13 + 1), EG 7 x := cover_step h4 (slice_ok S_5_7_13)
  have h6 : ∀ x ∈ ords5.take (14 + 1), EG 7 x := cover_step h5 (slice_ok S_5_7_14)
  have h7 : ∀ x ∈ ords5.take (15 + 1), EG 7 x := cover_step h6 (slice_ok S_5_7_15)
  have h8 : ∀ x ∈ ords5.take (16 + 1), EG 7 x := cover_step h7 (slice_ok S_5_7_16)
  have h9 : ∀ x ∈ ords5.take (17 + 1), EG 7 x := cover_step h8 (slice_ok S_5_7_17)
  have h10 : ∀ x ∈ ords5.take (18 + 1), EG 7 x := cover_step h9 (slice_ok S_5_7_18)
  have h11 : ∀ x ∈ ords5.take (19 + 1), EG 7 x := cover_step h10 big_5_7_19
  have h12 : ∀ x ∈ ords5.take (20 + 2), EG 7 x := cover_step h11 (slice_ok S_5_7_20)
  have h13 : ∀ x ∈ ords5.take (22 + 1), EG 7 x := cover_step h12 (slice_ok S_5_7_22)
  have h14 : ∀ x ∈ ords5.take (23 + 1), EG 7 x := cover_step h13 (slice_ok S_5_7_23)
  have h15 : ∀ x ∈ ords5.take (24 + 1), EG 7 x := cover_step h14 (slice_ok S_5_7_24)
  have h16 : ∀ x ∈ ords5.take (25 + 1), EG 7 x := cover_step h15 (slice_ok S_5_7_25)
  have h17 : ∀ x ∈ ords5.take (26 + 1), EG 7 x := cover_step h16 (slice_ok S_5_7_26)
  have h18 : ∀ x ∈ ords5.take (27 + 1), EG 7 x := cover_step h17 (slice_ok S_5_7_27)
  have h19 : ∀ x ∈ ords5.take (28 + 2), EG 7 x := cover_step h18 (slice_ok S_5_7_28)
  have h20 : ∀ x ∈ ords5.take (30 + 1), EG 7 x := cover_step h19 (slice_ok S_5_7_30)
  have h21 : ∀ x ∈ ords5.take (31 + 2), EG 7 x := cover_step h20 (slice_ok S_5_7_31)
  have h22 : ∀ x ∈ ords5.take (33 + 2), EG 7 x := cover_step h21 (slice_ok S_5_7_33)
  have h23 : ∀ x ∈ ords5.take (35 + 2), EG 7 x := cover_step h22 (slice_ok S_5_7_35)
  have h24 : ∀ x ∈ ords5.take (37 + 2), EG 7 x := cover_step h23 (slice_ok S_5_7_37)
  have h25 : ∀ x ∈ ords5.take (39 + 1), EG 7 x := cover_step h24 (slice_ok S_5_7_39)
  have h26 : ∀ x ∈ ords5.take (40 + 1), EG 7 x := cover_step h25 big_5_7_40
  have h27 : ∀ x ∈ ords5.take (41 + 2), EG 7 x := cover_step h26 (slice_ok S_5_7_41)
  have h28 : ∀ x ∈ ords5.take (43 + 1), EG 7 x := cover_step h27 (slice_ok S_5_7_43)
  have h29 : ∀ x ∈ ords5.take (44 + 1), EG 7 x := cover_step h28 (slice_ok S_5_7_44)
  have h30 : ∀ x ∈ ords5.take (45 + 1), EG 7 x := cover_step h29 big_5_7_45
  have h31 : ∀ x ∈ ords5.take (46 + 1), EG 7 x := cover_step h30 (slice_ok S_5_7_46)
  have h32 : ∀ x ∈ ords5.take (47 + 2), EG 7 x := cover_step h31 (slice_ok S_5_7_47)
  have h33 : ∀ x ∈ ords5.take (49 + 1), EG 7 x := cover_step h32 (slice_ok S_5_7_49)
  have h34 : ∀ x ∈ ords5.take (50 + 2), EG 7 x := cover_step h33 (slice_ok S_5_7_50)
  have h35 : ∀ x ∈ ords5.take (52 + 2), EG 7 x := cover_step h34 (slice_ok S_5_7_52)
  have h36 : ∀ x ∈ ords5.take (54 + 6), EG 7 x := cover_step h35 (slice_ok S_5_7_54)
  have h37 : ∀ x ∈ ords5.take (60 + 1), EG 7 x := cover_step h36 (slice_ok S_5_7_60)
  have h38 : ∀ x ∈ ords5.take (61 + 2), EG 7 x := cover_step h37 (slice_ok S_5_7_61)
  have h39 : ∀ x ∈ ords5.take (63 + 1), EG 7 x := cover_step h38 (slice_ok S_5_7_63)
  have h40 : ∀ x ∈ ords5.take (64 + 1), EG 7 x := cover_step h39 (slice_ok S_5_7_64)
  have h41 : ∀ x ∈ ords5.take (65 + 2), EG 7 x := cover_step h40 (slice_ok S_5_7_65)
  have h42 : ∀ x ∈ ords5.take (67 + 2), EG 7 x := cover_step h41 (slice_ok S_5_7_67)
  have h43 : ∀ x ∈ ords5.take (69 + 1), EG 7 x := cover_step h42 (slice_ok S_5_7_69)
  have h44 : ∀ x ∈ ords5.take (70 + 1), EG 7 x := cover_step h43 (slice_ok S_5_7_70)
  have h45 : ∀ x ∈ ords5.take (71 + 2), EG 7 x := cover_step h44 (slice_ok S_5_7_71)
  have h46 : ∀ x ∈ ords5.take (73 + 1), EG 7 x := cover_step h45 (slice_ok S_5_7_73)
  have h47 : ∀ x ∈ ords5.take (74 + 1), EG 7 x := cover_step h46 big_5_7_74
  have h48 : ∀ x ∈ ords5.take (75 + 1), EG 7 x := cover_step h47 (slice_ok S_5_7_75)
  have h49 : ∀ x ∈ ords5.take (76 + 2), EG 7 x := cover_step h48 (slice_ok S_5_7_76)
  have h50 : ∀ x ∈ ords5.take (78 + 1), EG 7 x := cover_step h49 (slice_ok S_5_7_78)
  have h51 : ∀ x ∈ ords5.take (79 + 1), EG 7 x := cover_step h50 big_5_7_79
  have h52 : ∀ x ∈ ords5.take (80 + 2), EG 7 x := cover_step h51 (slice_ok S_5_7_80)
  have h53 : ∀ x ∈ ords5.take (82 + 2), EG 7 x := cover_step h52 (slice_ok S_5_7_82)
  have h54 : ∀ x ∈ ords5.take (84 + 1), EG 7 x := cover_step h53 (slice_ok S_5_7_84)
  have h55 : ∀ x ∈ ords5.take (85 + 2), EG 7 x := cover_step h54 (slice_ok S_5_7_85)
  have h56 : ∀ x ∈ ords5.take (87 + 2), EG 7 x := cover_step h55 (slice_ok S_5_7_87)
  have h57 : ∀ x ∈ ords5.take (89 + 1), EG 7 x := cover_step h56 (slice_ok S_5_7_89)
  have h58 : ∀ x ∈ ords5.take (90 + 2), EG 7 x := cover_step h57 (slice_ok S_5_7_90)
  have h59 : ∀ x ∈ ords5.take (92 + 1), EG 7 x := cover_step h58 (slice_ok S_5_7_92)
  have h60 : ∀ x ∈ ords5.take (93 + 1), EG 7 x := cover_step h59 (slice_ok S_5_7_93)
  have h61 : ∀ x ∈ ords5.take (94 + 1), EG 7 x := cover_step h60 (slice_ok S_5_7_94)
  have h62 : ∀ x ∈ ords5.take (95 + 1), EG 7 x := cover_step h61 (slice_ok S_5_7_95)
  have h63 : ∀ x ∈ ords5.take (96 + 1), EG 7 x := cover_step h62 (slice_ok S_5_7_96)
  have h64 : ∀ x ∈ ords5.take (97 + 1), EG 7 x := cover_step h63 (slice_ok S_5_7_97)
  have h65 : ∀ x ∈ ords5.take (98 + 2), EG 7 x := cover_step h64 (slice_ok S_5_7_98)
  have h66 : ∀ x ∈ ords5.take (100 + 1), EG 7 x := cover_step h65 big_5_7_100
  have h67 : ∀ x ∈ ords5.take (101 + 1), EG 7 x := cover_step h66 (slice_ok S_5_7_101)
  have h68 : ∀ x ∈ ords5.take (102 + 1), EG 7 x := cover_step h67 (slice_ok S_5_7_102)
  have h69 : ∀ x ∈ ords5.take (103 + 1), EG 7 x := cover_step h68 (slice_ok S_5_7_103)
  have h70 : ∀ x ∈ ords5.take (104 + 1), EG 7 x := cover_step h69 (slice_ok S_5_7_104)
  have h71 : ∀ x ∈ ords5.take (105 + 1), EG 7 x := cover_step h70 (slice_ok S_5_7_105)
  have h72 : ∀ x ∈ ords5.take (106 + 2), EG 7 x := cover_step h71 (slice_ok S_5_7_106)
  have h73 : ∀ x ∈ ords5.take (108 + 1), EG 7 x := cover_step h72 (slice_ok S_5_7_108)
  have h74 : ∀ x ∈ ords5.take (109 + 11), EG 7 x := cover_step h73 (slice_ok S_5_7_109)
  exact cover_done h74 (by rw [ords_len_5])

theorem eg_6_1 : ∀ key ∈ allOrds 6, EG 1 key := by
  rw [ords_eq_6]
  have h0 : ∀ x ∈ ords6.take 0, EG 1 x := cover_nil _ _
  have h1 : ∀ x ∈ ords6.take (0 + 600), EG 1 x := cover_step h0 (slice_ok S_6_1_0)
  have h2 : ∀ x ∈ ords6.take (600 + 120), EG 1 x := cover_step h1 (slice_ok S_6_1_600)
  exact cover_done h2 (by rw [ords_len_6])

theorem eg_6_2 : ∀ key ∈ allOrds 6, EG 2 key := by
  rw [ords_eq_6]
  have h0 : ∀ x ∈ ords6.take 0, EG 2 x := cover_nil _ _
  have h1 : ∀ x ∈ ords6.take (0 + 88), EG 2 x := cover_step h0 (slice_ok S_6_2_0)
  have h2 : ∀ x ∈ ords6.take (88 + 83), EG 2 x := cover_step h1 (slice_ok S_6_2_88)
  have h3 : ∀ x ∈ ords6.take (171 + 80), EG 2 x := cover_step h2 (slice_ok S_6_2_171)
  have h4 : ∀ x ∈ ords6.take (251 + 84), EG 2 x := cover_step h3 (slice_ok S_6_2_251)
  have h5 : ∀ x ∈ ords6.take (335 + 89), EG 2 x := cover_step h4 (slice_ok S_6_2_335)
  have h6 : ∀ x ∈ ords6.take (424 + 88), EG 2 x := cover_step h5 (slice_ok S_6_2_424)
  have h7 : ∀ x ∈ ords6.take (512 + 75), EG 2 x := cover_step h6 (slice_ok S_6_2_512)
  have h8 : ∀ x ∈ ords6.take (587 + 84), EG 2 x := cover_step h7 (slice_ok S_6_2_587)
  have h9 : ∀ x ∈ ords6.take (671 + 49), EG 2 x := cover_step h8 (slice_ok S_6_2_671)
  exact cover_done h9 (by rw [ords_len_6])

theorem eg_6_3 : ∀ key ∈ allOrds 6, EG 3 key := by
  rw [ords_eq_6]
  have h0 : ∀ x ∈ ords6.take 0, EG 3 x := cover_nil _ _
  have h1 : ∀ x ∈ ords6.take (0 + 23), EG 3 x := cover_step h0 (slice_ok S_6_3_0)
  have h2 : ∀ x ∈ ords6.take (23 + 26), EG 3 x := cover_step h1 (slice_ok S_6_3_23)
  have h3 : ∀ x ∈ ords6.take (49 + 26), EG 3 x := cover_step h2 (slice_ok S_6_3_49)
  have h4 : ∀ x ∈ ords6.take (75 + 20), EG 3 x := cover_step h3 (slice_ok S_6_3_75)
  have h5 : ∀ x ∈ ords6.take (95 + 27), EG 3 x := cover_step h4 (slice_ok S_6_3_95)
  have h6 : ∀ x ∈ ords6.take (122 + 27), EG 3 x := cover_step h5 (slice_ok S_6_3_122)
  have h7 : ∀ x ∈ ords6.take (149 + 27), EG 3 x := cover_step h6 (slice_ok S_6_3_149)
  have h8 : ∀ x ∈ ords6.take (176 + 26), EG 3 x := cover_step h7 (slice_ok S_6_3_176)
  have h9 : ∀ x ∈ ords6.take (202 + 28), EG 3 x := cover_step h8 (slice_ok S_6_3_202)
  have h10 : ∀ x ∈ ords6.take (230 + 28), EG 3 x := cover_step h9 (slice_ok S_6_3_230)
  have h11 : ∀ x ∈ ords6.take (258 + 26), EG 3 x := cover_step h10 (slice_ok S_6_3_258)
  have h12 : ∀ x ∈ ords6.take (284 + 27), EG 3 x := cover_step h11 (slice_ok S_6_3_284)
  have h13 : ∀ x ∈ ords6.take (311 + 22), EG 3 x := cover_step h12 (slice_ok S_6_3_311)
  have h14 : ∀ x ∈ ords6.take (333 + 29), EG 3 x := cover_step h13 (slice_ok S_6_3_333)
  have h15 : ∀ x ∈ ords6.take (362 + 27), EG 3 x := cover_step h14 (slice_ok S_6_3_362)
  have h16 : ∀ x ∈ ords6.take (389 + 23), EG 3 x := cover_step h15 (slice_ok S_6_3_389)
  have h17 : ∀ x ∈ ords6.take (412 + 27), EG 3 x := cover_step h16 (slice_ok S_6_3_412)
  have h18 : ∀ x ∈ ords6.take (439 + 27), EG 3 x := cover_step h17 (slice_ok S_6_3_439)
  have h19 : ∀ x ∈ ords6.take (466 + 29), EG 3 x := cover_step h18 (slice_ok S_6_3_466)
  have h20 : ∀ x ∈ ords6.take (495 + 26), EG 3 x := cover_step h19 (slice_ok S_6_3_495)
  have h21 : ∀ x ∈ ords6.take (521 + 27), EG 3 x := cover_step h20 (slice_ok S_6_3_521)
  have h22 : ∀ x ∈ ords6.take (548 + 28), EG 3 x := cover_step h21 (slice_ok S_6_3_548)
  have h23 : ∀ x ∈ ords6.take (576 + 26), EG 3 x := cover_step h22 (slice_ok S_6_3_576)
  have h24 : ∀ x ∈ ords6.take (602 + 26), EG 3 x := cover_step h23 (slice_ok S_6_3_602)
  have h25 : ∀ x ∈ ords6.take (628 + 21), EG 3 x := cover_step h24 (slice_ok S_6_3_628)
  have h26 : ∀ x ∈ ords6.take (649 + 25), EG 3 x := cover_step h25 (slice_ok S_6_3_649)
  have h27 : ∀ x ∈ ords6.take (674 + 24), EG 3 x := cover_step h26 (slice_ok S_6_3_674)
  have h28 : ∀ x ∈ ords6.take (698 + 22), EG 3 x := cover_step h27 (slice_ok S_6_3_698)
  exact cover_done h28 (by rw [ords_len_6])

theorem eg_6_4 : ∀ key ∈ allOrds 6, EG 4 key := by
  rw [ords_eq_6]
  have h0 : ∀ x ∈ ords6.take 0, EG 4 x := cover_nil _ _
  have h1 : ∀ x ∈ ords6.take (0 + 11), EG 4 x := cover_step h0 (slice_ok S_6_4_0)
  have h2 : ∀ x ∈ ords6.take (11 + 10), EG 4 x := cover_step h1 (slice_ok S_6_4_11)
  have h3 : ∀ x ∈ ords6.take (21 + 8), EG 4 x := cover_step h2 (slice_ok S_6_4_21)
  have h4 : ∀ x ∈ ords6.take (29 + 13), EG 4 x := cover_step h3 (slice_ok S_6_4_29)
  have h5 : ∀ x ∈ ords6.take (42 + 11), EG 4 x := cover_step h4 (slice_ok S_6_4_42)
  have h6 : ∀ x ∈ ords6.take (53 + 11), EG 4 x := cover_step h5 (slice_ok S_6_4_53)
  have h7 : ∀ x ∈ ords6.take (64 + 11), EG 4 x := cover_step h6 (slice_ok S_6_4_64)
  have h8 : ∀ x ∈ ords6.take (75 + 9), EG 4 x := cover_step h7 (slice_ok S_6_4_75)
  have h9 : ∀ x ∈ ords6.take (84 + 11), EG 4 x := cover_step h8 (slice_ok S_6_4_84)
  have h10 : ∀ x ∈ ords6.take (95 + 13), EG 4 x := cover_step h9 (slice_ok S_6_4_95)
  have h11 : ∀ x ∈ ords6.take (108 + 10), EG 4 x := cover_step h10 (slice_ok S_6_4_108)
  have h12 : ∀ x ∈ ords6.take (118 + 13), EG 4 x := cover_step h11 (slice_ok S_6_4_118)
  have h13 : ∀ x ∈ ords6.take (131 + 11), EG 4 x := cover_step h12 (slice_ok S_6_4_131)
  have h14 : ∀ x ∈ ords6.take (142 + 11), EG 4 x := cover_step h13 (slice_ok S_6_4_142)
  have h15 : ∀ x ∈ ords6.take (153 + 12), EG 4 x := cover_step h14 (slice_ok S_6_4_153)
  have h16 : ∀ x ∈ ords6.take (165 + 13), EG 4 x := cover_step h15 (slice_ok S_6_4_165)
  have h17 : ∀ x ∈ ords6.take (178 + 13), EG 4 x := cover_step h16 (slice_ok S_6_4_178)
  have h18 : ∀ x ∈ ords6.take (191 + 13), EG 4 x := cover_step h17 (slice_ok S_6_4_191)
  have h19 : ∀ x ∈ ords6.take (204 + 12), EG 4 x := cover_step h18 (slice_ok S_6_4_204)
  have h20 : ∀ x ∈ ords6.take (216 + 14), EG 4 x := cover_step h19 (slice_ok S_6_4_216)
  have h21 : ∀ x ∈ ords6.take (230 + 13), EG 4 x := cover_step h20 (slice_ok S_6_4_230)
  have h22 : ∀ x ∈ ords6.take (243 + 8), EG 4 x := cover_step h21 (slice_ok S_6_4_243)
  have h23 : ∀ x ∈ ords6.take (251 + 11), EG 4 x := cover_step h22 (slice_ok S_6_4_251)
  have h24 : ∀ x ∈ ords6.take (262 + 11), EG 4 x := cover_step h23 (slice_ok S_6_4_262)
  have h25 : ∀ x ∈ ords6.take (273 + 11), EG 4 x := cover_step h24 (slice_ok S_6_4_273)
  have h26 : ∀ x ∈ ords6.take (284 + 14), EG 4 x := cover_step h25 (slice_ok S_6_4_284)
  have h27 : ∀ x ∈ ords6.take (298 + 11), EG 4 x := cover_step h26 (slice_ok S_6_4_298)
  have h28 : ∀ x ∈ ords6.take (309 + 11), EG 4 x := cover_step h27 (slice_ok S_6_4_309)
  have h29 : ∀ x ∈ ords6.take (320 + 11), EG 4 x := cover_step h28 (slice_ok S_6_4_320)
  have h30 : ∀ x ∈ ords6.take (331 + 11), EG 4 x := cover_step h29 (slice_ok S_6_4_331)
  have h31 : ∀ x ∈ ords6.take (342 + 8), EG 4 x := cover_step h30 (slice_ok S_6_4_342)
  have h32 : ∀ x ∈ ords6.take (350 + 11), EG 4 x := cover_step h31 (slice_ok S_6_4_350)
  have h33 : ∀ x ∈ ords6.take (361 + 10), EG 4 x := cover_step h32 (slice_ok S_6_4_361)
  have h34 : ∀ x ∈ ords6.take (371 + 11), EG 4 x := cover_step h33 (slice_ok S_6_4_371)
  have h35 : ∀ x ∈ ords6.take (382 + 10), EG 4 x := cover_step h34 (slice_ok S_6_4_382)
  have h36 : ∀ x ∈ ords6.take (392 + 11), EG 4 x := cover_step h35 (slice_ok S_6_4_392)
  have h37 : ∀ x ∈ ords6.take (403 + 11), EG 4 x := cover_step h36 (slice_ok S_6_4_403)
  have h38 : ∀ x ∈ ords6.take (414 + 10), EG 4 x := cover_step h37 (slice_ok S_6_4_414)
  have h39 : ∀ x ∈ ords6.take (424 + 15), EG 4 x := cover_step h38 (slice_ok S_6_4_424)
  have h40 : ∀ x ∈ ords6.take (439 + 12), EG 4 x := cover_step h39 (slice_ok S_6_4_439)
  have h41 : ∀ x ∈ ords6.take (451 + 12), EG 4 x := cover_step h40 (slice_ok S_6_4_451)
  have h42 : ∀ x ∈ ords6.take (463 + 9), EG 4 x := cover_step h41 (slice_ok S_6_4_463)
  have h43 : ∀ x ∈ ords6.take (472 + 13), EG 4 x := cover_step h42 (slice_ok S_6_4_472)
  have h44 : ∀ x ∈ ords6.take (485 + 13), EG 4 x := cover_step h43 (slice_ok S_6_4_485)
  have h45 : ∀ x ∈ ords6.take (498 + 12), EG 4 x := cover_step h44 (slice_ok S_6_4_498)
  have h46 : ∀ x ∈ ords6.take (510 + 12), EG 4 x := cover_step h45 (slice_ok S_6_4_510)
  have h47 : ∀ x ∈ ords6.take (522 + 13), EG 4 x := cover_step h46 (slice_ok S_6_4_522)
  have h48 : ∀ x ∈ ords6.take (535 + 13), EG 4 x := cover_step h47 (slice_ok S_6_4_535)
  have h49 : ∀ x ∈ ords6.take (548 + 13), EG 4 x := cover_step h48 (slice_ok S_6_4_548)
  have h50 : ∀ x ∈ ords6.take (561 + 12), EG 4 x := cover_step h49 (slice_ok S_6_4_561)
  have h51 : ∀ x ∈ ords6.take (573 + 10), EG 4 x := cover_step h50 (slice_ok S_6_4_573)
  have h52 : ∀ x ∈ ords6.take (583 + 12), EG 4 x := cover_step h51 (slice_ok S_6_4_583)
  have h53 : ∀ x ∈ ords6.take (595 + 13), EG 4 x := cover_step h52 (slice_ok S_6_4_595)
  have h54 : ∀ x ∈ ords6.take (608 + 11), EG 4 x := cover_step h53 (slice_ok S_6_4_608)
  have h55 : ∀ x ∈ ords6.take (619 + 12), EG 4 x := cover_step h54 (slice_ok S_6_4_619)
  have h56 : ∀ x ∈ ords6.take (631 + 10), EG 4 x := cover_step h55 (slice_ok S_6_4_631)
  have h57 : ∀ x ∈ ords6.take (641 + 10), EG 4 x := cover_step h56 (slice_ok S_6_4_641)
  have h58 : ∀ x ∈ ords6.take (651 + 11), EG 4 x := cover_step h57 (slice_ok S_6_4_651)
  have h59 : ∀ x ∈ ords6.take (662 + 16), EG 4 x := cover_step h58 (slice_ok S_6_4_662)
  have h60 : ∀ x ∈ ords6.take (678 + 13), EG 4 x := cover_step h59 (slice_ok S_6_4_678)
  have h61 : ∀ x ∈ ords6.take (691 + 8), EG 4 x := cover_step h60 (slice_ok S_6_4_691)
  have h62 : ∀ x ∈ ords6.take (699 + 21), EG 4 x := cover_step h61 (slice_ok S_6_4_699)
  exact cover_done h62 (by rw [ords_len_6])

theorem eg_6_5 : ∀ key ∈ allOrds 6, EG 5 key := by
  rw [ords_eq_6]
  have h0 : ∀ x ∈ ords6.take 0, EG 5 x := cover_nil _ _
  have h1 : ∀ x ∈ ords6.take (0 + 22), EG 5 x := cover_step h0 (slice_ok S_6_5_0)
  have h2 : ∀ x ∈ ords6.take (22 + 4), EG 5 x := cover_step h1 (slice_ok S_6_5_22)
  have h3 : ∀ x ∈ ords6.take (26 + 5), EG 5 x := cover_step h2 (slice_ok S_6_5_26)
  have h4 : ∀ x ∈ ords6.take (31 + 5), EG 5 x := cover_step h3 (slice_ok S_6_5_31)
  have h5 : ∀ x ∈ ords6.take (36 + 5), EG 5 x := cover_step h4 (slice_ok S_6_5_36)
  have h6 : ∀ x ∈ ords6.take (41 + 11), EG 5 x := cover_step h5 (slice_ok S_6_5_41)
  have h7 : ∀ x ∈ ords6.take (52 + 7), EG 5 x := cover_step h6 (slice_ok S_6_5_52)
  have h8 : ∀ x ∈ ords6.take (59 + 5), EG 5 x := cover_step h7 (slice_ok S_6_5_59)
  have h9 : ∀ x ∈ ords6.take (64 + 4), EG 5 x := cover_step h8 (slice_ok S_6_5_64)
  have h10 : ∀ x ∈ ords6.take (68 + 6), EG 5 x := cover_step h9 (slice_ok S_6_5_68)
  have h11 : ∀ x ∈ ords6.take (74 + 6), EG 5 x := cover_step h10 (slice_ok S_6_5_74)
  have h12 : ∀ x ∈ ords6.take (80 + 5), EG 5 x := cover_step h11 (slice_ok S_6_5_80)
  have h13 : ∀ x ∈ ords6.take (85 + 5), EG 5 x := cover_step h12 (slice_ok S_6_5_85)
  have h14 : ∀ x ∈ ords6.take (90 + 3), EG 5 x := cover_step h13 (slice_ok S_6_5_90)
  have h15 : ∀ x ∈ ords6.take (93 + 3), EG 5 x := cover_step h14 (slice_ok S_6_5_93)
  have h16 : ∀ x ∈ ords6.take (96 + 4), EG 5 x := cover_step h15 (slice_ok S_6_5_96)
  have h17 : ∀ x ∈ ords6.take (100 + 5), EG 5 x := cover_step h16 (slice_ok S_6_5_100)
  have h18 : ∀ x ∈ ords6.take (105 + 4), EG 5 x := cover_step h17 (slice_ok S_6_5_105)
  have h19 : ∀ x ∈ ords6.take (109 + 4), EG 5 x := cover_step h18 (slice_ok S_6_5_109)
  have h20 : ∀ x ∈ ords6.take (113 + 7), EG 5 x := cover_step h19 (slice_ok S_6_5_113)
  have h21 : ∀ x ∈ ords6.take (120 + 5), EG 5 x := cover_step h20 (slice_ok S_6_5_120)
  have h22 : ∀ x ∈ ords6.take (125 + 5), EG 5 x := cover_step h21 (slice_ok S_6_5_125)
  have h23 : ∀ x ∈ ords6.take (130 + 4), EG 5 x := cover_step h22 (slice_ok S_6_5_130)
  have h24 : ∀ x ∈ ords6.take (134 + 4), EG 5 x := cover_step h23 (slice_ok S_6_5_134)
  have h25 : ∀ x ∈ ords6.take (138 + 3), EG 5 x := cover_step h24 (slice_ok S_6_5_138)
  have h26 : ∀ x ∈ ords6.take (141 + 2), EG 5 x := cover_step h25 (slice_ok S_6_5_141)
  have h27 : ∀ x ∈ ords6.take (143 + 4), EG 5 x := cover_step h26 (slice_ok S_6_5_143)
  have h28 : ∀ x ∈ ords6.take (147 + 2), EG 5 x := cover_step h27 (slice_ok S_6_5_147)
  have h29 : ∀ x ∈ ords6.take (149 + 4), EG 5 x := cover_step h28 (slice_ok S_6_5_149)
  have h30 : ∀ x ∈ ords6.take (153 + 3), EG 5 x := cover_step h29 (slice_ok S_6_5_153)
  have h31 : ∀ x ∈ ords6.take (156 + 4), EG 5 x := cover_step h30 (slice_ok S_6_5_156)
  have h32 : ∀ x ∈ ords6.take (160 + 4), EG 5 x := cover_step h31 (slice_ok S_6_5_160)
  have h33 : ∀ x ∈ ords6.take (164 + 5), EG 5 x := cover_step h32 (slice_ok S_6_5_164)
  have h34 : ∀ x ∈ ords6.take (169 + 5), EG 5 x := cover_step h33 (slice_ok S_6_5_169)
  have h35 : ∀ x ∈ ords6.take (174 + 6), EG 5 x := cover_step h34 (slice_ok S_6_5_174)
  have h36 : ∀ x ∈ ords6.take (180 + 5), EG 5 x := cover_step h35 (slice_ok S_6_5_180)
  have h37 : ∀ x ∈ ords6.take (185 + 5), EG 5 x := cover_step h36 (slice_ok S_6_5_185)
  have h38 : ∀ x ∈ ords6.take (190 + 21), EG 5 x := cover_step h37 (slice_ok S_6_5_190)
  have h39 : ∀ x ∈ ords6.take (211 + 3), EG 5 x := cover_step h38 (slice_ok S_6_5_211)
  have h40 : ∀ x ∈ ords6.take (214 + 4), EG 5 x := cover_step h39 (slice_ok S_6_5_214)
  have h41 : ∀ x ∈ ords6.take (218 + 3), EG 5 x := cover_step h40 (slice_ok S_6_5_218)
  have h42 : ∀ x ∈ ords6.take (221 + 22), EG 5 x := cover_step h41 (slice_ok S_6_5_221)
  have h43 : ∀ x ∈ ords6.take (243 + 5), EG 5 x := cover_step h42 (slice_ok S_6_5_243)
  have h44 : ∀ x ∈ ords6.take (248 + 5), EG 5 x := cover_step h43 (slice_ok S_6_5_248)
  have h45 : ∀ x ∈ ords6.take (253 + 4), EG 5 x := cover_step h44 (slice_ok S_6_5_253)
  have h46 : ∀ x ∈ ords6.take (257 + 5), EG 5 x := cover_step h45 (slice_ok S_6_5_257)
  have h47 : ∀ x ∈ ords6.take (262 + 3), EG 5 x := cover_step h46 (slice_ok S_6_5_262)
  have h48 : ∀ x ∈ ords6.take (265 + 3), EG 5 x := cover_step h47 (slice_ok S_6_5_265)
  have h49 : ∀ x ∈ ords6.take (268 + 3), EG 5 x := cover_step h48 (slice_ok S_6_5_268)
  have h50 : ∀ x ∈ ords6.take (271 + 4), EG 5 x := cover_step h49 (slice_ok S_6_5_271)
  have h51 : ∀ x ∈ ords6.take (275 + 5), EG 5 x := cover_step h50 (slice_ok S_6_5_275)
  have h52 : ∀ x ∈ ords6.take (280 + 4), EG 5 x := cover_step h51 (slice_ok S_6_5_280)
  have h53 : ∀ x ∈ ords6.take (284 + 5), EG 5 x := cover_step h52 (slice_ok S_6_5_284)
  have h54 : ∀ x ∈ ords6.take (289 + 5), EG 5 x := cover_step h53 (slice_ok S_6_5_289)
  have h55 : ∀ x ∈ ords6.take (294 + 4), EG 5 x := cover_step h54 (slice_ok S_6_5_294)
  have h56 : ∀ x ∈ ords6.take (298 + 5), EG 5 x := cover_step h55 (slice_ok S_6_5_298)
  have h57 : ∀ x ∈ ords6.take (303 + 5), EG 5 x := cover_step h56 (slice_ok S_6_5_303)
  have h58 : ∀ x ∈ ords6.take (308 + 6), EG 5 x := cover_step h57 (slice_ok S_6_5_308)
  have h59 : ∀ x ∈ ords6.take (314 + 5), EG 5 x := cover_step h58 (slice_ok S_6_5_314)
  have h60 : ∀ x ∈ ords6.take (319 + 4), EG 5 x := cover_step h59 (slice_ok S_6_5_319)
  have h61 : ∀ x ∈ ords6.take (323 + 4), EG 5 x := cover_step h60 (slice_ok S_6_5_323)
  have h62 : ∀ x ∈ ords6.take (327 + 4), EG 5 x := cover_step h61 (slice_ok S_6_5_327)
  have h63 : ∀ x ∈ ords6.take (331 + 2), EG 5 x := cover_step h62 (slice_ok S_6_5_331)
  have h64 : ∀ x ∈ ords6.take (333 + 3), EG 5 x := cover_step h63 (slice_ok S_6_5_333)
  have h65 : ∀ x ∈ ords6.take (336 + 3), EG 5 x := cover_step h64 (slice_ok S_6_5_336)
  have h66 : ∀ x ∈ ords6.take (339 + 2), EG 5 x := cover_step h65 (slice_ok S_6_5_339)
  have h67 : ∀ x ∈ ords6.take (341 + 3), EG 5 x := cover_step h66 (slice_ok S_6_5_341)
  have h68 : ∀ x ∈ ords6.take (344 + 29), EG 5 x := cover_step h67 (slice_ok S_6_5_344)
  have h69 : ∀ x ∈ ords6.take (373 + 4), EG 5 x := cover_step h68 (slice_ok S_6_5_373)
  have h70 : ∀ x ∈ ords6.take (377 + 3), EG 5 x := cover_step h69 (slice_ok S_6_5_377)
  have h71 : ∀ x ∈ ords6.take (380 + 3), EG 5 x := cover_step h70 (slice_ok S_6_5_380)
  have h72 : ∀ x ∈ ords6.take (383 + 3), EG 5 x := cover_step h71 (slice_ok S_6_5_383)
  have h73 : ∀ x ∈ ords6.take (386 + 2), EG 5 x := cover_step h72 (slice_ok S_6_5_386)
  have h74 : ∀ x ∈ ords6.take (388 + 4), EG 5 x := cover_step h73 (slice_ok S_6_5_388)
  have h75 : ∀ x ∈ ords6.take (392 + 4), EG 5 x := cover_step h74 (slice_ok S_6_5_392)
  have h76 : ∀ x ∈ ords6.take (396 + 4), EG 5 x := cover_step h75 (slice_ok S_6_5_396)
  have h77 : ∀ x ∈ ords6.take (400 + 5), EG 5 x := cover_step h76 (slice_ok S_6_5_400)
  have h78 : ∀ x ∈ ords6.take (405 + 6), EG 5 x := cover_step h77 (slice_ok S_6_5_405)
  have h79 : ∀ x ∈ ords6.take (411 + 5), EG 5 x := cover_step h78 (slice_ok S_6_5_411)
  have h80 : ∀ x ∈ ords6.take (416 + 5), EG 5 x := cover_step h79 (slice_ok S_6_5_416)
  have h81 : ∀ x ∈ ords6.take (421 + 4), EG 5 x := cover_step h80 (slice_ok S_6_5_421)
  have h82 : ∀ x ∈ ords6.take (425 + 5), EG 5 x := cover_step h81 (slice_ok S_6_5_425)
  have h83 : ∀ x ∈ ords6.take (430 + 4), EG 5 x := cover_step h82 (slice_ok S_6_5_430)
  have h84 : ∀ x ∈ ords6.take (434 + 4), EG 5 x := cover_step h83 (slice_ok S_6_5_434)
  have h85 : ∀ x ∈ ords6.take (438 + 5), EG 5 x := cover_step h84 (slice_ok S_6_5_438)
  have h86 : ∀ x ∈ ords6.take (443 + 4), EG 5 x := cover_step h85 (slice_ok S_6_5_443)
  have h87 : ∀ x ∈ ords6.take (447 + 4), EG 5 x := cover_step h86 (slice_ok S_6_5_447)
  have h88 : ∀ x ∈ ords6.take (451 + 3), EG 5 x := cover_step h87 (slice_ok S_6_5_451)
  have h89 : ∀ x ∈ ords6.take (454 + 3), EG 5 x := cover_step h88 (slice_ok S_6_5_454)
  have h90 : ∀ x ∈ ords6.take (457 + 3), EG 5 x := cover_step h89 (slice_ok S_6_5_457)
  have h91 : ∀ x ∈ ords6.take (460 + 4), EG 5 x := cover_step h90 (slice_ok S_6_5_460)
  have h92 : ∀ x ∈ ords6.take (464 + 4), EG 5 x := cover_step h91 (slice_ok S_6_5_464)
  have h93 : ∀ x ∈ ords6.take (468 + 5), EG 5 x := cover_step h92 (slice_ok S_6_5_468)
  have h94 : ∀ x ∈ ords6.take (473 + 5), EG 5 x := cover_step h93 (slice_ok S_6_5_473)
  have h95 : ∀ x ∈ ords6.take (478 + 5), EG 5 x := cover_step h94 (slice_ok S_6_5_478)
  have h96 : ∀ x ∈ ords6.take (483 + 6), EG 5 x := cover_step h95 (slice_ok S_6_5_483)
  have h97 : ∀ x ∈ ords6.take (489 + 5), EG 5 x := cover_step h96 (slice_ok S_6_5_489)
  have h98 : ∀ x ∈ ords6.take (494 + 4), EG 5 x := cover_step h97 (slice_ok S_6_5_494)
  have h99 : ∀ x ∈ ords6.take (498 + 3), EG 5 x := cover_step h98 (slice_ok S_6_5_498)
  have h100 : ∀ x ∈ ords6.take (501 + 3), EG 5 x := cover_step h99 (slice_ok S_6_5_501)
  have h101 : ∀ x ∈ ords6.take (504 + 4), EG 5 x := cover_step h100 (slice_ok S_6_5_504)
  have h102 : ∀ x ∈ ords6.take (508 + 5), EG 5 x := cover_step h101 (slice_ok S_6_5_508)
  have h103 : ∀ x ∈ ords6.take (513 + 4), EG 5 x := cover_step h102 (slice_ok S_6_5_513)
  have h104 : ∀ x ∈ ords6.take (517 + 5), EG 5 x := cover_step h103 (slice_ok S_6_5_517)
  have h105 : ∀ x ∈ ords6.take (522 + 6), EG 5 x := cover_step h104 (slice_ok S_6_5_522)
  have h106 : ∀ x ∈ ords6.take (528 + 3), EG 5 x := cover_step h105 (slice_ok S_6_5_528)
  have h107 : ∀ x ∈ ords6.take (531 + 5), EG 5 x := cover_step h106 (slice_ok S_6_5_531)
  have h108 : ∀ x ∈ ords6.take (536 + 6), EG 5 x := cover_step h107 (slice_ok S_6_5_536)
  have h109 : ∀ x ∈ ords6.take (542 + 5), EG 5 x := cover_step h108 (slice_ok S_6_5_542)
  have h110 : ∀ x ∈ ords6.take (547 + 4), EG 5 x := cover_step h109 (slice_ok S_6_5_547)
  have h111 : ∀ x ∈ ords6.take (551 + 5), EG 5 x := cover_step h110 (slice_ok S_6_5_551)
  have h112 : ∀ x ∈ ords6.take (556 + 4), EG 5 x := cover_step h111 (slice_ok S_6_5_556)
  have h113 : ∀ x ∈ ords6.take (560 + 4), EG 5 x := cover_step h112 (slice_ok S_6_5_560)
  have h114 : ∀ x ∈ ords6.take (564 + 4), EG 5 x := cover_step h113 (slice_ok S_6_5_564)
  have h115 : ∀ x ∈ ords6.take (568 + 3), EG 5 x := cover_step h114 (slice_ok S_6_5_568)
  have h116 : ∀ x ∈ ords6.take (571 + 3), EG 5 x := cover_step h115 (slice_ok S_6_5_571)
  have h117 : ∀ x ∈ ords6.take (574 + 3), EG 5 x := cover_step h116 (slice_ok S_6_5_574)
  have h118 : ∀ x ∈ ords6.take (577 + 3), EG 5 x := cover_step h117 (slice_ok S_6_5_577)
  have h119 : ∀ x ∈ ords6.take (580 + 4), EG 5 x := cover_step h118 (slice_ok S_6_5_580)
  have h120 : ∀ x ∈ ords6.take (584 + 5), EG 5 x := cover_step h119 (slice_ok S_6_5_584)
  have h121 : ∀ x ∈ ords6.take (589 + 5), EG 5 x := cover_step h120 (slice_ok S_6_5_589)
  have h122 : ∀ x ∈ ords6.take (594 + 5), EG 5 x := cover_step h121 (slice_ok S_6_5_594)
  have h123 : ∀ x ∈ ords6.take (599 + 6), EG 5 x := cover_step h122 (slice_ok S_6_5_599)
  have h124 : ∀ x ∈ ords6.take (605 + 4), EG 5 x := cover_step h123 (slice_ok S_6_5_605)
  have h125 : ∀ x ∈ ords6.take (609 + 4), EG 5 x := cover_step h124 (slice_ok S_6_5_609)
  have h126 : ∀ x ∈ ords6.take (613 + 4), EG 5 x := cover_step h125 (slice_ok S_6_5_613)
  have h127 : ∀ x ∈ ords6.take (617 + 4), EG 5 x := cover_step h126 (slice_ok S_6_5_617)
  have h128 : ∀ x ∈ ords6.take (621 + 4), EG 5 x := cover_step h127 (slice_ok S_6_5_621)
  have h129 : ∀ x ∈ ords6.take (625 + 3), EG 5 x := cover_step h128 (slice_ok S_6_5_625)
  have h130 : ∀ x ∈ ords6.take (628 + 4), EG 5 x := cover_step h129 (slice_ok S_6_5_628)
  have h131 : ∀ x ∈ ords6.take (632 + 6), EG 5 x := cover_step h130 (slice_ok S_6_5_632)
  have h132 : ∀ x ∈ ords6.take (638 + 6), EG 5 x := cover_step h131 (slice_ok S_6_5_638)
  have h133 : ∀ x ∈ ords6.take (644 + 6), EG 5 x := cover_step h132 (slice_ok S_6_5_644)
  have h134 : ∀ x ∈ ords6.take (650 + 5), EG 5 x := cover_step h133 (slice_ok S_6_5_650)
  have h135 : ∀ x ∈ ords6.take (655 + 5), EG 5 x := cover_step h134 (slice_ok S_6_5_655)
  have h136 : ∀ x ∈ ords6.take (660 + 7), EG 5 x := cover_step h135 (slice_ok S_6_5_660)
  have h137 : ∀ x ∈ ords6.take (667 + 11), EG 5 x := cover_step h136 (slice_ok S_6_5_667)
  have h138 : ∀ x ∈ ords6.take (678 + 5), EG 5 x := cover_step h137 (slice_ok S_6_5_678)
  have h139 : ∀ x ∈ ords6.take (683 + 5), EG 5 x := cover_step h138 (slice_ok S_6_5_683)
  have h140 : ∀ x ∈ ords6.take (688 + 5), EG 5 x := cover_step h139 (slice_ok S_6_5_688)
  have h141 : ∀ x ∈ ords6.take (693 + 4), EG 5 x := cover_step h140 (slice_ok S_6_5_693)
  have h142 : ∀ x ∈ ords6.take (697 + 4), EG 5 x := cover_step h141 (slice_ok S_6_5_697)
  have h143 : ∀ x ∈ ords6.take (701 + 19), EG 5 x := cover_step h142 (slice_ok S_6_5_701)
  exact cover_done h143 (by rw [ords_len_6])

theorem big_6_6_141 : ∀ x ∈ (ords6.drop 141).take 1, EG 6 x := by
  intro x hx
  rw [B_6_6_141_key] at hx
  rw [List.mem_singleton.1 hx]
  intro v hv H
  rw [B_6_6_141_val] at hv
  have e : 8945 = v := by simpa using hv
  subst e
  exact good221 H

theorem big_6_6_177 : ∀ x ∈ (ords6.drop 177).take 1, EG 6 x := by
  intro x hx
  rw [B_6_6_177_key] at hx
  rw [List.mem_singleton.1 hx]
  intro v hv H
  rw [B_6_6_177_val] at hv
  have e : 8972 = v := by simpa using hv
  subst e
  exact good222 H

theorem big_6_6_255 : ∀ x ∈ (ords6.drop 255).take 1, EG 6 x := by
  intro x hx
  rw [B_6_6_255_key] at hx
  rw [List.mem_singleton.1 hx]
  intro v hv H
  rw [B_6_6_255_val] at hv
  have e : 9149 = v := by simpa using hv
  subst e
  exact good223 H

theorem big_6_6_262 : ∀ x ∈ (ords6.drop 262).take 1, EG 6 x := by
  intro x hx
  rw [B_6_6_262_key] at hx
  rw [List.mem_singleton.1 hx]
  intro v hv H
  rw [B_6_6_262_val] at hv
  have e : 9235 = v := by simpa using hv
  subst e
  exact good224 H

theorem big_6_6_263 : ∀ x ∈ (ords6.drop 263).take 1, EG 6 x := by
  intro x hx
  rw [B_6_6_263_key] at hx
  rw [List.mem_singleton.1 hx]
  intro v hv H
  rw [B_6_6_263_val] at hv
  have e : 9482 = v := by simpa using hv
  subst e
  exact good225 H

theorem big_6_6_269 : ∀ x ∈ (ords6.drop 269).take 1, EG 6 x := by
  intro x hx
  rw [B_6_6_269_key] at hx
  rw [List.mem_singleton.1 hx]
  intro v hv H
  rw [B_6_6_269_val] at hv
  have e : 9714 = v := by simpa using hv
  subst e
  exact good226 H

theorem big_6_6_273 : ∀ x ∈ (ords6.drop 273).take 1, EG 6 x := by
  intro x hx
  rw [B_6_6_273_key] at hx
  rw [List.mem_singleton.1 hx]
  intro v hv H
  rw [B_6_6_273_val] at hv
  have e : 9146 = v := by simpa using hv
  subst e
  exact good227 H

theorem big_6_6_274 : ∀ x ∈ (ords6.drop 274).take 1, EG 6 x := by
  intro x hx
  rw [B_6_6_274_key] at hx
  rw [List.mem_singleton.1 hx]
  intro v hv H
  rw [B_6_6_274_val] at hv
  have e : 9208 = v := by simpa using hv
  subst e
  exact good228 H

theorem big_6_6_275 : ∀ x ∈ (ords6.drop 275).take 1, EG 6 x := by
  intro x hx
  rw [B_6_6_275_key] at hx
  rw [List.mem_singleton.1 hx]
  intro v hv H
  rw [B_6_6_275_val] at hv
  have e : 9456 = v := by simpa using hv
  subst e
  exact good229 H

theorem big_6_6_279 : ∀ x ∈ (ords6.drop 279).take 1, EG 6 x := by
  intro x hx
  rw [B_6_6_279_key] at hx
  rw [List.mem_singleton.1 hx]
  intro v hv H
  rw [B_6_6_279_val] at hv
  have e : 9044 = v := by simpa using hv
  subst e
  exact good230 H

theorem big_6_6_542 : ∀ x ∈ (ords6.drop 542).take 1, EG 6 x := by
  intro x hx
  rw [B_6_6_542_key] at hx
  rw [List.mem_singleton.1 hx]
  intro v hv H
  rw [B_6_6_542_val] at hv
  have e : 8972 = v := by simpa using hv
  subst e
  exact good231 H

theorem big_6_6_578 : ∀ x ∈ (ords6.drop 578).take 1, EG 6 x := by
  intro x hx
  rw [B_6_6_578_key] at hx
  rw [List.mem_singleton.1 hx]
  intro v hv H
  rw [B_6_6_578_val] at hv
  have e : 8945 = v := by simpa using hv
  subst e
  exact good232 H

theorem eg_6_6 : ∀ key ∈ allOrds 6, EG 6 key := by
  rw [ords_eq_6]
  have h0 : ∀ x ∈ ords6.take 0, EG 6 x := cover_nil _ _
  have h1 : ∀ x ∈ ords6.take (0 + 134), EG 6 x := cover_step h0 (slice_ok S_6_6_0)
  have h2 : ∀ x ∈ ords6.take (134 + 2), EG 6 x := cover_step h1 (slice_ok S_6_6_134)
  have h3 : ∀ x ∈ ords6.take (136 + 1), EG 6 x := cover_step h2 (slice_ok S_6_6_136)
  have h4 : ∀ x ∈ ords6.take (137 + 1), EG 6 x := cover_step h3 (slice_ok S_6_6_137)
  have h5 : ∀ x ∈ ords6.take (138 + 2), EG 6 x := cover_step h4 (slice_ok S_6_6_138)
  have h6 : ∀ x ∈ ords6.take (140 + 1), EG 6 x := cover_step h5 (slice_ok S_6_6_140)
  have h7 : ∀ x ∈ ords6.take (141 + 1), EG 6 x := cover_step h6 big_6_6_141
  have h8 : ∀ x ∈ ords6.take (142 + 2), EG 6 x := cover_step h7 (slice_ok S_6_6_142)
  have h9 : ∀ x ∈ ords6.take (144 + 2), EG 6 x := cover_step h8 (slice_ok S_6_6_144)
  have h10 : ∀ x ∈ ords6.take (146 + 2), EG 6 x := cover_step h9 (slice_ok S_6_6_146)
  have h11 : ∀ x ∈ ords6.take (148 + 1), EG 6 x := cover_step h10 (slice_ok S_6_6_148)
  have h12 : ∀ x ∈ ords6.take (149 + 1), EG 6 x := cover_step h11 (slice_ok S_6_6_149)
  have h13 : ∀ x ∈ ords6.take (150 + 1), EG 6 x := cover_step h12 (slice_ok S_6_6_150)
  have h14 : ∀ x ∈ ords6.take (151 + 1), EG 6 x := cover_step h13 (slice_ok S_6_6_151)
  have h15 : ∀ x ∈ ords6.take (152 + 1), EG 6 x := cover_step h14 (slice_ok S_6_6_152)
  have h16 : ∀ x ∈ ords6.take (153 + 1), EG 6 x := cover_step h15 (slice_ok S_6_6_153)
  have h17 : ∀ x ∈ ords6.take (154 + 1), EG 6 x := cover_step h16 (slice_ok S_6_6_154)
  have h18 : ∀ x ∈ ords6.take (155 + 2), EG 6 x := cover_step h17 (slice_ok S_6_6_155)
  have h19 : ∀ x ∈ ords6.take (157 + 2), EG 6 x := cover_step h18 (slice_ok S_6_6_157)
  have h20 : ∀ x ∈ ords6.take (159 + 2), EG 6 x := cover_step h19 (slice_ok S_6_6_159)
  have h21 : ∀ x ∈ ords6.take (161 + 1), EG 6 x := cover_step h20 (slice_ok S_6_6_161)
  have h22 : ∀ x ∈ ords6.take (162 + 2), EG 6 x := cover_step h21 (slice_ok S_6_6_162)
  have h23 : ∀ x ∈ ords6.take (164 + 1), EG 6 x := cover_step h22 (slice_ok S_6_6_164)
  have h24 : ∀ x ∈ ords6.take (165 + 1), EG 6 x := cover_step h23 (slice_ok S_6_6_165)
  have h25 : ∀ x ∈ ords6.take (166 + 1), EG 6 x := cover_step h24 (slice_ok S_6_6_166)
  have h26 : ∀ x ∈ ords6.take (167 + 1), EG 6 x := cover_step h25 (slice_ok S_6_6_167)
  have h27 : ∀ x ∈ ords6.take (168 + 2), EG 6 x := cover_step h26 (slice_ok S_6_6_168)
  have h28 : ∀ x ∈ ords6.take (170 + 2), EG 6 x := cover_step h27 (slice_ok S_6_6_170)
  have h29 : ∀ x ∈ ords6.take (172 + 1), EG 6 x := cover_step h28 (slice_ok S_6_6_172)
  have h30 : ∀ x ∈ ords6.take (173 + 1), EG 6 x := cover_step h29 (slice_ok S_6_6_173)
  have h31 : ∀ x ∈ ords6.take (174 + 2), EG 6 x := cover_step h30 (slice_ok S_6_6_174)
  have h32 : ∀ x ∈ ords6.take (176 + 1), EG 6 x := cover_step h31 (slice_ok S_6_6_176)
  have h33 : ∀ x ∈ ords6.take (177 + 1), EG 6 x := cover_step h32 big_6_6_177
  have h34 : ∀ x ∈ ords6.take (178 + 1), EG 6 x := cover_step h33 (slice_ok S_6_6_178)
  have h35 : ∀ x ∈ ords6.take (179 + 2), EG 6 x := cover_step h34 (slice_ok S_6_6_179)
  have h36 : ∀ x ∈ ords6.take (181 + 1), EG 6 x := cover_step h35 (slice_ok S_6_6_181)
  have h37 : ∀ x ∈ ords6.take (182 + 2), EG 6 x := cover_step h36 (slice_ok S_6_6_182)
  have h38 : ∀ x ∈ ords6.take (184 + 2), EG 6 x := cover_step h37 (slice_ok S_6_6_184)
  have h39 : ∀ x ∈ ords6.take (186 + 2), EG 6 x := cover_step h38 (slice_ok S_6_6_186)
  have h40 : ∀ x ∈ ords6.take (188 + 2), EG 6 x := cover_step h39 (slice_ok S_6_6_188)
  have h41 : ∀ x ∈ ords6.take (190 + 56), EG 6 x := cover_step h40 (slice_ok S_6_6_190)
  have h42 : ∀ x ∈ ords6.take (246 + 3), EG 6 x := cover_step h41 (slice_ok S_6_6_246)
  have h43 : ∀ x ∈ ords6.take (249 + 1), EG 6 x := cover_step h42 (slice_ok S_6_6_249)
  have h44 : ∀ x ∈ ords6.take (250 + 2), EG 6 x := cover_step h43 (slice_ok S_6_6_250)
  have h45 : ∀ x ∈ ords6.take (252 + 2), EG 6 x := cover_step h44 (slice_ok S_6_6_252)
  have h46 : ∀ x ∈ ords6.take (254 + 1), EG 6 x := cover_step h45 (slice_ok S_6_6_254)
  have h47 : ∀ x ∈ ords6.take (255 + 1), EG 6 x := cover_step h46 big_6_6_255
  have h48 : ∀ x ∈ ords6.take (256 + 1), EG 6 x := cover_step h47 (slice_ok S_6_6_256)
  have h49 : ∀ x ∈ ords6.take (257 + 1), EG 6 x := cover_step h48 (slice_ok S_6_6_257)
  have h50 : ∀ x ∈ ords6.take (258 + 2), EG 6 x := cover_step h49 (slice_ok S_6_6_258)
  have h51 : ∀ x ∈ ords6.take (260 + 2), EG 6 x := cover_step h50 (slice_ok S_6_6_260)
  have h52 : ∀ x ∈ ords6.take (262 + 1), EG 6 x := cover_step h51 big_6_6_262
  have h53 : ∀ x ∈ ords6.take (263 + 1), EG 6 x := cover_step h52 big_6_6_263
  have h54 : ∀ x ∈ ords6.take (264 + 2), EG 6 x := cover_step h53 (slice_ok S_6_6_264)
  have h55 : ∀ x ∈ ords6.take (266 + 2), EG 6 x := cover_step h54 (slice_ok S_6_6_266)
  have h56 : ∀ x ∈ ords6.take (268 + 1), EG 6 x := cover_step h55 (slice_ok S_6_6_268)
  have h57 : ∀ x ∈ ords6.take (269 + 1), EG 6 x := cover_step h56 big_6_6_269
  have h58 : ∀ x ∈ ords6.take (270 + 2), EG 6 x := cover_step h57 (slice_ok S_6_6_270)
  have h59 : ∀ x ∈ ords6.take (272 + 1), EG 6 x := cover_step h58 (slice_ok S_6_6_272)
  have h60 : ∀ x ∈ ords6.take (273 + 1), EG 6 x := cover_step h59 big_6_6_273
  have h61 : ∀ x ∈ ords6.take (274 + 1), EG 6 x := cover_step h60 big_6_6_274
  have h62 : ∀ x ∈ ords6.take (275 + 1), EG 6 x := cover_step h61 big_6_6_275
  have h63 : ∀ x ∈ ords6.take (276 + 1), EG 6 x := cover_step h62 (slice_ok S_6_6_276)
  have h64 : ∀ x ∈ ords6.take (277 + 2), EG 6 x := cover_step h63 (slice_ok S_6_6_277)
  have h65 : ∀ x ∈ ords6.take (279 + 1), EG 6 x := cover_step h64 big_6_6_279
  have h66 : ∀ x ∈ ords6.take (280 + 1), EG 6 x := cover_step h65 (slice_ok S_6_6_280)
  have h67 : ∀ x ∈ ords6.take (281 + 1), EG 6 x := cover_step h66 (slice_ok S_6_6_281)
  have h68 : ∀ x ∈ ords6.take (282 + 3), EG 6 x := cover_step h67 (slice_ok S_6_6_282)
  have h69 : ∀ x ∈ ords6.take (285 + 1), EG 6 x := cover_step h68 (slice_ok S_6_6_285)
  have h70 : ∀ x ∈ ords6.take (286 + 1), EG 6 x := cover_step h69 (slice_ok S_6_6_286)
  have h71 : ∀ x ∈ ords6.take (287 + 1), EG 6 x := cover_step h70 (slice_ok S_6_6_287)
  have h72 : ∀ x ∈ ords6.take (288 + 2), EG 6 x := cover_step h71 (slice_ok S_6_6_288)
  have h73 : ∀ x ∈ ords6.take (290 + 2), EG 6 x := cover_step h72 (slice_ok S_6_6_290)
  have h74 : ∀ x ∈ ords6.take (292 + 1), EG 6 x := cover_step h73 (slice_ok S_6_6_292)
  have h75 : ∀ x ∈ ords6.take (293 + 1), EG 6 x := cover_step h74 (slice_ok S_6_6_293)
  have h76 : ∀ x ∈ ords6.take (294 + 2), EG 6 x := cover_step h75 (slice_ok S_6_6_294)
  have h77 : ∀ x ∈ ords6.take (296 + 2), EG 6 x := cover_step h76 (slice_ok S_6_6_296)
  have h78 : ∀ x ∈ ords6.take (298 + 1), EG 6 x := cover_step h77 (slice_ok S_6_6_298)
  have h79 : ∀ x ∈ ords6.take (299 + 2), EG 6 x := cover_step h78 (slice_ok S_6_6_299)
  have h80 : ∀ x ∈ ords6.take (301 + 1), EG 6 x := cover_step h79 (slice_ok S_6_6_301)
  have h81 : ∀ x ∈ ords6.take (302 + 1), EG 6 x := cover_step h80 (slice_ok S_6_6_302)
  have h82 : ∀ x ∈ ords6.take (303 + 1), EG 6 x := cover_step h81 (slice_ok S_6_6_303)
  have h83 : ∀ x ∈ ords6.take (304 + 2), EG 6 x := cover_step h82 (slice_ok S_6_6_304)
  have h84 : ∀ x ∈ ords6.take (306 + 2), EG 6 x := cover_step h83 (slice_ok S_6_6_306)
  have h85 : ∀ x ∈ ords6.take (308 + 2), EG 6 x := cover_step h84 (slice_ok S_6_6_308)
  have h86 : ∀ x ∈ ords6.take (310 + 8), EG 6 x := cover_step h85 (slice_ok S_6_6_310)
  have h87 : ∀ x ∈ ords6.take (318 + 3), EG 6 x := cover_step h86 (slice_ok S_6_6_318)
  have h88 : ∀ x ∈ ords6.take (321 + 2), EG 6 x := cover_step h87 (slice_ok S_6_6_321)
  have h89 : ∀ x ∈ ords6.take (323 + 67), EG 6 x := cover_step h88 (slice_ok S_6_6_323)
  have h90 : ∀ x ∈ ords6.take (390 + 2), EG 6 x := cover_step h89 (slice_ok S_6_6_390)
  have h91 : ∀ x ∈ ords6.take (392 + 3), EG 6 x := cover_step h90 (slice_ok S_6_6_392)
  have h92 : ∀ x ∈ ords6.take (395 + 1), EG 6 x := cover_step h91 (slice_ok S_6_6_395)
  have h93 : ∀ x ∈ ords6.take (396 + 1), EG 6 x := cover_step h92 (slice_ok S_6_6_396)
  have h94 : ∀ x ∈ ords6.take (397 + 2), EG 6 x := cover_step h93 (slice_ok S_6_6_397)
  have h95 : ∀ x ∈ ords6.take (399 + 21), EG 6 x := cover_step h94 (slice_ok S_6_6_399)
  have h96 : ∀ x ∈ ords6.take (420 + 1), EG 6 x := cover_step h95 (slice_ok S_6_6_420)
  have h97 : ∀ x ∈ ords6.take (421 + 2), EG 6 x := cover_step h96 (slice_ok S_6_6_421)
  have h98 : ∀ x ∈ ords6.take (423 + 2), EG 6 x := cover_step h97 (slice_ok S_6_6_423)
  have h99 : ∀ x ∈ ords6.take (425 + 1), EG 6 x := cover_step h98 (slice_ok S_6_6_425)
  have h100 : ∀ x ∈ ords6.take (426 + 1), EG 6 x := cover_step h99 (slice_ok S_6_6_426)
  have h101 : ∀ x ∈ ords6.take (427 + 1), EG 6 x := cover_step h100 (slice_ok S_6_6_427)
  have h102 : ∀ x ∈ ords6.take (428 + 3), EG 6 x := cover_step h101 (slice_ok S_6_6_428)
  have h103 : ∀ x ∈ ords6.take (431 + 1), EG 6 x := cover_step h102 (slice_ok S_6_6_431)
  have h104 : ∀ x ∈ ords6.take (432 + 1), EG 6 x := cover_step h103 (slice_ok S_6_6_432)
  have h105 : ∀ x ∈ ords6.take (433 + 1), EG 6 x := cover_step h104 (slice_ok S_6_6_433)
  have h106 : ∀ x ∈ ords6.take (434 + 1), EG 6 x := cover_step h105 (slice_ok S_6_6_434)
  have h107 : ∀ x ∈ ords6.take (435 + 93), EG 6 x := cover_step h106 (slice_ok S_6_6_435)
  have h108 : ∀ x ∈ ords6.take (528 + 2), EG 6 x := cover_step h107 (slice_ok S_6_6_528)
  have h109 : ∀ x ∈ ords6.take (530 + 2), EG 6 x := cover_step h108 (slice_ok S_6_6_530)
  have h110 : ∀ x ∈ ords6.take (532 + 2), EG 6 x := cover_step h109 (slice_ok S_6_6_532)
  have h111 : ∀ x ∈ ords6.take (534 + 2), EG 6 x := cover_step h110 (slice_ok S_6_6_534)
  have h112 : ∀ x ∈ ords6.take (536 + 2), EG 6 x := cover_step h111 (slice_ok S_6_6_536)
  have h113 : ∀ x ∈ ords6.take (538 + 1), EG 6 x := cover_step h112 (slice_ok S_6_6_538)
  have h114 : ∀ x ∈ ords6.take (539 + 2), EG 6 x := cover_step h113 (slice_ok S_6_6_539)
  have h115 : ∀ x ∈ ords6.take (541 + 1), EG 6 x := cover_step h114 (slice_ok S_6_6_541)
  have h116 : ∀ x ∈ ords6.take (542 + 1), EG 6 x := cover_step h115 big_6_6_542
  have h117 : ∀ x ∈ ords6.take (543 + 2), EG 6 x := cover_step h116 (slice_ok S_6_6_543)
  have h118 : ∀ x ∈ ords6.take (545 + 1), EG 6 x := cover_step h117 (slice_ok S_6_6_545)
  have h119 : ∀ x ∈ ords6.take (546 + 1), EG 6 x := cover_step h118 (slice_ok S_6_6_546)
  have h120 : ∀ x ∈ ords6.take (547 + 1), EG 6 x := cover_step h119 (slice_ok S_6_6_547)
  have h121 : ∀ x ∈ ords6.take (548 + 2), EG 6 x := cover_step h120 (slice_ok S_6_6_548)
  have h122 : ∀ x ∈ ords6.take (550 + 2), EG 6 x := cover_step h121 (slice_ok S_6_6_550)
  have h123 : ∀ x ∈ ords6.take (552 + 1), EG 6 x := cover_step h122 (slice_ok S_6_6_552)
  have h124 : ∀ x ∈ ords6.take (553 + 1), EG 6 x := cover_step h123 (slice_ok S_6_6_553)
  have h125 : ∀ x ∈ ords6.take (554 + 1), EG 6 x := cover_step h124 (slice_ok S_6_6_554)
  have h126 : ∀ x ∈ ords6.take (555 + 2), EG 6 x := cover_step h125 (slice_ok S_6_6_555)
  have h127 : ∀ x ∈ ords6.take (557 + 14), EG 6 x := cover_step h126 (slice_ok S_6_6_557)
  have h128 : ∀ x ∈ ords6.take (571 + 1), EG 6 x := cover_step h127 (slice_ok S_6_6_571)
  have h129 : ∀ x ∈ ords6.take (572 + 2), EG 6 x := cover_step h128 (slice_ok S_6_6_572)
  have h130 : ∀ x ∈ ords6.take (574 + 2), EG 6 x := cover_step h129 (slice_ok S_6_6_574)
  have h131 : ∀ x ∈ ords6.take (576 + 2), EG 6 x := cover_step h130 (slice_ok S_6_6_576)
  have h132 : ∀ x ∈ ords6.take (578 + 1), EG 6 x := cover_step h131 big_6_6_578
  have h133 : ∀ x ∈ ords6.take (579 + 2), EG 6 x := cover_step h132 (slice_ok S_6_6_579)
  have h134 : ∀ x ∈ ords6.take (581 + 1), EG 6 x := cover_step h133 (slice_ok S_6_6_581)
  have h135 : ∀ x ∈ ords6.take (582 + 1), EG 6 x := cover_step h134 (slice_ok S_6_6_582)
  have h136 : ∀ x ∈ ords6.take (583 + 1), EG 6 x := cover_step h135 (slice_ok S_6_6_583)
  have h137 : ∀ x ∈ ords6.take (584 + 2), EG 6 x := cover_step h136 (slice_ok S_6_6_584)
  have h138 : ∀ x ∈ ords6.take (586 + 62), EG 6 x := cover_step h137 (slice_ok S_6_6_586)
  have h139 : ∀ x ∈ ords6.take (648 + 2), EG 6 x := cover_step h138 (slice_ok S_6_6_648)
  have h140 : ∀ x ∈ ords6.take (650 + 2), EG 6 x := cover_step h139 (slice_ok S_6_6_650)
  have h141 : ∀ x ∈ ords6.take (652 + 1), EG 6 x := cover_step h140 (slice_ok S_6_6_652)
  have h142 : ∀ x ∈ ords6.take (653 + 67), EG 6 x := cover_step h141 (slice_ok S_6_6_653)
  exact cover_done h142 (by rw [ords_len_6])

theorem eg_7_1 : ∀ key ∈ allOrds 7, EG 1 key := by
  rw [ords_eq_7]
  have h0 : ∀ x ∈ ords7.take 0, EG 1 x := cover_nil _ _
  have h1 : ∀ x ∈ ords7.take (0 + 600), EG 1 x := cover_step h0 (slice_ok S_7_1_0)
  have h2 : ∀ x ∈ ords7.take (600 + 600), EG 1 x := cover_step h1 (slice_ok S_7_1_600)
  have h3 : ∀ x ∈ ords7.take (1200 + 600), EG 1 x := cover_step h2 (slice_ok S_7_1_1200)
  have h4 : ∀ x ∈ ords7.take (1800 + 600), EG 1 x := cover_step h3 (slice_ok S_7_1_1800)
  have h5 : ∀ x ∈ ords7.take (2400 + 600), EG 1 x := cover_step h4 (slice_ok S_7_1_2400)
  have h6 : ∀ x ∈ ords7.take (3000 + 600), EG 1 x := cover_step h5 (slice_ok S_7_1_3000)
  have h7 : ∀ x ∈ ords7.take (3600 + 600), EG 1 x := cover_step h6 (slice_ok S_7_1_3600)
  have h8 : ∀ x ∈ ords7.take (4200 + 600), EG 1 x := cover_step h7 (slice_ok S_7_1_4200)
  have h9 : ∀ x ∈ ords7.take (4800 + 240), EG 1 x := cover_step h8 (slice_ok S_7_1_4800)
  exact cover_done h9 (by rw [ords_len_7])

theorem eg_7_2 : ∀ key ∈ allOrds 7, EG 2 key := by
  rw [ords_eq_7]
  have h0 : ∀ x ∈ ords7.take 0, EG 2 x := cover_nil _ _
  have h1 : ∀ x ∈ ords7.take (0 + 148), EG 2 x := cover_step h0 (slice_ok S_7_2_0)
  have h2 : ∀ x ∈ ords7.take (148 + 83), EG 2 x := cover_step h1 (slice_ok S_7_2_148)
  have h3 : ∀ x ∈ ords7.take (231 + 75), EG 2 x := cover_step h2 (slice_ok S_7_2_231)
  have h4 : ∀ x ∈ ords7.take (306 + 101), EG 2 x := cover_step h3 (slice_ok S_7_2_306)
  have h5 : ∀ x ∈ ords7.take (407 + 69), EG 2 x := cover_step h4 (slice_ok S_7_2_407)
  have h6 : ∀ x ∈ ords7.take (476 + 66), EG 2 x := cover_step h5 (slice_ok S_7_2_476)
  have h7 : ∀ x ∈ ords7.take (542 + 66), EG 2 x := cover_step h6 (slice_ok S_7_2_542)
  have h8 : ∀ x ∈ ords7.take (608 + 79), EG 2 x := cover_step h7 (slice_ok S_7_2_608)
  have h9 : ∀ x ∈ ords7.take (687 + 80), EG 2 x := cover_step h8 (slice_ok S_7_2_687)
  have h10 : ∀ x ∈ ords7.take (767 + 78), EG 2 x := cover_step h9 (slice_ok S_7_2_767)
  have h11 : ∀ x ∈ ords7.take (845 + 66), EG 2 x := cover_step h10 (slice_ok S_7_2_845)
  have h12 : ∀ x ∈ ords7.take (911 + 66), EG 2 x := cover_step h11 (slice_ok S_7_2_911)
  have h13 : ∀ x ∈ ords7.take (977 + 71), EG 2 x := cover_step h12 (slice_ok S_7_2_977)
  have h14 : ∀ x ∈ ords7.take (1048 + 66), EG 2 x := cover_step h13 (slice_ok S_7_2_1048)
  have h15 : ∀ x ∈ ords7.take (1114 + 66), EG 2 x := cover_step h14 (slice_ok S_7_2_1114)
  have h16 : ∀ x ∈ ords7.take (1180 + 70), EG 2 x := cover_step h15 (slice_ok S_7_2_1180)
  have h17 : ∀ x ∈ ords7.take (1250 + 67), EG 2 x := cover_step h16 (slice_ok S_7_2_1250)
  have h18 : ∀ x ∈ ords7.take (1317 + 66), EG 2 x := cover_step h17 (slice_ok S_7_2_1317)
  have h19 : ∀ x ∈ ords7.take (1383 + 66), EG 2 x := cover_step h18 (slice_ok S_7_2_1383)
  have h20 : ∀ x ∈ ords7.take (1449 + 69), EG 2 x := cover_step h19 (slice_ok S_7_2_1449)
  have h21 : ∀ x ∈ ords7.take (1518 + 75), EG 2 x := cover_step h20 (slice_ok S_7_2_1518)
  have h22 : ∀ x ∈ ords7.take (1593 + 69), EG 2 x := cover_step h21 (slice_ok S_7_2_1593)
  have h23 : ∀ x ∈ ords7.take (1662 + 78), EG 2 x := cover_step h22 (slice_ok S_7_2_1662)
  have h24 : ∀ x ∈ ords7.take (1740 + 66), EG 2 x := cover_step h23 (slice_ok S_7_2_1740)
  have h25 : ∀ x ∈ ords7.take (1806 + 72), EG 2 x := cover_step h24 (slice_ok S_7_2_1806)
  have h26 : ∀ x ∈ ords7.take (1878 + 88), EG 2 x := cover_step h25 (slice_ok S_7_2_1878)
  have h27 : ∀ x ∈ ords7.take (1966 + 70), EG 2 x := cover_step h26 (slice_ok S_7_2_1966)
  have h28 : ∀ x ∈ ords7.take (2036 + 75), EG 2 x := cover_step h27 (slice_ok S_7_2_2036)
  have h29 : ∀ x ∈ ords7.take (2111 + 71), EG 2 x := cover_step h28 (slice_ok S_7_2_2111)
  have h30 : ∀ x ∈ ords7.take (2182 + 66), EG 2 x := cover_step h29 (slice_ok S_7_2_2182)
  have h31 : ∀ x ∈ ords7.take (2248 + 68), EG 2 x := cover_step h30 (slice_ok S_7_2_2248)
  have h32 : ∀ x ∈ ords7.take (2316 + 88), EG 2 x := cover_step h31 (slice_ok S_7_2_2316)
  have h33 : ∀ x ∈ ords7.take (2404 + 117), EG 2 x := cover_step h32 (slice_ok S_7_2_2404)
  have h34 : ∀ x ∈ ords7.take (2521 + 77), EG 2 x := cover_step h33 (slice_ok S_7_2_2521)
  have h35 : ∀ x ∈ ords7.take (2598 + 75), EG 2 x := cover_step h34 (slice_ok S_7_2_2598)
  have h36 : ∀ x ∈ ords7.take (2673 + 81), EG 2 x := cover_step h35 (slice_ok S_7_2_2673)
  have h37 : ∀ x ∈ ords7.take (2754 + 66), EG 2 x := cover_step h36 (slice_ok S_7_2_2754)
  have h38 : ∀ x ∈ ords7.take (2820 + 70), EG 2 x := cover_step h37 (slice_ok S_7_2_2820)
  have h39 : ∀ x ∈ ords7.take (2890 + 70), EG 2 x := cover_step h38 (slice_ok S_7_2_2890)
  have h40 : ∀ x ∈ ords7.take (2960 + 72), EG 2 x := cover_step h39 (slice_ok S_7_2_2960)
  have h41 : ∀ x ∈ ords7.take (3032 + 80), EG 2 x := cover_step h40 (slice_ok S_7_2_3032)
  have h42 : ∀ x ∈ ords7.take (3112 + 85), EG 2 x := cover_step h41 (slice_ok S_7_2_3112)
  have h43 : ∀ x ∈ ords7.take (3197 + 66), EG 2 x := cover_step h42 (slice_ok S_7_2_3197)
  have h44 : ∀ x ∈ ords7.take (3263 + 73), EG 2 x := cover_step h43 (slice_ok S_7_2_3263)
  have h45 : ∀ x ∈ ords7.take (3336 + 73), EG 2 x := cover_step h44 (slice_ok S_7_2_3336)
  have h46 : ∀ x ∈ ords7.take (3409 + 73), EG 2 x := cover_step h45 (slice_ok S_7_2_3409)
  have h47 : ∀ x ∈ ords7.take (3482 + 69), EG 2 x := cover_step h46 (slice_ok S_7_2_3482)
  have h48 : ∀ x ∈ ords7.take (3551 + 68), EG 2 x := cover_step h47 (slice_ok S_7_2_3551)
  have h49 : ∀ x ∈ ords7.take (3619 + 66), EG 2 x := cover_step h48 (slice_ok S_7_2_3619)
  have h50 : ∀ x ∈ ords7.take (3685 + 66), EG 2 x := cover_step h49 (slice_ok S_7_2_3685)
  have h51 : ∀ x ∈ ords7.take (3751 + 71), EG 2 x := cover_step h50 (slice_ok S_7_2_3751)
  have h52 : ∀ x ∈ ords7.take (3822 + 66), EG 2 x := cover_step h51 (slice_ok S_7_2_3822)
  have h53 : ∀ x ∈ ords7.take (3888 + 66), EG 2 x := cover_step h52 (slice_ok S_7_2_3888)
  have h54 : ∀ x ∈ ords7.take (3954 + 71), EG 2 x := cover_step h53 (slice_ok S_7_2_3954)
  have h55 : ∀ x ∈ ords7.take (4025 + 66), EG 2 x := cover_step h54 (slice_ok S_7_2_4025)
  have h56 : ∀ x ∈ ords7.take (4091 + 66), EG 2 x := cover_step h55 (slice_ok S_7_2_4091)
  have h57 : ∀ x ∈ ords7.take (4157 + 74), EG 2 x := cover_step h56 (slice_ok S_7_2_4157)
  have h58 : ∀ x ∈ ords7.take (4231 + 73), EG 2 x := cover_step h57 (slice_ok S_7_2_4231)
  have h59 : ∀ x ∈ ords7.take (4304 + 83), EG 2 x := cover_step h58 (slice_ok S_7_2_4304)
  have h60 : ∀ x ∈ ords7.take (4387 + 72), EG 2 x := cover_step h59 (slice_ok S_7_2_4387)
  have h61 : ∀ x ∈ ords7.take (4459 + 66), EG 2 x := cover_step h60 (slice_ok S_7_2_4459)
  have h62 : ∀ x ∈ ords7.take (4525 + 66), EG 2 x := cover_step h61 (slice_ok S_7_2_4525)
  have h63 : ∀ x ∈ ords7.take (4591 + 76), EG 2 x := cover_step h62 (slice_ok S_7_2_4591)
  have h64 : ∀ x ∈ ords7.take (4667 + 97), EG 2 x := cover_step h63 (slice_ok S_7_2_4667)
  have h65 : ∀ x ∈ ords7.take (4764 + 80), EG 2 x := cover_step h64 (slice_ok S_7_2_4764)
  have h66 : ∀ x ∈ ords7.take (4844 + 92), EG 2 x := cover_step h65 (slice_ok S_7_2_4844)
  have h67 : ∀ x ∈ ords7.take (4936 + 104), EG 2 x := cover_step h66 (slice_ok S_7_2_4936)
  exact cover_done h67 (by rw [ords_len_7])

theorem eg_7_3 : ∀ key ∈ allOrds 7, EG 3 key := by
  rw [ords_eq_7]
  have h0 : ∀ x ∈ ords7.take 0, EG 3 x := cover_nil _ _
  have h1 : ∀ x ∈ ords7.take (0 + 80), EG 3 x := cover_step h0 (slice_ok S_7_3_0)
  have h2 : ∀ x ∈ ords7.take (80 + 50), EG 3 x := cover_step h1 (slice_ok S_7_3_80)
  have h3 : ∀ x ∈ ords7.take (130 + 18), EG 3 x := cover_step h2 (slice_ok S_7_3_130)
  have h4 : ∀ x ∈ ords7.take (148 + 17), EG 3 x := cover_step h3 (slice_ok S_7_3_148)
  have h5 : ∀ x ∈ ords7.take (165 + 24), EG 3 x := cover_step h4 (slice_ok S_7_3_165)
  have h6 : ∀ x ∈ ords7.take (189 + 22), EG 3 x := cover_step h5 (slice_ok S_7_3_189)
  have h7 : ∀ x ∈ ords7.take (211 + 22), EG 3 x := cover_step h6 (slice_ok S_7_3_211)
  have h8 : ∀ x ∈ ords7.take (233 + 24), EG 3 x := cover_step h7 (slice_ok S_7_3_233)
  have h9 : ∀ x ∈ ords7.take (257 + 22), EG 3 x := cover_step h8 (slice_ok S_7_3_257)
  have h10 : ∀ x ∈ ords7.take (279 + 24), EG 3 x := cover_step h9 (slice_ok S_7_3_279)
  have h11 : ∀ x ∈ ords7.take (303 + 46), EG 3 x := cover_step h10 (slice_ok S_7_3_303)
  have h12 : ∀ x ∈ ords7.take (349 + 19), EG 3 x := cover_step h11 (slice_ok S_7_3_349)
  have h13 : ∀ x ∈ ords7.take (368 + 22), EG 3 x := cover_step h12 (slice_ok S_7_3_368)
  have h14 : ∀ x ∈ ords7.take (390 + 25), EG 3 x := cover_step h13 (slice_ok S_7_3_390)
  have h15 : ∀ x ∈ ords7.take (415 + 22), EG 3 x := cover_step h14 (slice_ok S_7_3_415)
  have h16 : ∀ x ∈ ords7.take (437 + 18), EG 3 x := cover_step h15 (slice_ok S_7_3_437)
  have h17 : ∀ x ∈ ords7.take (455 + 20), EG 3 x := cover_step h16 (slice_ok S_7_3_455)
  have h18 : ∀ x ∈ ords7.take (475 + 21), EG 3 x := cover_step h17 (slice_ok S_7_3_475)
  have h19 : ∀ x ∈ ords7.take (496 + 21), EG 3 x := cover_step h18 (slice_ok S_7_3_496)
  have h20 : ∀ x ∈ ords7.take (517 + 19), EG 3 x := cover_step h19 (slice_ok S_7_3_517)
  have h21 : ∀ x ∈ ords7.take (536 + 16), EG 3 x := cover_step h20 (slice_ok S_7_3_536)
  have h22 : ∀ x ∈ ords7.take (552 + 38), EG 3 x := cover_step h21 (slice_ok S_7_3_552)
  have h23 : ∀ x ∈ ords7.take (590 + 41), EG 3 x := cover_step h22 (slice_ok S_7_3_590)
  have h24 : ∀ x ∈ ords7.take (631 + 23), EG 3 x := cover_step h23 (slice_ok S_7_3_631)
  have h25 : ∀ x ∈ ords7.take (654 + 21), EG 3 x := cover_step h24 (slice_ok S_7_3_654)
  have h26 : ∀ x ∈ ords7.take (675 + 22), EG 3 x := cover_step h25 (slice_ok S_7_3_675)
  have h27 : ∀ x ∈ ords7.take (697 + 25), EG 3 x := cover_step h26 (slice_ok S_7_3_697)
  have h28 : ∀ x ∈ ords7.take (722 + 24), EG 3 x := cover_step h27 (slice_ok S_7_3_722)
  have h29 : ∀ x ∈ ords7.take (746 + 23), EG 3 x := cover_step h28 (slice_ok S_7_3_746)
  have h30 : ∀ x ∈ ords7.take (769 + 20), EG 3 x := cover_step h29 (slice_ok S_7_3_769)
  have h31 : ∀ x ∈ ords7.take (789 + 20), EG 3 x := cover_step h30 (slice_ok S_7_3_789)
  have h32 : ∀ x ∈ ords7.take (809 + 40), EG 3 x := cover_step h31 (slice_ok S_7_3_809)
  have h33 : ∀ x ∈ ords7.take (849 + 25), EG 3 x := cover_step h32 (slice_ok S_7_3_849)
  have h34 : ∀ x ∈ ords7.take (874 + 24), EG 3 x := cover_step h33 (slice_ok S_7_3_874)
  have h35 : ∀ x ∈ ords7.take (898 + 25), EG 3 x := cover_step h34 (slice_ok S_7_3_898)
  have h36 : ∀ x ∈ ords7.take (923 + 24), EG 3 x := cover_step h35 (slice_ok S_7_3_923)
  have h37 : ∀ x ∈ ords7.take (947 + 22), EG 3 x := cover_step h36 (slice_ok S_7_3_947)
  have h38 : ∀ x ∈ ords7.take (969 + 20), EG 3 x := cover_step h37 (slice_ok S_7_3_969)
  have h39 : ∀ x ∈ ords7.take (989 + 21), EG 3 x := cover_step h38 (slice_ok S_7_3_989)
  have h40 : ∀ x ∈ ords7.take (1010 + 28), EG 3 x := cover_step h39 (slice_ok S_7_3_1010)
  have h41 : ∀ x ∈ ords7.take (1038 + 26), EG 3 x := cover_step h40 (slice_ok S_7_3_1038)
  have h42 : ∀ x ∈ ords7.take (1064 + 24), EG 3 x := cover_step h41 (slice_ok S_7_3_1064)
  have h43 : ∀ x ∈ ords7.take (1088 + 23), EG 3 x := cover_step h42 (slice_ok S_7_3_1088)
  have h44 : ∀ x ∈ ords7.take (1111 + 24), EG 3 x := cover_step h43 (slice_ok S_7_3_1111)
  have h45 : ∀ x ∈ ords7.take (1135 + 24), EG 3 x := cover_step h44 (slice_ok S_7_3_1135)
  have h46 : ∀ x ∈ ords7.take (1159 + 23), EG 3 x := cover_step h45 (slice_ok S_7_3_1159)
  have h47 : ∀ x ∈ ords7.take (1182 + 19), EG 3 x := cover_step h46 (slice_ok S_7_3_1182)
  have h48 : ∀ x ∈ ords7.take (1201 + 24), EG 3 x := cover_step h47 (slice_ok S_7_3_1201)
  have h49 : ∀ x ∈ ords7.take (1225 + 26), EG 3 x := cover_step h48 (slice_ok S_7_3_1225)
  have h50 : ∀ x ∈ ords7.take (1251 + 24), EG 3 x := cover_step h49 (slice_ok S_7_3_1251)
  have h51 : ∀ x ∈ ords7.take (1275 + 23), EG 3 x := cover_step h50 (slice_ok S_7_3_1275)
  have h52 : ∀ x ∈ ords7.take (1298 + 20), EG 3 x := cover_step h51 (slice_ok S_7_3_1298)
  have h53 : ∀ x ∈ ords7.take (1318 + 20), EG 3 x := cover_step h52 (slice_ok S_7_3_1318)
  have h54 : ∀ x ∈ ords7.take (1338 + 30), EG 3 x := cover_step h53 (slice_ok S_7_3_1338)
  have h55 : ∀ x ∈ ords7.take (1368 + 21), EG 3 x := cover_step h54 (slice_ok S_7_3_1368)
  have h56 : ∀ x ∈ ords7.take (1389 + 81), EG 3 x := cover_step h55 (slice_ok S_7_3_1389)
  have h57 : ∀ x ∈ ords7.take (1470 + 22), EG 3 x := cover_step h56 (slice_ok S_7_3_1470)
  have h58 : ∀ x ∈ ords7.take (1492 + 24), EG 3 x := cover_step h57 (slice_ok S_7_3_1492)
  have h59 : ∀ x ∈ ords7.take (1516 + 23), EG 3 x := cover_step h58 (slice_ok S_7_3_1516)
  have h60 : ∀ x ∈ ords7.take (1539 + 27), EG 3 x := cover_step h59 (slice_ok S_7_3_1539)
  have h61 : ∀ x ∈ ords7.take (1566 + 33), EG 3 x := cover_step h60 (slice_ok S_7_3_1566)
  have h62 : ∀ x ∈ ords7.take (1599 + 48), EG 3 x := cover_step h61 (slice_ok S_7_3_1599)
  have h63 : ∀ x ∈ ords7.take (1647 + 52), EG 3 x := cover_step h62 (slice_ok S_7_3_1647)
  have h64 : ∀ x ∈ ords7.take (1699 + 21), EG 3 x := cover_step h63 (slice_ok S_7_3_1699)
  have h65 : ∀ x ∈ ords7.take (1720 + 20), EG 3 x := cover_step h64 (slice_ok S_7_3_1720)
  have h66 : ∀ x ∈ ords7.take (1740 + 24), EG 3 x := cover_step h65 (slice_ok S_7_3_1740)
  have h67 : ∀ x ∈ ords7.take (1764 + 22), EG 3 x := cover_step h66 (slice_ok S_7_3_1764)
  have h68 : ∀ x ∈ ords7.take (1786 + 23), EG 3 x := cover_step h67 (slice_ok S_7_3_1786)
  have h69 : ∀ x ∈ ords7.take (1809 + 23), EG 3 x := cover_step h68 (slice_ok S_7_3_1809)
  have h70 : ∀ x ∈ ords7.take (1832 + 21), EG 3 x := cover_step h69 (slice_ok S_7_3_1832)
  have h71 : ∀ x ∈ ords7.take (1853 + 24), EG 3 x := cover_step h70 (slice_ok S_7_3_1853)
  have h72 : ∀ x ∈ ords7.take (1877 + 23), EG 3 x := cover_step h71 (slice_ok S_7_3_1877)
  have h73 : ∀ x ∈ ords7.take (1900 + 23), EG 3 x := cover_step h72 (slice_ok S_7_3_1900)
  have h74 : ∀ x ∈ ords7.take (1923 + 24), EG 3 x := cover_step h73 (slice_ok S_7_3_1923)
  have h75 : ∀ x ∈ ords7.take (1947 + 21), EG 3 x := cover_step h74 (slice_ok S_7_3_1947)
  have h76 : ∀ x ∈ ords7.take (1968 + 22), EG 3 x := cover_step h75 (slice_ok S_7_3_1968)
  have h77 : ∀ x ∈ ords7.take (1990 + 23), EG 3 x := cover_step h76 (slice_ok S_7_3_1990)
  have h78 : ∀ x ∈ ords7.take (2013 + 24), EG 3 x := cover_step h77 (slice_ok S_7_3_2013)
  have h79 : ∀ x ∈ ords7.take (2037 + 24), EG 3 x := cover_step h78 (slice_ok S_7_3_2037)
  have h80 : ∀ x ∈ ords7.take (2061 + 24), EG 3 x := cover_step h79 (slice_ok S_7_3_2061)
  have h81 : ∀ x ∈ ords7.take (2085 + 25), EG 3 x := cover_step h80 (slice_ok S_7_3_2085)
  have h82 : ∀ x ∈ ords7.take (2110 + 22), EG 3 x := cover_step h81 (slice_ok S_7_3_2110)
  have h83 : ∀ x ∈ ords7.take (2132 + 23), EG 3 x := cover_step h82 (slice_ok S_7_3_2132)
  have h84 : ∀ x ∈ ords7.take (2155 + 24), EG 3 x := cover_step h83 (slice_ok S_7_3_2155)
  have h85 : ∀ x ∈ ords7.take (2179 + 19), EG 3 x := cover_step h84 (slice_ok S_7_3_2179)
  have h86 : ∀ x ∈ ords7.take (2198 + 17), EG 3 x := cover_step h85 (slice_ok S_7_3_2198)
  have h87 : ∀ x ∈ ords7.take (2215 + 19), EG 3 x := cover_step h86 (slice_ok S_7_3_2215)
  have h88 : ∀ x ∈ ords7.take (2234 + 19), EG 3 x := cover_step h87 (slice_ok S_7_3_2234)
  have h89 : ∀ x ∈ ords7.take (2253 + 20), EG 3 x := cover_step h88 (slice_ok S_7_3_2253)
  have h90 : ∀ x ∈ ords7.take (2273 + 21), EG 3 x := cover_step h89 (slice_ok S_7_3_2273)
  have h91 : ∀ x ∈ ords7.take (2294 + 22), EG 3 x := cover_step h90 (slice_ok S_7_3_2294)
  have h92 : ∀ x ∈ ords7.take (2316 + 25), EG 3 x := cover_step h91 (slice_ok S_7_3_2316)
  have h93 : ∀ x ∈ ords7.take (2341 + 26), EG 3 x := cover_step h92 (slice_ok S_7_3_2341)
  have h94 : ∀ x ∈ ords7.take (2367 + 29), EG 3 x := cover_step h93 (slice_ok S_7_3_2367)
  have h95 : ∀ x ∈ ords7.take (2396 + 19), EG 3 x := cover_step h94 (slice_ok S_7_3_2396)
  have h96 : ∀ x ∈ ords7.take (2415 + 19), EG 3 x := cover_step h95 (slice_ok S_7_3_2415)
  have h97 : ∀ x ∈ ords7.take (2434 + 54), EG 3 x := cover_step h96 (slice_ok S_7_3_2434)
  have h98 : ∀ x ∈ ords7.take (2488 + 59), EG 3 x := cover_step h97 (slice_ok S_7_3_2488)
  have h99 : ∀ x ∈ ords7.take (2547 + 57), EG 3 x := cover_step h98 (slice_ok S_7_3_2547)
  have h100 : ∀ x ∈ ords7.take (2604 + 18), EG 3 x := cover_step h99 (slice_ok S_7_3_2604)
  have h101 : ∀ x ∈ ords7.take (2622 + 19), EG 3 x := cover_step h100 (slice_ok S_7_3_2622)
  have h102 : ∀ x ∈ ords7.take (2641 + 29), EG 3 x := cover_step h101 (slice_ok S_7_3_2641)
  have h103 : ∀ x ∈ ords7.take (2670 + 25), EG 3 x := cover_step h102 (slice_ok S_7_3_2670)
  have h104 : ∀ x ∈ ords7.take (2695 + 26), EG 3 x := cover_step h103 (slice_ok S_7_3_2695)
  have h105 : ∀ x ∈ ords7.take (2721 + 21), EG 3 x := cover_step h104 (slice_ok S_7_3_2721)
  have h106 : ∀ x ∈ ords7.take (2742 + 21), EG 3 x := cover_step h105 (slice_ok S_7_3_2742)
  have h107 : ∀ x ∈ ords7.take (2763 + 20), EG 3 x := cover_step h106 (slice_ok S_7_3_2763)
  have h108 : ∀ x ∈ ords7.take (2783 + 19), EG 3 x := cover_step h107 (slice_ok S_7_3_2783)
  have h109 : ∀ x ∈ ords7.take (2802 + 19), EG 3 x := cover_step h108 (slice_ok S_7_3_2802)
  have h110 : ∀ x ∈ ords7.take (2821 + 17), EG 3 x := cover_step h109 (slice_ok S_7_3_2821)
  have h111 : ∀ x ∈ ords7.take (2838 + 19), EG 3 x := cover_step h110 (slice_ok S_7_3_2838)
  have h112 : ∀ x ∈ ords7.take (2857 + 23), EG 3 x := cover_step h111 (slice_ok S_7_3_2857)
  have h113 : ∀ x ∈ ords7.take (2880 + 23), EG 3 x := cover_step h112 (slice_ok S_7_3_2880)
  have h114 : ∀ x ∈ ords7.take (2903 + 21), EG 3 x := cover_step h113 (slice_ok S_7_3_2903)
  have h115 : ∀ x ∈ ords7.take (2924 + 24), EG 3 x := cover_step h114 (slice_ok S_7_3_2924)
  have h116 : ∀ x ∈ ords7.take (2948 + 25), EG 3 x := cover_step h115 (slice_ok S_7_3_2948)
  have h117 : ∀ x ∈ ords7.take (2973 + 24), EG 3 x := cover_step h116 (slice_ok S_7_3_2973)
  have h118 : ∀ x ∈ ords7.take (2997 + 24), EG 3 x := cover_step h117 (slice_ok S_7_3_2997)
  have h119 : ∀ x ∈ ords7.take (3021 + 22), EG 3 x := cover_step h118 (slice_ok S_7_3_3021)
  have h120 : ∀ x ∈ ords7.take (3043 + 21), EG 3 x := cover_step h119 (slice_ok S_7_3_3043)
  have h121 : ∀ x ∈ ords7.take (3064 + 22), EG 3 x := cover_step h120 (slice_ok S_7_3_3064)
  have h122 : ∀ x ∈ ords7.take (3086 + 21), EG 3 x := cover_step h121 (slice_ok S_7_3_3086)
  have h123 : ∀ x ∈ ords7.take (3107 + 22), EG 3 x := cover_step h122 (slice_ok S_7_3_3107)
  have h124 : ∀ x ∈ ords7.take (3129 + 24), EG 3 x := cover_step h123 (slice_ok S_7_3_3129)
  have h125 : ∀ x ∈ ords7.take (3153 + 23), EG 3 x := cover_step h124 (slice_ok S_7_3_3153)
  have h126 : ∀ x ∈ ords7.take (3176 + 23), EG 3 x := cover_step h125 (slice_ok S_7_3_3176)
  have h127 : ∀ x ∈ ords7.take (3199 + 22), EG 3 x := cover_step h126 (slice_ok S_7_3_3199)
  have h128 : ∀ x ∈ ords7.take (3221 + 25), EG 3 x := cover_step h127 (slice_ok S_7_3_3221)
  have h129 : ∀ x ∈ ords7.take (3246 + 22), EG 3 x := cover_step h128 (slice_ok S_7_3_3246)
  have h130 : ∀ x ∈ ords7.take (3268 + 24), EG 3 x := cover_step h129 (slice_ok S_7_3_3268)
  have h131 : ∀ x ∈ ords7.take (3292 + 28), EG 3 x := cover_step h130 (slice_ok S_7_3_3292)
  have h132 : ∀ x ∈ ords7.take (3320 + 71), EG 3 x := cover_step h131 (slice_ok S_7_3_3320)
  have h133 : ∀ x ∈ ords7.take (3391 + 47), EG 3 x := cover_step h132 (slice_ok S_7_3_3391)
  have h134 : ∀ x ∈ ords7.take (3438 + 25), EG 3 x := cover_step h133 (slice_ok S_7_3_3438)
  have h135 : ∀ x ∈ ords7.take (3463 + 34), EG 3 x := cover_step h134 (slice_ok S_7_3_3463)
  have h136 : ∀ x ∈ ords7.take (3497 + 23), EG 3 x := cover_step h135 (slice_ok S_7_3_3497)
  have h137 : ∀ x ∈ ords7.take (3520 + 25), EG 3 x := cover_step h136 (slice_ok S_7_3_3520)
  have h138 : ∀ x ∈ ords7.take (3545 + 23), EG 3 x := cover_step h137 (slice_ok S_7_3_3545)
  have h139 : ∀ x ∈ ords7.take (3568 + 80), EG 3 x := cover_step h138 (slice_ok S_7_3_3568)
  have h140 : ∀ x ∈ ords7.take (3648 + 21), EG 3 x := cover_step h139 (slice_ok S_7_3_3648)
  have h141 : ∀ x ∈ ords7.take (3669 + 30), EG 3 x := cover_step h140 (slice_ok S_7_3_3669)
  have h142 : ∀ x ∈ ords7.take (3699 + 21), EG 3 x := cover_step h141 (slice_ok S_7_3_3699)
  have h143 : ∀ x ∈ ords7.take (3720 + 20), EG 3 x := cover_step h142 (slice_ok S_7_3_3720)
  have h144 : ∀ x ∈ ords7.take (3740 + 23), EG 3 x := cover_step h143 (slice_ok S_7_3_3740)
  have h145 : ∀ x ∈ ords7.take (3763 + 24), EG 3 x := cover_step h144 (slice_ok S_7_3_3763)
  have h146 : ∀ x ∈ ords7.take (3787 + 26), EG 3 x := cover_step h145 (slice_ok S_7_3_3787)
  have h147 : ∀ x ∈ ords7.take (3813 + 24), EG 3 x := cover_step h146 (slice_ok S_7_3_3813)
  have h148 : ∀ x ∈ ords7.take (3837 + 19), EG 3 x := cover_step h147 (slice_ok S_7_3_3837)
  have h149 : ∀ x ∈ ords7.take (3856 + 23), EG 3 x := cover_step h148 (slice_ok S_7_3_3856)
  have h150 : ∀ x ∈ ords7.take (3879 + 24), EG 3 x := cover_step h149 (slice_ok S_7_3_3879)
  have h151 : ∀ x ∈ ords7.take (3903 + 54), EG 3 x := cover_step h150 (slice_ok S_7_3_3903)
  have h152 : ∀ x ∈ ords7.take (3957 + 25), EG 3 x := cover_step h151 (slice_ok S_7_3_3957)
  have h153 : ∀ x ∈ ords7.take (3982 + 26), EG 3 x := cover_step h152 (slice_ok S_7_3_3982)
  have h154 : ∀ x ∈ ords7.take (4008 + 26), EG 3 x := cover_step h153 (slice_ok S_7_3_4008)
  have h155 : ∀ x ∈ ords7.take (4034 + 21), EG 3 x := cover_step h154 (slice_ok S_7_3_4034)
  have h156 : ∀ x ∈ ords7.take (4055 + 19), EG 3 x := cover_step h155 (slice_ok S_7_3_4055)
  have h157 : ∀ x ∈ ords7.take (4074 + 23), EG 3 x := cover_step h156 (slice_ok S_7_3_4074)
  have h158 : ∀ x ∈ ords7.take (4097 + 24), EG 3 x := cover_step h157 (slice_ok S_7_3_4097)
  have h159 : ∀ x ∈ ords7.take (4121 + 25), EG 3 x := cover_step h158 (slice_ok S_7_3_4121)
  have h160 : ∀ x ∈ ords7.take (4146 + 24), EG 3 x := cover_step h159 (slice_ok S_7_3_4146)
  have h161 : ∀ x ∈ ords7.take (4170 + 69), EG 3 x := cover_step h160 (slice_ok S_7_3_4170)
  have h162 : ∀ x ∈ ords7.take (4239 + 18), EG 3 x := cover_step h161 (slice_ok S_7_3_4239)
  have h163 : ∀ x ∈ ords7.take (4257 + 21), EG 3 x := cover_step h162 (slice_ok S_7_3_4257)
  have h164 : ∀ x ∈ ords7.take (4278 + 23), EG 3 x := cover_step h163 (slice_ok S_7_3_4278)
  have h165 : ∀ x ∈ ords7.take (4301 + 24), EG 3 x := cover_step h164 (slice_ok S_7_3_4301)
  have h166 : ∀ x ∈ ords7.take (4325 + 23), EG 3 x := cover_step h165 (slice_ok S_7_3_4325)
  have h167 : ∀ x ∈ ords7.take (4348 + 22), EG 3 x := cover_step h166 (slice_ok S_7_3_4348)
  have h168 : ∀ x ∈ ords7.take (4370 + 21), EG 3 x := cover_step h167 (slice_ok S_7_3_4370)
  have h169 : ∀ x ∈ ords7.take (4391 + 43), EG 3 x := cover_step h168 (slice_ok S_7_3_4391)
  have h170 : ∀ x ∈ ords7.take (4434 + 41), EG 3 x := cover_step h169 (slice_ok S_7_3_4434)
  have h171 : ∀ x ∈ ords7.take (4475 + 15), EG 3 x := cover_step h170 (slice_ok S_7_3_4475)
  have h172 : ∀ x ∈ ords7.take (4490 + 17), EG 3 x := cover_step h171 (slice_ok S_7_3_4490)
  have h173 : ∀ x ∈ ords7.take (4507 + 19), EG 3 x := cover_step h172 (slice_ok S_7_3_4507)
  have h174 : ∀ x ∈ ords7.take (4526 + 21), EG 3 x := cover_step h173 (slice_ok S_7_3_4526)
  have h175 : ∀ x ∈ ords7.take (4547 + 21), EG 3 x := cover_step h174 (slice_ok S_7_3_4547)
  have h176 : ∀ x ∈ ords7.take (4568 + 19), EG 3 x := cover_step h175 (slice_ok S_7_3_4568)
  have h177 : ∀ x ∈ ords7.take (4587 + 19), EG 3 x := cover_step h176 (slice_ok S_7_3_4587)
  have h178 : ∀ x ∈ ords7.take (4606 + 43), EG 3 x := cover_step h177 (slice_ok S_7_3_4606)
  have h179 : ∀ x ∈ ords7.take (4649 + 48), EG 3 x := cover_step h178 (slice_ok S_7_3_4649)
  have h180 : ∀ x ∈ ords7.take (4697 + 96), EG 3 x := cover_step h179 (slice_ok S_7_3_4697)
  have h181 : ∀ x ∈ ords7.take (4793 + 66), EG 3 x := cover_step h180 (slice_ok S_7_3_4793)
  have h182 : ∀ x ∈ ords7.take (4859 + 181), EG 3 x := cover_step h181 (slice_ok S_7_3_4859)
  exact cover_done h182 (by rw [ords_len_7])

theorem eg_7_4 : ∀ key ∈ allOrds 7, EG 4 key := by
  rw [ords_eq_7]
  have h0 : ∀ x ∈ ords7.take 0, EG 4 x := cover_nil _ _
  have h1 : ∀ x ∈ ords7.take (0 + 147), EG 4 x := cover_step h0 (slice_ok S_7_4_0)
  have h2 : ∀ x ∈ ords7.take (147 + 29), EG 4 x := cover_step h1 (slice_ok S_7_4_147)
  have h3 : ∀ x ∈ ords7.take (176 + 9), EG 4 x := cover_step h2 (slice_ok S_7_4_176)
  have h4 : ∀ x ∈ ords7.take (185 + 8), EG 4 x := cover_step h3 (slice_ok S_7_4_185)
  have h5 : ∀ x ∈ ords7.take (193 + 7), EG 4 x := cover_step h4 (slice_ok S_7_4_193)
  have h6 : ∀ x ∈ ords7.take (200 + 141), EG 4 x := cover_step h5 (slice_ok S_7_4_200)
  have h7 : ∀ x ∈ ords7.take (341 + 46), EG 4 x := cover_step h6 (slice_ok S_7_4_341)
  have h8 : ∀ x ∈ ords7.take (387 + 52), EG 4 x := cover_step h7 (slice_ok S_7_4_387)
  have h9 : ∀ x ∈ ords7.take (439 + 10), EG 4 x := cover_step h8 (slice_ok S_7_4_439)
  have h10 : ∀ x ∈ ords7.take (449 + 10), EG 4 x := cover_step h9 (slice_ok S_7_4_449)
  have h11 : ∀ x ∈ ords7.take (459 + 39), EG 4 x := cover_step h10 (slice_ok S_7_4_459)
  have h12 : ∀ x ∈ ords7.take (498 + 9), EG 4 x := cover_step h11 (slice_ok S_7_4_498)
  have h13 : ∀ x ∈ ords7.take (507 + 7), EG 4 x := cover_step h12 (slice_ok S_7_4_507)
  have h14 : ∀ x ∈ ords7.take (514 + 10), EG 4 x := cover_step h13 (slice_ok S_7_4_514)
  have h15 : ∀ x ∈ ords7.take (524 + 11), EG 4 x := cover_step h14 (slice_ok S_7_4_524)
  have h16 : ∀ x ∈ ords7.take (535 + 11), EG 4 x := cover_step h15 (slice_ok S_7_4_535)
  have h17 : ∀ x ∈ ords7.take (546 + 6), EG 4 x := cover_step h16 (slice_ok S_7_4_546)
  have h18 : ∀ x ∈ ords7.take (552 + 8), EG 4 x := cover_step h17 (slice_ok S_7_4_552)
  have h19 : ∀ x ∈ ords7.take (560 + 29), EG 4 x := cover_step h18 (slice_ok S_7_4_560)
  have h20 : ∀ x ∈ ords7.take (589 + 11), EG 4 x := cover_step h19 (slice_ok S_7_4_589)
  have h21 : ∀ x ∈ ords7.take (600 + 46), EG 4 x := cover_step h20 (slice_ok S_7_4_600)
  have h22 : ∀ x ∈ ords7.take (646 + 8), EG 4 x := cover_step h21 (slice_ok S_7_4_646)
  have h23 : ∀ x ∈ ords7.take (654 + 8), EG 4 x := cover_step h22 (slice_ok S_7_4_654)
  have h24 : ∀ x ∈ ords7.take (662 + 36), EG 4 x := cover_step h23 (slice_ok S_7_4_662)
  have h25 : ∀ x ∈ ords7.take (698 + 16), EG 4 x := cover_step h24 (slice_ok S_7_4_698)
  have h26 : ∀ x ∈ ords7.take (714 + 6), EG 4 x := cover_step h25 (slice_ok S_7_4_714)
  have h27 : ∀ x ∈ ords7.take (720 + 20), EG 4 x := cover_step h26 (slice_ok S_7_4_720)
  have h28 : ∀ x ∈ ords7.take (740 + 8), EG 4 x := cover_step h27 (slice_ok S_7_4_740)
  have h29 : ∀ x ∈ ords7.take (748 + 14), EG 4 x := cover_step h28 (slice_ok S_7_4_748)
  have h30 : ∀ x ∈ ords7.take (762 + 5), EG 4 x := cover_step h29 (slice_ok S_7_4_762)
  have h31 : ∀ x ∈ ords7.take (767 + 7), EG 4 x := cover_step h30 (slice_ok S_7_4_767)
  have h32 : ∀ x ∈ ords7.take (774 + 6), EG 4 x := cover_step h31 (slice_ok S_7_4_774)
  have h33 : ∀ x ∈ ords7.take (780 + 4), EG 4 x := cover_step h32 (slice_ok S_7_4_780)
  have h34 : ∀ x ∈ ords7.take (784 + 5), EG 4 x := cover_step h33 (slice_ok S_7_4_784)
  have h35 : ∀ x ∈ ords7.take (789 + 15), EG 4 x := cover_step h34 (slice_ok S_7_4_789)
  have h36 : ∀ x ∈ ords7.take (804 + 60), EG 4 x := cover_step h35 (slice_ok S_7_4_804)
  have h37 : ∀ x ∈ ords7.take (864 + 8), EG 4 x := cover_step h36 (slice_ok S_7_4_864)
  have h38 : ∀ x ∈ ords7.take (872 + 7), EG 4 x := cover_step h37 (slice_ok S_7_4_872)
  have h39 : ∀ x ∈ ords7.take (879 + 16), EG 4 x := cover_step h38 (slice_ok S_7_4_879)
  have h40 : ∀ x ∈ ords7.take (895 + 22), EG 4 x := cover_step h39 (slice_ok S_7_4_895)
  have h41 : ∀ x ∈ ords7.take (917 + 8), EG 4 x := cover_step h40 (slice_ok S_7_4_917)
  have h42 : ∀ x ∈ ords7.take (925 + 9), EG 4 x := cover_step h41 (slice_ok S_7_4_925)
  have h43 : ∀ x ∈ ords7.take (934 + 10), EG 4 x := cover_step h42 (slice_ok S_7_4_934)
  have h44 : ∀ x ∈ ords7.take (944 + 22), EG 4 x := cover_step h43 (slice_ok S_7_4_944)
  have h45 : ∀ x ∈ ords7.take (966 + 9), EG 4 x := cover_step h44 (slice_ok S_7_4_966)
  have h46 : ∀ x ∈ ords7.take (975 + 8), EG 4 x := cover_step h45 (slice_ok S_7_4_975)
  have h47 : ∀ x ∈ ords7.take (983 + 31), EG 4 x := cover_step h46 (slice_ok S_7_4_983)
  have h48 : ∀ x ∈ ords7.take (1014 + 9), EG 4 x := cover_step h47 (slice_ok S_7_4_1014)
  have h49 : ∀ x ∈ ords7.take (1023 + 54), EG 4 x := cover_step h48 (slice_ok S_7_4_1023)
  have h50 : ∀ x ∈ ords7.take (1077 + 9), EG 4 x := cover_step h49 (slice_ok S_7_4_1077)
  have h51 : ∀ x ∈ ords7.take (1086 + 36), EG 4 x := cover_step h50 (slice_ok S_7_4_1086)
  have h52 : ∀ x ∈ ords7.take (1122 + 8), EG 4 x := cover_step h51 (slice_ok S_7_4_1122)
  have h53 : ∀ x ∈ ords7.take (1130 + 10), EG 4 x := cover_step h52 (slice_ok S_7_4_1130)
  have h54 : ∀ x ∈ ords7.take (1140 + 9), EG 4 x := cover_step h53 (slice_ok S_7_4_1140)
  have h55 : ∀ x ∈ ords7.take (1149 + 16), EG 4 x := cover_step h54 (slice_ok S_7_4_1149)
  have h56 : ∀ x ∈ ords7.take (1165 + 10), EG 4 x := cover_step h55 (slice_ok S_7_4_1165)
  have h57 : ∀ x ∈ ords7.take (1175 + 8), EG 4 x := cover_step h56 (slice_ok S_7_4_1175)
  have h58 : ∀ x ∈ ords7.take (1183 + 6), EG 4 x := cover_step h57 (slice_ok S_7_4_1183)
  have h59 : ∀ x ∈ ords7.take (1189 + 9), EG 4 x := cover_step h58 (slice_ok S_7_4_1189)
  have h60 : ∀ x ∈ ords7.take (1198 + 22), EG 4 x := cover_step h59 (slice_ok S_7_4_1198)
  have h61 : ∀ x ∈ ords7.take (1220 + 8), EG 4 x := cover_step h60 (slice_ok S_7_4_1220)
  have h62 : ∀ x ∈ ords7.take (1228 + 8), EG 4 x := cover_step h61 (slice_ok S_7_4_1228)
  have h63 : ∀ x ∈ ords7.take (1236 + 16), EG 4 x := cover_step h62 (slice_ok S_7_4_1236)
  have h64 : ∀ x ∈ ords7.take (1252 + 24), EG 4 x := cover_step h63 (slice_ok S_7_4_1252)
  have h65 : ∀ x ∈ ords7.take (1276 + 11), EG 4 x := cover_step h64 (slice_ok S_7_4_1276)
  have h66 : ∀ x ∈ ords7.take (1287 + 10), EG 4 x := cover_step h65 (slice_ok S_7_4_1287)
  have h67 : ∀ x ∈ ords7.take (1297 + 24), EG 4 x := cover_step h66 (slice_ok S_7_4_1297)
  have h68 : ∀ x ∈ ords7.take (1321 + 16), EG 4 x := cover_step h67 (slice_ok S_7_4_1321)
  have h69 : ∀ x ∈ ords7.take (1337 + 147), EG 4 x := cover_step h68 (slice_ok S_7_4_1337)
  have h70 : ∀ x ∈ ords7.take (1484 + 10), EG 4 x := cover_step h69 (slice_ok S_7_4_1484)
  have h71 : ∀ x ∈ ords7.take (1494 + 10), EG 4 x := cover_step h70 (slice_ok S_7_4_1494)
  have h72 : ∀ x ∈ ords7.take (1504 + 37), EG 4 x := cover_step h71 (slice_ok S_7_4_1504)
  have h73 : ∀ x ∈ ords7.take (1541 + 156), EG 4 x := cover_step h72 (slice_ok S_7_4_1541)
  have h74 : ∀ x ∈ ords7.take (1697 + 7), EG 4 x := cover_step h73 (slice_ok S_7_4_1697)
  have h75 : ∀ x ∈ ords7.take (1704 + 10), EG 4 x := cover_step h74 (slice_ok S_7_4_1704)
  have h76 : ∀ x ∈ ords7.take (1714 + 8), EG 4 x := cover_step h75 (slice_ok S_7_4_1714)
  have h77 : ∀ x ∈ ords7.take (1722 + 10), EG 4 x := cover_step h76 (slice_ok S_7_4_1722)
  have h78 : ∀ x ∈ ords7.take (1732 + 14), EG 4 x := cover_step h77 (slice_ok S_7_4_1732)
  have h79 : ∀ x ∈ ords7.take (1746 + 8), EG 4 x := cover_step h78 (slice_ok S_7_4_1746)
  have h80 : ∀ x ∈ ords7.take (1754 + 6), EG 4 x := cover_step h79 (slice_ok S_7_4_1754)
  have h81 : ∀ x ∈ ords7.take (1760 + 8), EG 4 x := cover_step h80 (slice_ok S_7_4_1760)
  have h82 : ∀ x ∈ ords7.take (1768 + 8), EG 4 x := cover_step h81 (slice_ok S_7_4_1768)
  have h83 : ∀ x ∈ ords7.take (1776 + 8), EG 4 x := cover_step h82 (slice_ok S_7_4_1776)
  have h84 : ∀ x ∈ ords7.take (1784 + 8), EG 4 x := cover_step h83 (slice_ok S_7_4_1784)
  have h85 : ∀ x ∈ ords7.take (1792 + 8), EG 4 x := cover_step h84 (slice_ok S_7_4_1792)
  have h86 : ∀ x ∈ ords7.take (1800 + 6), EG 4 x := cover_step h85 (slice_ok S_7_4_1800)
  have h87 : ∀ x ∈ ords7.take (1806 + 8), EG 4 x := cover_step h86 (slice_ok S_7_4_1806)
  have h88 : ∀ x ∈ ords7.take (1814 + 8), EG 4 x := cover_step h87 (slice_ok S_7_4_1814)
  have h89 : ∀ x ∈ ords7.take (1822 + 8), EG 4 x := cover_step h88 (slice_ok S_7_4_1822)
  have h90 : ∀ x ∈ ords7.take (1830 + 22), EG 4 x := cover_step h89 (slice_ok S_7_4_1830)
  have h91 : ∀ x ∈ ords7.take (1852 + 7), EG 4 x := cover_step h90 (slice_ok S_7_4_1852)
  have h92 : ∀ x ∈ ords7.take (1859 + 8), EG 4 x := cover_step h91 (slice_ok S_7_4_1859)
  have h93 : ∀ x ∈ ords7.take (1867 + 8), EG 4 x := cover_step h92 (slice_ok S_7_4_1867)
  have h94 : ∀ x ∈ ords7.take (1875 + 46), EG 4 x := cover_step h93 (slice_ok S_7_4_1875)
  have h95 : ∀ x ∈ ords7.take (1921 + 8), EG 4 x := cover_step h94 (slice_ok S_7_4_1921)
  have h96 : ∀ x ∈ ords7.take (1929 + 30), EG 4 x := cover_step h95 (slice_ok S_7_4_1929)
  have h97 : ∀ x ∈ ords7.take (1959 + 8), EG 4 x := cover_step h96 (slice_ok S_7_4_1959)
  have h98 : ∀ x ∈ ords7.take (1967 + 8), EG 4 x := cover_step h97 (slice_ok S_7_4_1967)
  have h99 : ∀ x ∈ ords7.take (1975 + 7), EG 4 x := cover_step h98 (slice_ok S_7_4_1975)
  have h100 : ∀ x ∈ ords7.take (1982 + 5), EG 4 x := cover_step h99 (slice_ok S_7_4_1982)
  have h101 : ∀ x ∈ ords7.take (1987 + 7), EG 4 x := cover_step h100 (slice_ok S_7_4_1987)
  have h102 : ∀ x ∈ ords7.take (1994 + 27), EG 4 x := cover_step h101 (slice_ok S_7_4_1994)
  have h103 : ∀ x ∈ ords7.take (2021 + 6), EG 4 x := cover_step h102 (slice_ok S_7_4_2021)
  have h104 : ∀ x ∈ ords7.take (2027 + 6), EG 4 x := cover_step h103 (slice_ok S_7_4_2027)
  have h105 : ∀ x ∈ ords7.take (2033 + 9), EG 4 x := cover_step h104 (slice_ok S_7_4_2033)
  have h106 : ∀ x ∈ ords7.take (2042 + 21), EG 4 x := cover_step h105 (slice_ok S_7_4_2042)
  have h107 : ∀ x ∈ ords7.take (2063 + 7), EG 4 x := cover_step h106 (slice_ok S_7_4_2063)
  have h108 : ∀ x ∈ ords7.take (2070 + 8), EG 4 x := cover_step h107 (slice_ok S_7_4_2070)
  have h109 : ∀ x ∈ ords7.take (2078 + 51), EG 4 x := cover_step h108 (slice_ok S_7_4_2078)
  have h110 : ∀ x ∈ ords7.take (2129 + 10), EG 4 x := cover_step h109 (slice_ok S_7_4_2129)
  have h111 : ∀ x ∈ ords7.take (2139 + 37), EG 4 x := cover_step h110 (slice_ok S_7_4_2139)
  have h112 : ∀ x ∈ ords7.take (2176 + 51), EG 4 x := cover_step h111 (slice_ok S_7_4_2176)
  have h113 : ∀ x ∈ ords7.take (2227 + 7), EG 4 x := cover_step h112 (slice_ok S_7_4_2227)
  have h114 : ∀ x ∈ ords7.take (2234 + 7), EG 4 x := cover_step h113 (slice_ok S_7_4_2234)
  have h115 : ∀ x ∈ ords7.take (2241 + 30), EG 4 x := cover_step h114 (slice_ok S_7_4_2241)
  have h116 : ∀ x ∈ ords7.take (2271 + 8), EG 4 x := cover_step h115 (slice_ok S_7_4_2271)
  have h117 : ∀ x ∈ ords7.take (2279 + 7), EG 4 x := cover_step h116 (slice_ok S_7_4_2279)
  have h118 : ∀ x ∈ ords7.take (2286 + 44), EG 4 x := cover_step h117 (slice_ok S_7_4_2286)
  have h119 : ∀ x ∈ ords7.take (2330 + 7), EG 4 x := cover_step h118 (slice_ok S_7_4_2330)
  have h120 : ∀ x ∈ ords7.take (2337 + 36), EG 4 x := cover_step h119 (slice_ok S_7_4_2337)
  have h121 : ∀ x ∈ ords7.take (2373 + 6), EG 4 x := cover_step h120 (slice_ok S_7_4_2373)
  have h122 : ∀ x ∈ ords7.take (2379 + 41), EG 4 x := cover_step h121 (slice_ok S_7_4_2379)
  have h123 : ∀ x ∈ ords7.take (2420 + 203), EG 4 x := cover_step h122 (slice_ok S_7_4_2420)
  have h124 : ∀ x ∈ ords7.take (2623 + 41), EG 4 x := cover_step h123 (slice_ok S_7_4_2623)
  have h125 : ∀ x ∈ ords7.take (2664 + 34), EG 4 x := cover_step h124 (slice_ok S_7_4_2664)
  have h126 : ∀ x ∈ ords7.take (2698 + 8), EG 4 x := cover_step h125 (slice_ok S_7_4_2698)
  have h127 : ∀ x ∈ ords7.take (2706 + 8), EG 4 x := cover_step h126 (slice_ok S_7_4_2706)
  have h128 : ∀ x ∈ ords7.take (2714 + 43), EG 4 x := cover_step h127 (slice_ok S_7_4_2714)
  have h129 : ∀ x ∈ ords7.take (2757 + 8), EG 4 x := cover_step h128 (slice_ok S_7_4_2757)
  have h130 : ∀ x ∈ ords7.take (2765 + 28), EG 4 x := cover_step h129 (slice_ok S_7_4_2765)
  have h131 : ∀ x ∈ ords7.take (2793 + 8), EG 4 x := cover_step h130 (slice_ok S_7_4_2793)
  have h132 : ∀ x ∈ ords7.take (2801 + 8), EG 4 x := cover_step h131 (slice_ok S_7_4_2801)
  have h133 : ∀ x ∈ ords7.take (2809 + 8), EG 4 x := cover_step h132 (slice_ok S_7_4_2809)
  have h134 : ∀ x ∈ ords7.take (2817 + 9), EG 4 x := cover_step h133 (slice_ok S_7_4_2817)
  have h135 : ∀ x ∈ ords7.take (2826 + 38), EG 4 x := cover_step h134 (slice_ok S_7_4_2826)
  have h136 : ∀ x ∈ ords7.take (2864 + 38), EG 4 x := cover_step h135 (slice_ok S_7_4_2864)
  have h137 : ∀ x ∈ ords7.take (2902 + 38), EG 4 x := cover_step h136 (slice_ok S_7_4_2902)
  have h138 : ∀ x ∈ ords7.take (2940 + 10), EG 4 x := cover_step h137 (slice_ok S_7_4_2940)
  have h139 : ∀ x ∈ ords7.take (2950 + 8), EG 4 x := cover_step h138 (slice_ok S_7_4_2950)
  have h140 : ∀ x ∈ ords7.take (2958 + 8), EG 4 x := cover_step h139 (slice_ok S_7_4_2958)
  have h141 : ∀ x ∈ ords7.take (2966 + 5), EG 4 x := cover_step h140 (slice_ok S_7_4_2966)
  have h142 : ∀ x ∈ ords7.take (2971 + 7), EG 4 x := cover_step h141 (slice_ok S_7_4_2971)
  have h143 : ∀ x ∈ ords7.take (2978 + 9), EG 4 x := cover_step h142 (slice_ok S_7_4_2978)
  have h144 : ∀ x ∈ ords7.take (2987 + 9), EG 4 x := cover_step h143 (slice_ok S_7_4_2987)
  have h145 : ∀ x ∈ ords7.take (2996 + 9), EG 4 x := cover_step h144 (slice_ok S_7_4_2996)
  have h146 : ∀ x ∈ ords7.take (3005 + 7), EG 4 x := cover_step h145 (slice_ok S_7_4_3005)
  have h147 : ∀ x ∈ ords7.take (3012 + 6), EG 4 x := cover_step h146 (slice_ok S_7_4_3012)
  have h148 : ∀ x ∈ ords7.take (3018 + 6), EG 4 x := cover_step h147 (slice_ok S_7_4_3018)
  have h149 : ∀ x ∈ ords7.take (3024 + 8), EG 4 x := cover_step h148 (slice_ok S_7_4_3024)
  have h150 : ∀ x ∈ ords7.take (3032 + 10), EG 4 x := cover_step h149 (slice_ok S_7_4_3032)
  have h151 : ∀ x ∈ ords7.take (3042 + 8), EG 4 x := cover_step h150 (slice_ok S_7_4_3042)
  have h152 : ∀ x ∈ ords7.take (3050 + 5), EG 4 x := cover_step h151 (slice_ok S_7_4_3050)
  have h153 : ∀ x ∈ ords7.take (3055 + 5), EG 4 x := cover_step h152 (slice_ok S_7_4_3055)
  have h154 : ∀ x ∈ ords7.take (3060 + 8), EG 4 x := cover_step h153 (slice_ok S_7_4_3060)
  have h155 : ∀ x ∈ ords7.take (3068 + 7), EG 4 x := cover_step h154 (slice_ok S_7_4_3068)
  have h156 : ∀ x ∈ ords7.take (3075 + 8), EG 4 x := cover_step h155 (slice_ok S_7_4_3075)
  have h157 : ∀ x ∈ ords7.take (3083 + 29), EG 4 x := cover_step h156 (slice_ok S_7_4_3083)
  have h158 : ∀ x ∈ ords7.take (3112 + 10), EG 4 x := cover_step h157 (slice_ok S_7_4_3112)
  have h159 : ∀ x ∈ ords7.take (3122 + 32), EG 4 x := cover_step h158 (slice_ok S_7_4_3122)
  have h160 : ∀ x ∈ ords7.take (3154 + 7), EG 4 x := cover_step h159 (slice_ok S_7_4_3154)
  have h161 : ∀ x ∈ ords7.take (3161 + 6), EG 4 x := cover_step h160 (slice_ok S_7_4_3161)
  have h162 : ∀ x ∈ ords7.take (3167 + 8), EG 4 x := cover_step h161 (slice_ok S_7_4_3167)
  have h163 : ∀ x ∈ ords7.take (3175 + 8), EG 4 x := cover_step h162 (slice_ok S_7_4_3175)
  have h164 : ∀ x ∈ ords7.take (3183 + 8), EG 4 x := cover_step h163 (slice_ok S_7_4_3183)
  have h165 : ∀ x ∈ ords7.take (3191 + 7), EG 4 x := cover_step h164 (slice_ok S_7_4_3191)
  have h166 : ∀ x ∈ ords7.take (3198 + 6), EG 4 x := cover_step h165 (slice_ok S_7_4_3198)
  have h167 : ∀ x ∈ ords7.take (3204 + 5), EG 4 x := cover_step h166 (slice_ok S_7_4_3204)
  have h168 : ∀ x ∈ ords7.take (3209 + 8), EG 4 x := cover_step h167 (slice_ok S_7_4_3209)
  have h169 : ∀ x ∈ ords7.take (3217 + 8), EG 4 x := cover_step h168 (slice_ok S_7_4_3217)
  have h170 : ∀ x ∈ ords7.take (3225 + 8), EG 4 x := cover_step h169 (slice_ok S_7_4_3225)
  have h171 : ∀ x ∈ ords7.take (3233 + 6), EG 4 x := cover_step h170 (slice_ok S_7_4_3233)
  have h172 : ∀ x ∈ ords7.take (3239 + 7), EG 4 x := cover_step h171 (slice_ok S_7_4_3239)
  have h173 : ∀ x ∈ ords7.take (3246 + 9), EG 4 x := cover_step h172 (slice_ok S_7_4_3246)
  have h174 : ∀ x ∈ ords7.take (3255 + 8), EG 4 x := cover_step h173 (slice_ok S_7_4_3255)
  have h175 : ∀ x ∈ ords7.take (3263 + 8), EG 4 x := cover_step h174 (slice_ok S_7_4_3263)
  have h176 : ∀ x ∈ ords7.take (3271 + 8), EG 4 x := cover_step h175 (slice_ok S_7_4_3271)
  have h177 : ∀ x ∈ ords7.take (3279 + 6), EG 4 x := cover_step h176 (slice_ok S_7_4_3279)
  have h178 : ∀ x ∈ ords7.take (3285 + 8), EG 4 x := cover_step h177 (slice_ok S_7_4_3285)
  have h179 : ∀ x ∈ ords7.take (3293 + 14), EG 4 x := cover_step h178 (slice_ok S_7_4_3293)
  have h180 : ∀ x ∈ ords7.take (3307 + 10), EG 4 x := cover_step h179 (slice_ok S_7_4_3307)
  have h181 : ∀ x ∈ ords7.take (3317 + 8), EG 4 x := cover_step h180 (slice_ok S_7_4_3317)
  have h182 : ∀ x ∈ ords7.take (3325 + 10), EG 4 x := cover_step h181 (slice_ok S_7_4_3325)
  have h183 : ∀ x ∈ ords7.take (3335 + 7), EG 4 x := cover_step h182 (slice_ok S_7_4_3335)
  have h184 : ∀ x ∈ ords7.take (3342 + 50), EG 4 x := cover_step h183 (slice_ok S_7_4_3342)
  have h185 : ∀ x ∈ ords7.take (3392 + 7), EG 4 x := cover_step h184 (slice_ok S_7_4_3392)
  have h186 : ∀ x ∈ ords7.take (3399 + 35), EG 4 x := cover_step h185 (slice_ok S_7_4_3399)
  have h187 : ∀ x ∈ ords7.take (3434 + 9), EG 4 x := cover_step h186 (slice_ok S_7_4_3434)
  have h188 : ∀ x ∈ ords7.take (3443 + 16), EG 4 x := cover_step h187 (slice_ok S_7_4_3443)
  have h189 : ∀ x ∈ ords7.take (3459 + 14), EG 4 x := cover_step h188 (slice_ok S_7_4_3459)
  have h190 : ∀ x ∈ ords7.take (3473 + 7), EG 4 x := cover_step h189 (slice_ok S_7_4_3473)
  have h191 : ∀ x ∈ ords7.take (3480 + 15), EG 4 x := cover_step h190 (slice_ok S_7_4_3480)
  have h192 : ∀ x ∈ ords7.take (3495 + 8), EG 4 x := cover_step h191 (slice_ok S_7_4_3495)
  have h193 : ∀ x ∈ ords7.take (3503 + 6), EG 4 x := cover_step h192 (slice_ok S_7_4_3503)
  have h194 : ∀ x ∈ ords7.take (3509 + 29), EG 4 x := cover_step h193 (slice_ok S_7_4_3509)
  have h195 : ∀ x ∈ ords7.take (3538 + 9), EG 4 x := cover_step h194 (slice_ok S_7_4_3538)
  have h196 : ∀ x ∈ ords7.take (3547 + 10), EG 4 x := cover_step h195 (slice_ok S_7_4_3547)
  have h197 : ∀ x ∈ ords7.take (3557 + 43), EG 4 x := cover_step h196 (slice_ok S_7_4_3557)
  have h198 : ∀ x ∈ ords7.take (3600 + 10), EG 4 x := cover_step h197 (slice_ok S_7_4_3600)
  have h199 : ∀ x ∈ ords7.take (3610 + 37), EG 4 x := cover_step h198 (slice_ok S_7_4_3610)
  have h200 : ∀ x ∈ ords7.take (3647 + 10), EG 4 x := cover_step h199 (slice_ok S_7_4_3647)
  have h201 : ∀ x ∈ ords7.take (3657 + 17), EG 4 x := cover_step h200 (slice_ok S_7_4_3657)
  have h202 : ∀ x ∈ ords7.take (3674 + 15), EG 4 x := cover_step h201 (slice_ok S_7_4_3674)
  have h203 : ∀ x ∈ ords7.take (3689 + 10), EG 4 x := cover_step h202 (slice_ok S_7_4_3689)
  have h204 : ∀ x ∈ ords7.take (3699 + 14), EG 4 x := cover_step h203 (slice_ok S_7_4_3699)
  have h205 : ∀ x ∈ ords7.take (3713 + 8), EG 4 x := cover_step h204 (slice_ok S_7_4_3713)
  have h206 : ∀ x ∈ ords7.take (3721 + 23), EG 4 x := cover_step h205 (slice_ok S_7_4_3721)
  have h207 : ∀ x ∈ ords7.take (3744 + 11), EG 4 x := cover_step h206 (slice_ok S_7_4_3744)
  have h208 : ∀ x ∈ ords7.take (3755 + 11), EG 4 x := cover_step h207 (slice_ok S_7_4_3755)
  have h209 : ∀ x ∈ ords7.take (3766 + 17), EG 4 x := cover_step h208 (slice_ok S_7_4_3766)
  have h210 : ∀ x ∈ ords7.take (3783 + 8), EG 4 x := cover_step h209 (slice_ok S_7_4_3783)
  have h211 : ∀ x ∈ ords7.take (3791 + 8), EG 4 x := cover_step h210 (slice_ok S_7_4_3791)
  have h212 : ∀ x ∈ ords7.take (3799 + 9), EG 4 x := cover_step h211 (slice_ok S_7_4_3799)
  have h213 : ∀ x ∈ ords7.take (3808 + 7), EG 4 x := cover_step h212 (slice_ok S_7_4_3808)
  have h214 : ∀ x ∈ ords7.take (3815 + 8), EG 4 x := cover_step h213 (slice_ok S_7_4_3815)
  have h215 : ∀ x ∈ ords7.take (3823 + 12), EG 4 x := cover_step h214 (slice_ok S_7_4_3823)
  have h216 : ∀ x ∈ ords7.take (3835 + 8), EG 4 x := cover_step h215 (slice_ok S_7_4_3835)
  have h217 : ∀ x ∈ ords7.take (3843 + 8), EG 4 x := cover_step h216 (slice_ok S_7_4_3843)
  have h218 : ∀ x ∈ ords7.take (3851 + 6), EG 4 x := cover_step h217 (slice_ok S_7_4_3851)
  have h219 : ∀ x ∈ ords7.take (3857 + 8), EG 4 x := cover_step h218 (slice_ok S_7_4_3857)
  have h220 : ∀ x ∈ ords7.take (3865 + 10), EG 4 x := cover_step h219 (slice_ok S_7_4_3865)
  have h221 : ∀ x ∈ ords7.take (3875 + 9), EG 4 x := cover_step h220 (slice_ok S_7_4_3875)
  have h222 : ∀ x ∈ ords7.take (3884 + 10), EG 4 x := cover_step h221 (slice_ok S_7_4_3884)
  have h223 : ∀ x ∈ ords7.take (3894 + 9), EG 4 x := cover_step h222 (slice_ok S_7_4_3894)
  have h224 : ∀ x ∈ ords7.take (3903 + 9), EG 4 x := cover_step h223 (slice_ok S_7_4_3903)
  have h225 : ∀ x ∈ ords7.take (3912 + 37), EG 4 x := cover_step h224 (slice_ok S_7_4_3912)
  have h226 : ∀ x ∈ ords7.take (3949 + 9), EG 4 x := cover_step h225 (slice_ok S_7_4_3949)
  have h227 : ∀ x ∈ ords7.take (3958 + 10), EG 4 x := cover_step h226 (slice_ok S_7_4_3958)
  have h228 : ∀ x ∈ ords7.take (3968 + 29), EG 4 x := cover_step h227 (slice_ok S_7_4_3968)
  have h229 : ∀ x ∈ ords7.take (3997 + 7), EG 4 x := cover_step h228 (slice_ok S_7_4_3997)
  have h230 : ∀ x ∈ ords7.take (4004 + 7), EG 4 x := cover_step h229 (slice_ok S_7_4_4004)
  have h231 : ∀ x ∈ ords7.take (4011 + 10), EG 4 x := cover_step h230 (slice_ok S_7_4_4011)
  have h232 : ∀ x ∈ ords7.take (4021 + 10), EG 4 x := cover_step h231 (slice_ok S_7_4_4021)
  have h233 : ∀ x ∈ ords7.take (4031 + 9), EG 4 x := cover_step h232 (slice_ok S_7_4_4031)
  have h234 : ∀ x ∈ ords7.take (4040 + 8), EG 4 x := cover_step h233 (slice_ok S_7_4_4040)
  have h235 : ∀ x ∈ ords7.take (4048 + 7), EG 4 x := cover_step h234 (slice_ok S_7_4_4048)
  have h236 : ∀ x ∈ ords7.take (4055 + 8), EG 4 x := cover_step h235 (slice_ok S_7_4_4055)
  have h237 : ∀ x ∈ ords7.take (4063 + 8), EG 4 x := cover_step h236 (slice_ok S_7_4_4063)
  have h238 : ∀ x ∈ ords7.take (4071 + 8), EG 4 x := cover_step h237 (slice_ok S_7_4_4071)
  have h239 : ∀ x ∈ ords7.take (4079 + 8), EG 4 x := cover_step h238 (slice_ok S_7_4_4079)
  have h240 : ∀ x ∈ ords7.take (4087 + 10), EG 4 x := cover_step h239 (slice_ok S_7_4_4087)
  have h241 : ∀ x ∈ ords7.take (4097 + 9), EG 4 x := cover_step h240 (slice_ok S_7_4_4097)
  have h242 : ∀ x ∈ ords7.take (4106 + 10), EG 4 x := cover_step h241 (slice_ok S_7_4_4106)
  have h243 : ∀ x ∈ ords7.take (4116 + 8), EG 4 x := cover_step h242 (slice_ok S_7_4_4116)
  have h244 : ∀ x ∈ ords7.take (4124 + 22), EG 4 x := cover_step h243 (slice_ok S_7_4_4124)
  have h245 : ∀ x ∈ ords7.take (4146 + 16), EG 4 x := cover_step h244 (slice_ok S_7_4_4146)
  have h246 : ∀ x ∈ ords7.take (4162 + 7), EG 4 x := cover_step h245 (slice_ok S_7_4_4162)
  have h247 : ∀ x ∈ ords7.take (4169 + 9), EG 4 x := cover_step h246 (slice_ok S_7_4_4169)
  have h248 : ∀ x ∈ ords7.take (4178 + 59), EG 4 x := cover_step h247 (slice_ok S_7_4_4178)
  have h249 : ∀ x ∈ ords7.take (4237 + 14), EG 4 x := cover_step h248 (slice_ok S_7_4_4237)
  have h250 : ∀ x ∈ ords7.take (4251 + 5), EG 4 x := cover_step h249 (slice_ok S_7_4_4251)
  have h251 : ∀ x ∈ ords7.take (4256 + 4), EG 4 x := cover_step h250 (slice_ok S_7_4_4256)
  have h252 : ∀ x ∈ ords7.take (4260 + 7), EG 4 x := cover_step h251 (slice_ok S_7_4_4260)
  have h253 : ∀ x ∈ ords7.take (4267 + 7), EG 4 x := cover_step h252 (slice_ok S_7_4_4267)
  have h254 : ∀ x ∈ ords7.take (4274 + 5), EG 4 x := cover_step h253 (slice_ok S_7_4_4274)
  have h255 : ∀ x ∈ ords7.take (4279 + 14), EG 4 x := cover_step h254 (slice_ok S_7_4_4279)
  have h256 : ∀ x ∈ ords7.take (4293 + 8), EG 4 x := cover_step h255 (slice_ok S_7_4_4293)
  have h257 : ∀ x ∈ ords7.take (4301 + 19), EG 4 x := cover_step h256 (slice_ok S_7_4_4301)
  have h258 : ∀ x ∈ ords7.take (4320 + 13), EG 4 x := cover_step h257 (slice_ok S_7_4_4320)
  have h259 : ∀ x ∈ ords7.take (4333 + 10), EG 4 x := cover_step h258 (slice_ok S_7_4_4333)
  have h260 : ∀ x ∈ ords7.take (4343 + 36), EG 4 x := cover_step h259 (slice_ok S_7_4_4343)
  have h261 : ∀ x ∈ ords7.take (4379 + 8), EG 4 x := cover_step h260 (slice_ok S_7_4_4379)
  have h262 : ∀ x ∈ ords7.take (4387 + 44), EG 4 x := cover_step h261 (slice_ok S_7_4_4387)
  have h263 : ∀ x ∈ ords7.take (4431 + 11), EG 4 x := cover_step h262 (slice_ok S_7_4_4431)
  have h264 : ∀ x ∈ ords7.take (4442 + 31), EG 4 x := cover_step h263 (slice_ok S_7_4_4442)
  have h265 : ∀ x ∈ ords7.take (4473 + 8), EG 4 x := cover_step h264 (slice_ok S_7_4_4473)
  have h266 : ∀ x ∈ ords7.take (4481 + 7), EG 4 x := cover_step h265 (slice_ok S_7_4_4481)
  have h267 : ∀ x ∈ ords7.take (4488 + 8), EG 4 x := cover_step h266 (slice_ok S_7_4_4488)
  have h268 : ∀ x ∈ ords7.take (4496 + 17), EG 4 x := cover_step h267 (slice_ok S_7_4_4496)
  have h269 : ∀ x ∈ ords7.take (4513 + 16), EG 4 x := cover_step h268 (slice_ok S_7_4_4513)
  have h270 : ∀ x ∈ ords7.take (4529 + 8), EG 4 x := cover_step h269 (slice_ok S_7_4_4529)
  have h271 : ∀ x ∈ ords7.take (4537 + 16), EG 4 x := cover_step h270 (slice_ok S_7_4_4537)
  have h272 : ∀ x ∈ ords7.take (4553 + 32), EG 4 x := cover_step h271 (slice_ok S_7_4_4553)
  have h273 : ∀ x ∈ ords7.take (4585 + 9), EG 4 x := cover_step h272 (slice_ok S_7_4_4585)
  have h274 : ∀ x ∈ ords7.take (4594 + 10), EG 4 x := cover_step h273 (slice_ok S_7_4_4594)
  have h275 : ∀ x ∈ ords7.take (4604 + 55), EG 4 x := cover_step h274 (slice_ok S_7_4_4604)
  have h276 : ∀ x ∈ ords7.take (4659 + 44), EG 4 x := cover_step h275 (slice_ok S_7_4_4659)
  have h277 : ∀ x ∈ ords7.take (4703 + 140), EG 4 x := cover_step h276 (slice_ok S_7_4_4703)
  have h278 : ∀ x ∈ ords7.take (4843 + 8), EG 4 x := cover_step h277 (slice_ok S_7_4_4843)
  have h279 : ∀ x ∈ ords7.take (4851 + 9), EG 4 x := cover_step h278 (slice_ok S_7_4_4851)
  have h280 : ∀ x ∈ ords7.take (4860 + 28), EG 4 x := cover_step h279 (slice_ok S_7_4_4860)
  have h281 : ∀ x ∈ ords7.take (4888 + 7), EG 4 x := cover_step h280 (slice_ok S_7_4_4888)
  have h282 : ∀ x ∈ ords7.take (4895 + 145), EG 4 x := cover_step h281 (slice_ok S_7_4_4895)
  exact cover_done h282 (by rw [ords_len_7])

theorem big_7_5_1218 : ∀ x ∈ (ords7.drop 1218).take 1, EG 5 x := by
  intro x hx
  rw [B_7_5_1218_key] at hx
  rw [List.mem_singleton.1 hx]
  intro v hv H
  rw [B_7_5_1218_val] at hv
  have e : 8253 = v := by simpa using hv
  subst e
  exact good233 H

theorem eg_7_5 : ∀ key ∈ allOrds 7, EG 5 key := by
  rw [ords_eq_7]
  have h0 : ∀ x ∈ ords7.take 0, EG 5 x := cover_nil _ _
  have h1 : ∀ x ∈ ords7.take (0 + 970), EG 5 x := cover_step h0 (slice_ok S_7_5_0)
  have h2 : ∀ x ∈ ords7.take (970 + 4), EG 5 x := cover_step h1 (slice_ok S_7_5_970)
  have h3 : ∀ x ∈ ords7.take (974 + 4), EG 5 x := cover_step h2 (slice_ok S_7_5_974)
  have h4 : ∀ x ∈ ords7.take (978 + 3), EG 5 x := cover_step h3 (slice_ok S_7_5_978)
  have h5 : ∀ x ∈ ords7.take (981 + 3), EG 5 x := cover_step h4 (slice_ok S_7_5_981)
  have h6 : ∀ x ∈ ords7.take (984 + 24), EG 5 x := cover_step h5 (slice_ok S_7_5_984)
  have h7 : ∀ x ∈ ords7.take (1008 + 1), EG 5 x := cover_step h6 (slice_ok S_7_5_1008)
  have h8 : ∀ x ∈ ords7.take (1009 + 2), EG 5 x := cover_step h7 (slice_ok S_7_5_1009)
  have h9 : ∀ x ∈ ords7.take (1011 + 3), EG 5 x := cover_step h8 (slice_ok S_7_5_1011)
  have h10 : ∀ x ∈ ords7.take (1014 + 2), EG 5 x := cover_step h9 (slice_ok S_7_5_1014)
  have h11 : ∀ x ∈ ords7.take (1016 + 3), EG 5 x := cover_step h10 (slice_ok S_7_5_1016)
  have h12 : ∀ x ∈ ords7.take (1019 + 3), EG 5 x := cover_step h11 (slice_ok S_7_5_1019)
  have h13 : ∀ x ∈ ords7.take (1022 + 1), EG 5 x := cover_step h12 (slice_ok S_7_5_1022)
  have h14 : ∀ x ∈ ords7.take (1023 + 1), EG 5 x := cover_step h13 (slice_ok S_7_5_1023)
  have h15 : ∀ x ∈ ords7.take (1024 + 2), EG 5 x := cover_step h14 (slice_ok S_7_5_1024)
  have h16 : ∀ x ∈ ords7.take (1026 + 150), EG 5 x := cover_step h15 (slice_ok S_7_5_1026)
  have h17 : ∀ x ∈ ords7.take (1176 + 3), EG 5 x := cover_step h16 (slice_ok S_7_5_1176)
  have h18 : ∀ x ∈ ords7.take (1179 + 3), EG 5 x := cover_step h17 (slice_ok S_7_5_1179)
  have h19 : ∀ x ∈ ords7.take (1182 + 2), EG 5 x := cover_step h18 (slice_ok S_7_5_1182)
  have h20 : ∀ x ∈ ords7.take (1184 + 3), EG 5 x := cover_step h19 (slice_ok S_7_5_1184)
  have h21 : ∀ x ∈ ords7.take (1187 + 5), EG 5 x := cover_step h20 (slice_ok S_7_5_1187)
  have h22 : ∀ x ∈ ords7.take (1192 + 26), EG 5 x := cover_step h21 (slice_ok S_7_5_1192)
  have h23 : ∀ x ∈ ords7.take (1218 + 1), EG 5 x := cover_step h22 big_7_5_1218
  have h24 : ∀ x ∈ ords7.take (1219 + 1), EG 5 x := cover_step h23 (slice_ok S_7_5_1219)
  have h25 : ∀ x ∈ ords7.take (1220 + 2), EG 5 x := cover_step h24 (slice_ok S_7_5_1220)
  have h26 : ∀ x ∈ ords7.take (1222 + 2), EG 5 x := cover_step h25 (slice_ok S_7_5_1222)
  have h27 : ∀ x ∈ ords7.take (1224 + 1), EG 5 x := cover_step h26 (slice_ok S_7_5_1224)
  have h28 : ∀ x ∈ ords7.take (1225 + 1), EG 5 x := cover_step h27 (slice_ok S_7_5_1225)
  have h29 : ∀ x ∈ ords7.take (1226 + 1), EG 5 x := cover_step h28 (slice_ok S_7_5_1226)
  have h30 : ∀ x ∈ ords7.take (1227 + 2), EG 5 x := cover_step h29 (slice_ok S_7_5_1227)
  have h31 : ∀ x ∈ ords7.take (1229 + 3), EG 5 x := cover_step h30 (slice_ok S_7_5_1229)
  have h32 : ∀ x ∈ ords7.take (1232 + 2), EG 5 x := cover_step h31 (slice_ok S_7_5_1232)
  have h33 : ∀ x ∈ ords7.take (1234 + 4), EG 5 x := cover_step h32 (slice_ok S_7_5_1234)
  have h34 : ∀ x ∈ ords7.take (1238 + 529), EG 5 x := cover_step h33 (slice_ok S_7_5_1238)
  have h35 : ∀ x ∈ ords7.take (1767 + 2), EG 5 x := cover_step h34 (slice_ok S_7_5_1767)
  have h36 : ∀ x ∈ ords7.take (1769 + 1), EG 5 x := cover_step h35 (slice_ok S_7_5_1769)
  have h37 : ∀ x ∈ ords7.take (1770 + 2), EG 5 x := cover_step h36 (slice_ok S_7_5_1770)
  have h38 : ∀ x ∈ ords7.take (1772 + 2), EG 5 x := cover_step h37 (slice_ok S_7_5_1772)
  have h39 : ∀ x ∈ ords7.take (1774 + 2), EG 5 x := cover_step h38 (slice_ok S_7_5_1774)
  have h40 : ∀ x ∈ ords7.take (1776 + 3), EG 5 x := cover_step h39 (slice_ok S_7_5_1776)
  have h41 : ∀ x ∈ ords7.take (1779 + 3), EG 5 x := cover_step h40 (slice_ok S_7_5_1779)
  have h42 : ∀ x ∈ ords7.take (1782 + 2), EG 5 x := cover_step h41 (slice_ok S_7_5_1782)
  have h43 : ∀ x ∈ ords7.take (1784 + 24), EG 5 x := cover_step h42 (slice_ok S_7_5_1784)
  have h44 : ∀ x ∈ ords7.take (1808 + 3), EG 5 x := cover_step h43 (slice_ok S_7_5_1808)
  have h45 : ∀ x ∈ ords7.take (1811 + 2), EG 5 x := cover_step h44 (slice_ok S_7_5_1811)
  have h46 : ∀ x ∈ ords7.take (1813 + 4), EG 5 x := cover_step h45 (slice_ok S_7_5_1813)
  have h47 : ∀ x ∈ ords7.take (1817 + 3), EG 5 x := cover_step h46 (slice_ok S_7_5_1817)
  have h48 : ∀ x ∈ ords7.take (1820 + 3), EG 5 x := cover_step h47 (slice_ok S_7_5_1820)
  have h49 : ∀ x ∈ ords7.take (1823 + 3), EG 5 x := cover_step h48 (slice_ok S_7_5_1823)
  have h50 : ∀ x ∈ ords7.take (1826 + 3), EG 5 x := cover_step h49 (slice_ok S_7_5_1826)
  have h51 : ∀ x ∈ ords7.take (1829 + 3), EG 5 x := cover_step h50 (slice_ok S_7_5_1829)
  have h52 : ∀ x ∈ ords7.take (1832 + 24), EG 5 x := cover_step h51 (slice_ok S_7_5_1832)
  have h53 : ∀ x ∈ ords7.take (1856 + 2), EG 5 x := cover_step h52 (slice_ok S_7_5_1856)
  have h54 : ∀ x ∈ ords7.take (1858 + 4), EG 5 x := cover_step h53 (slice_ok S_7_5_1858)
  have h55 : ∀ x ∈ ords7.take (1862 + 1), EG 5 x := cover_step h54 (slice_ok S_7_5_1862)
  have h56 : ∀ x ∈ ords7.take (1863 + 2), EG 5 x := cover_step h55 (slice_ok S_7_5_1863)
  have h57 : ∀ x ∈ ords7.take (1865 + 3), EG 5 x := cover_step h56 (slice_ok S_7_5_1865)
  have h58 : ∀ x ∈ ords7.take (1868 + 108), EG 5 x := cover_step h57 (slice_ok S_7_5_1868)
  have h59 : ∀ x ∈ ords7.take (1976 + 2), EG 5 x := cover_step h58 (slice_ok S_7_5_1976)
  have h60 : ∀ x ∈ ords7.take (1978 + 1), EG 5 x := cover_step h59 (slice_ok S_7_5_1978)
  have h61 : ∀ x ∈ ords7.take (1979 + 2), EG 5 x := cover_step h60 (slice_ok S_7_5_1979)
  have h62 : ∀ x ∈ ords7.take (1981 + 2), EG 5 x := cover_step h61 (slice_ok S_7_5_1981)
  have h63 : ∀ x ∈ ords7.take (1983 + 2), EG 5 x := cover_step h62 (slice_ok S_7_5_1983)
  have h64 : ∀ x ∈ ords7.take (1985 + 3), EG 5 x := cover_step h63 (slice_ok S_7_5_1985)
  have h65 : ∀ x ∈ ords7.take (1988 + 3), EG 5 x := cover_step h64 (slice_ok S_7_5_1988)
  have h66 : ∀ x ∈ ords7.take (1991 + 3), EG 5 x := cover_step h65 (slice_ok S_7_5_1991)
  have h67 : ∀ x ∈ ords7.take (1994 + 24), EG 5 x := cover_step h66 (slice_ok S_7_5_1994)
  have h68 : ∀ x ∈ ords7.take (2018 + 3), EG 5 x := cover_step h67 (slice_ok S_7_5_2018)
  have h69 : ∀ x ∈ ords7.take (2021 + 2), EG 5 x := cover_step h68 (slice_ok S_7_5_2021)
  have h70 : ∀ x ∈ ords7.take (2023 + 3), EG 5 x := cover_step h69 (slice_ok S_7_5_2023)
  have h71 : ∀ x ∈ ords7.take (2026 + 4), EG 5 x := cover_step h70 (slice_ok S_7_5_2026)
  have h72 : ∀ x ∈ ords7.take (2030 + 4), EG 5 x := cover_step h71 (slice_ok S_7_5_2030)
  have h73 : ∀ x ∈ ords7.take (2034 + 4), EG 5 x := cover_step h72 (slice_ok S_7_5_2034)
  have h74 : ∀ x ∈ ords7.take (2038 + 4), EG 5 x := cover_step h73 (slice_ok S_7_5_2038)
  have h75 : ∀ x ∈ ords7.take (2042 + 16), EG 5 x := cover_step h74 (slice_ok S_7_5_2042)
  have h76 : ∀ x ∈ ords7.take (2058 + 1), EG 5 x := cover_step h75 (slice_ok S_7_5_2058)
  have h77 : ∀ x ∈ ords7.take (2059 + 1), EG 5 x := cover_step h76 (slice_ok S_7_5_2059)
  have h78 : ∀ x ∈ ords7.take (2060 + 2), EG 5 x := cover_step h77 (slice_ok S_7_5_2060)
  have h79 : ∀ x ∈ ords7.take (2062 + 2), EG 5 x := cover_step h78 (slice_ok S_7_5_2062)
  have h80 : ∀ x ∈ ords7.take (2064 + 2), EG 5 x := cover_step h79 (slice_ok S_7_5_2064)
  have h81 : ∀ x ∈ ords7.take (2066 + 1), EG 5 x := cover_step h80 (slice_ok S_7_5_2066)
  have h82 : ∀ x ∈ ords7.take (2067 + 2), EG 5 x := cover_step h81 (slice_ok S_7_5_2067)
  have h83 : ∀ x ∈ ords7.take (2069 + 3), EG 5 x := cover_step h82 (slice_ok S_7_5_2069)
  have h84 : ∀ x ∈ ords7.take (2072 + 1), EG 5 x := cover_step h83 (slice_ok S_7_5_2072)
  have h85 : ∀ x ∈ ords7.take (2073 + 2), EG 5 x := cover_step h84 (slice_ok S_7_5_2073)
  have h86 : ∀ x ∈ ords7.take (2075 + 1936), EG 5 x := cover_step h85 (slice_ok S_7_5_2075)
  have h87 : ∀ x ∈ ords7.take (4011 + 4), EG 5 x := cover_step h86 (slice_ok S_7_5_4011)
  have h88 : ∀ x ∈ ords7.take (4015 + 1), EG 5 x := cover_step h87 (slice_ok S_7_5_4015)
  have h89 : ∀ x ∈ ords7.take (4016 + 1), EG 5 x := cover_step h88 (slice_ok S_7_5_4016)
  have h90 : ∀ x ∈ ords7.take (4017 + 38), EG 5 x := cover_step h89 (slice_ok S_7_5_4017)
  have h91 : ∀ x ∈ ords7.take (4055 + 3), EG 5 x := cover_step h90 (slice_ok S_7_5_4055)
  have h92 : ∀ x ∈ ords7.take (4058 + 982), EG 5 x := cover_step h91 (slice_ok S_7_5_4058)
  exact cover_done h92 (by rw [ords_len_7])

theorem cert_r0 : ∀ q, q ≤ 15 → ∀ key ∈ allOrds 0, EG q key := by
  intro q hq
  interval_cases q
  · exact eg_trivial tab0_0_0
  · exact eg_trivial tab0_0_1
  · exact eg_trivial tab0_0_2
  · exact eg_trivial tab0_0_3
  · exact eg_trivial tab0_0_4
  · exact eg_trivial tab0_0_5
  · exact eg_trivial tab0_0_6
  · exact eg_trivial tab0_0_7
  · exact eg_trivial tab0_0_8
  · exact eg_trivial tab0_0_9
  · exact eg_trivial tab0_0_10
  · exact eg_trivial tab0_0_11
  · exact eg_trivial tab0_0_12
  · exact eg_trivial tab0_0_13
  · exact eg_trivial tab0_0_14
  · exact eg_trivial tab0_0_15

theorem cert_r1 : ∀ q, q ≤ 15 → ∀ key ∈ allOrds 1, EG q key := by
  intro q hq
  interval_cases q
  · exact eg_trivial tab0_1_0
  · exact eg_1_1
  · exact eg_1_2
  · exact eg_1_3
  · exact eg_1_4
  · exact eg_1_5
  · exact eg_1_6
  · exact eg_1_7
  · exact eg_1_8
  · exact eg_1_9
  · exact eg_1_10
  · exact eg_1_11
  · exact eg_trivial tab0_1_12
  · exact eg_trivial tab0_1_13
  · exact eg_trivial tab0_1_14
  · exact eg_trivial tab0_1_15

theorem cert_r2 : ∀ q, q ≤ 15 → ∀ key ∈ allOrds 2, EG q key := by
  intro q hq
  interval_cases q
  · exact eg_2_0
  · exact eg_2_1
  · exact eg_2_2
  · exact eg_2_3
  · exact eg_2_4
  · exact eg_2_5
  · exact eg_2_6
  · exact eg_2_7
  · exact eg_2_8
  · exact eg_2_9
  · exact eg_2_10
  · exact eg_trivial tab0_2_11
  · exact eg_trivial tab0_2_12
  · exact eg_trivial tab0_2_13
  · exact eg_trivial tab0_2_14
  · exact eg_2_15

theorem cert_r3 : ∀ q, q ≤ 15 → ∀ key ∈ allOrds 3, EG q key := by
  intro q hq
  interval_cases q
  · exact eg_trivial tab0_3_0
  · exact eg_3_1
  · exact eg_3_2
  · exact eg_3_3
  · exact eg_3_4
  · exact eg_3_5
  · exact eg_3_6
  · exact eg_3_7
  · exact eg_3_8
  · exact eg_3_9
  · exact eg_trivial tab0_3_10
  · exact eg_trivial tab0_3_11
  · exact eg_trivial tab0_3_12
  · exact eg_trivial tab0_3_13
  · exact eg_trivial tab0_3_14
  · exact eg_trivial tab0_3_15

theorem cert_r4 : ∀ q, q ≤ 15 → ∀ key ∈ allOrds 4, EG q key := by
  intro q hq
  interval_cases q
  · exact eg_trivial tab0_4_0
  · exact eg_4_1
  · exact eg_4_2
  · exact eg_4_3
  · exact eg_4_4
  · exact eg_4_5
  · exact eg_4_6
  · exact eg_4_7
  · exact eg_4_8
  · exact eg_trivial tab0_4_9
  · exact eg_trivial tab0_4_10
  · exact eg_trivial tab0_4_11
  · exact eg_trivial tab0_4_12
  · exact eg_trivial tab0_4_13
  · exact eg_trivial tab0_4_14
  · exact eg_trivial tab0_4_15

theorem cert_r5 : ∀ q, q ≤ 15 → ∀ key ∈ allOrds 5, EG q key := by
  intro q hq
  interval_cases q
  · exact eg_trivial tab0_5_0
  · exact eg_5_1
  · exact eg_5_2
  · exact eg_5_3
  · exact eg_5_4
  · exact eg_5_5
  · exact eg_5_6
  · exact eg_5_7
  · exact eg_trivial tab0_5_8
  · exact eg_trivial tab0_5_9
  · exact eg_trivial tab0_5_10
  · exact eg_trivial tab0_5_11
  · exact eg_trivial tab0_5_12
  · exact eg_trivial tab0_5_13
  · exact eg_trivial tab0_5_14
  · exact eg_trivial tab0_5_15

theorem cert_r6 : ∀ q, q ≤ 15 → ∀ key ∈ allOrds 6, EG q key := by
  intro q hq
  interval_cases q
  · exact eg_trivial tab0_6_0
  · exact eg_6_1
  · exact eg_6_2
  · exact eg_6_3
  · exact eg_6_4
  · exact eg_6_5
  · exact eg_6_6
  · exact eg_trivial tab0_6_7
  · exact eg_trivial tab0_6_8
  · exact eg_trivial tab0_6_9
  · exact eg_trivial tab0_6_10
  · exact eg_trivial tab0_6_11
  · exact eg_trivial tab0_6_12
  · exact eg_trivial tab0_6_13
  · exact eg_trivial tab0_6_14
  · exact eg_trivial tab0_6_15

theorem cert_r7 : ∀ q, q ≤ 15 → ∀ key ∈ allOrds 7, EG q key := by
  intro q hq
  interval_cases q
  · exact eg_trivial tab0_7_0
  · exact eg_7_1
  · exact eg_7_2
  · exact eg_7_3
  · exact eg_7_4
  · exact eg_7_5
  · exact eg_trivial tab0_7_6
  · exact eg_trivial tab0_7_7
  · exact eg_trivial tab0_7_8
  · exact eg_trivial tab0_7_9
  · exact eg_trivial tab0_7_10
  · exact eg_trivial tab0_7_11
  · exact eg_trivial tab0_7_12
  · exact eg_trivial tab0_7_13
  · exact eg_trivial tab0_7_14
  · exact eg_trivial tab0_7_15

theorem cert : Cert := by
  intro r hr
  interval_cases r
  · exact cert_r0
  · exact cert_r1
  · exact cert_r2
  · exact cert_r3
  · exact cert_r4
  · exact cert_r5
  · exact cert_r6
  · exact cert_r7

end RC
