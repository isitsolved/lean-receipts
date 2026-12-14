import Large
import Early
set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
namespace Trip.A486
theorem ok23 : ¬ linear 23 := by
  unfold linear
  rw [show degree 23 = 3 by decide,show coefficients 3 = poly3 by rfl]
  simp only [poly3,sumTerms,Nat.reduceMul,Nat.reduceAdd,m23,m65,big107,big149,big191,big233,big275,big317,big359,big401,big443]
  decide +kernel
theorem ok24 : linear 24 := by
  unfold linear
  rw [show degree 24 = 3 by decide,show coefficients 3 = poly3 by rfl]
  simp only [poly3,sumTerms,Nat.reduceMul,Nat.reduceAdd,m24,m66,big108,big150,big192,big234,big276,big318,big360,big402,big444]
  decide +kernel
theorem ok25 : linear 25 := by
  unfold linear
  rw [show degree 25 = 1 by decide,show coefficients 1 = poly1 by rfl]
  simp only [poly1,sumTerms,Nat.reduceMul,Nat.reduceAdd,m25,m39,m53,m67]
  decide +kernel
theorem ok26 : linear 26 := by
  unfold linear
  rw [show degree 26 = 1 by decide,show coefficients 1 = poly1 by rfl]
  simp only [poly1,sumTerms,Nat.reduceMul,Nat.reduceAdd,m26,m40,m54,m68]
  decide +kernel
theorem ok27 : linear 27 := by
  unfold linear
  rw [show degree 27 = 2 by decide,show coefficients 2 = poly2 by rfl]
  simp only [poly2,sumTerms,Nat.reduceMul,Nat.reduceAdd,m27,m55,m83,big111,big139,big167,big195]
  decide +kernel
theorem ok28 : linear 28 := by
  unfold linear
  rw [show degree 28 = 2 by decide,show coefficients 2 = poly2 by rfl]
  simp only [poly2,sumTerms,Nat.reduceMul,Nat.reduceAdd,m28,m56,m84,big112,big140,big168,big196]
  decide +kernel
theorem ok29 : linear 29 := by
  unfold linear
  rw [show degree 29 = 1 by decide,show coefficients 1 = poly1 by rfl]
  simp only [poly1,sumTerms,Nat.reduceMul,Nat.reduceAdd,m29,m43,m57,m71]
  decide +kernel
theorem ok30 : linear 30 := by
  unfold linear
  rw [show degree 30 = 2 by decide,show coefficients 2 = poly2 by rfl]
  simp only [poly2,sumTerms,Nat.reduceMul,Nat.reduceAdd,m30,m58,m86,big114,big142,big170,big198]
  decide +kernel
theorem ok31 : linear 31 := by
  unfold linear
  rw [show degree 31 = 1 by decide,show coefficients 1 = poly1 by rfl]
  simp only [poly1,sumTerms,Nat.reduceMul,Nat.reduceAdd,m31,m45,m59,m73]
  decide +kernel
theorem ok32 : linear 32 := by
  unfold linear
  rw [show degree 32 = 1 by decide,show coefficients 1 = poly1 by rfl]
  simp only [poly1,sumTerms,Nat.reduceMul,Nat.reduceAdd,m32,m46,m60,m74]
  decide +kernel
theorem ok33 : linear 33 := by
  unfold linear
  rw [show degree 33 = 2 by decide,show coefficients 2 = poly2 by rfl]
  simp only [poly2,sumTerms,Nat.reduceMul,Nat.reduceAdd,m33,m61,m89,big117,big145,big173,big201]
  decide +kernel
theorem ok34 : linear 34 := by
  unfold linear
  rw [show degree 34 = 4 by decide,show coefficients 4 = poly4 by rfl]
  simp only [poly4,sumTerms,Nat.reduceMul,Nat.reduceAdd,m34,m90,big146,big202,big258,big314,big370,big426,big482,big538,big594,big650,big706,big762,big818,big874]
  decide +kernel
theorem ok35 : linear 35 := by
  unfold linear
  rw [show degree 35 = 1 by decide,show coefficients 1 = poly1 by rfl]
  simp only [poly1,sumTerms,Nat.reduceMul,Nat.reduceAdd,m35,m49,m63,m77]
  decide +kernel
theorem ok36 : linear 36 := by
  unfold linear
  rw [show degree 36 = 1 by decide,show coefficients 1 = poly1 by rfl]
  simp only [poly1,sumTerms,Nat.reduceMul,Nat.reduceAdd,m36,m50,m64,m78]
  decide +kernel
theorem ok37 : linear 37 := by
  unfold linear
  rw [show degree 37 = 3 by decide,show coefficients 3 = poly3 by rfl]
  simp only [poly3,sumTerms,Nat.reduceMul,Nat.reduceAdd,m37,m79,big121,big163,big205,big247,big289,big331,big373,big415,big457]
  decide +kernel
theorem ok38 : linear 38 := by
  unfold linear
  rw [show degree 38 = 3 by decide,show coefficients 3 = poly3 by rfl]
  simp only [poly3,sumTerms,Nat.reduceMul,Nat.reduceAdd,m38,m80,big122,big164,big206,big248,big290,big332,big374,big416,big458]
  decide +kernel
theorem ok39 : linear 39 := by
  unfold linear
  rw [show degree 39 = 1 by decide,show coefficients 1 = poly1 by rfl]
  simp only [poly1,sumTerms,Nat.reduceMul,Nat.reduceAdd,m39,m53,m67,m81]
  decide +kernel
theorem ok40 : linear 40 := by
  unfold linear
  rw [show degree 40 = 1 by decide,show coefficients 1 = poly1 by rfl]
  simp only [poly1,sumTerms,Nat.reduceMul,Nat.reduceAdd,m40,m54,m68,m82]
  decide +kernel
theorem ok41 : linear 41 := by
  unfold linear
  rw [show degree 41 = 2 by decide,show coefficients 2 = poly2 by rfl]
  simp only [poly2,sumTerms,Nat.reduceMul,Nat.reduceAdd,m41,m69,m97,big125,big153,big181,big209]
  decide +kernel
theorem ok42 : linear 42 := by
  unfold linear
  rw [show degree 42 = 2 by decide,show coefficients 2 = poly2 by rfl]
  simp only [poly2,sumTerms,Nat.reduceMul,Nat.reduceAdd,m42,m70,m98,big126,big154,big182,big210]
  decide +kernel
theorem ok43 : linear 43 := by
  unfold linear
  rw [show degree 43 = 1 by decide,show coefficients 1 = poly1 by rfl]
  simp only [poly1,sumTerms,Nat.reduceMul,Nat.reduceAdd,m43,m57,m71,m85]
  decide +kernel
theorem ok44 : linear 44 := by
  unfold linear
  rw [show degree 44 = 2 by decide,show coefficients 2 = poly2 by rfl]
  simp only [poly2,sumTerms,Nat.reduceMul,Nat.reduceAdd,m44,m72,big100,big128,big156,big184,big212]
  decide +kernel
theorem ok45 : linear 45 := by
  unfold linear
  rw [show degree 45 = 1 by decide,show coefficients 1 = poly1 by rfl]
  simp only [poly1,sumTerms,Nat.reduceMul,Nat.reduceAdd,m45,m59,m73,m87]
  decide +kernel
theorem ok46 : linear 46 := by
  unfold linear
  rw [show degree 46 = 1 by decide,show coefficients 1 = poly1 by rfl]
  simp only [poly1,sumTerms,Nat.reduceMul,Nat.reduceAdd,m46,m60,m74,m88]
  decide +kernel
theorem ok47 : linear 47 := by
  unfold linear
  rw [show degree 47 = 2 by decide,show coefficients 2 = poly2 by rfl]
  simp only [poly2,sumTerms,Nat.reduceMul,Nat.reduceAdd,m47,m75,big103,big131,big159,big187,big215]
  decide +kernel
theorem ok48 : linear 48 := by
  unfold linear
  rw [show degree 48 = 4 by decide,show coefficients 4 = poly4 by rfl]
  simp only [poly4,sumTerms,Nat.reduceMul,Nat.reduceAdd,m48,big104,big160,big216,big272,big328,big384,big440,big496,big552,big608,big664,big720,big776,big832,big888]
  decide +kernel
theorem ok49 : linear 49 := by
  unfold linear
  rw [show degree 49 = 1 by decide,show coefficients 1 = poly1 by rfl]
  simp only [poly1,sumTerms,Nat.reduceMul,Nat.reduceAdd,m49,m63,m77,m91]
  decide +kernel
theorem ok50 : linear 50 := by
  unfold linear
  rw [show degree 50 = 1 by decide,show coefficients 1 = poly1 by rfl]
  simp only [poly1,sumTerms,Nat.reduceMul,Nat.reduceAdd,m50,m64,m78,m92]
  decide +kernel
theorem ok51 : linear 51 := by
  unfold linear
  rw [show degree 51 = 3 by decide,show coefficients 3 = poly3 by rfl]
  simp only [poly3,sumTerms,Nat.reduceMul,Nat.reduceAdd,m51,m93,big135,big177,big219,big261,big303,big345,big387,big429,big471]
  decide +kernel
theorem ok52 : linear 52 := by
  unfold linear
  rw [show degree 52 = 3 by decide,show coefficients 3 = poly3 by rfl]
  simp only [poly3,sumTerms,Nat.reduceMul,Nat.reduceAdd,m52,m94,big136,big178,big220,big262,big304,big346,big388,big430,big472]
  decide +kernel
theorem ok53 : linear 53 := by
  unfold linear
  rw [show degree 53 = 1 by decide,show coefficients 1 = poly1 by rfl]
  simp only [poly1,sumTerms,Nat.reduceMul,Nat.reduceAdd,m53,m67,m81,m95]
  decide +kernel
theorem ok54 : linear 54 := by
  unfold linear
  rw [show degree 54 = 1 by decide,show coefficients 1 = poly1 by rfl]
  simp only [poly1,sumTerms,Nat.reduceMul,Nat.reduceAdd,m54,m68,m82,m96]
  decide +kernel
theorem ok55 : linear 55 := by
  unfold linear
  rw [show degree 55 = 2 by decide,show coefficients 2 = poly2 by rfl]
  simp only [poly2,sumTerms,Nat.reduceMul,Nat.reduceAdd,m55,m83,big111,big139,big167,big195,big223]
  decide +kernel
theorem ok56 : linear 56 := by
  unfold linear
  rw [show degree 56 = 2 by decide,show coefficients 2 = poly2 by rfl]
  simp only [poly2,sumTerms,Nat.reduceMul,Nat.reduceAdd,m56,m84,big112,big140,big168,big196,big224]
  decide +kernel
theorem ok57 : linear 57 := by
  unfold linear
  rw [show degree 57 = 1 by decide,show coefficients 1 = poly1 by rfl]
  simp only [poly1,sumTerms,Nat.reduceMul,Nat.reduceAdd,m57,m71,m85,m99]
  decide +kernel
theorem ok58 : linear 58 := by
  unfold linear
  rw [show degree 58 = 2 by decide,show coefficients 2 = poly2 by rfl]
  simp only [poly2,sumTerms,Nat.reduceMul,Nat.reduceAdd,m58,m86,big114,big142,big170,big198,big226]
  decide +kernel
theorem ok59 : linear 59 := by
  unfold linear
  rw [show degree 59 = 1 by decide,show coefficients 1 = poly1 by rfl]
  simp only [poly1,sumTerms,Nat.reduceMul,Nat.reduceAdd,m59,m73,m87,big101]
  decide +kernel
theorem ok60 : linear 60 := by
  unfold linear
  rw [show degree 60 = 1 by decide,show coefficients 1 = poly1 by rfl]
  simp only [poly1,sumTerms,Nat.reduceMul,Nat.reduceAdd,m60,m74,m88,big102]
  decide +kernel
theorem ok61 : linear 61 := by
  unfold linear
  rw [show degree 61 = 2 by decide,show coefficients 2 = poly2 by rfl]
  simp only [poly2,sumTerms,Nat.reduceMul,Nat.reduceAdd,m61,m89,big117,big145,big173,big201,big229]
  decide +kernel
theorem ok62 : linear 62 := by
  unfold linear
  rw [show degree 62 = 4 by decide,show coefficients 4 = poly4 by rfl]
  simp only [poly4,sumTerms,Nat.reduceMul,Nat.reduceAdd,m62,big118,big174,big230,big286,big342,big398,big454,big510,big566,big622,big678,big734,big790,big846,big902]
  decide +kernel
theorem ok63 : linear 63 := by
  unfold linear
  rw [show degree 63 = 1 by decide,show coefficients 1 = poly1 by rfl]
  simp only [poly1,sumTerms,Nat.reduceMul,Nat.reduceAdd,m63,m77,m91,big105]
  decide +kernel
theorem ok64 : linear 64 := by
  unfold linear
  rw [show degree 64 = 1 by decide,show coefficients 1 = poly1 by rfl]
  simp only [poly1,sumTerms,Nat.reduceMul,Nat.reduceAdd,m64,m78,m92,big106]
  decide +kernel
theorem ok65 : linear 65 := by
  unfold linear
  rw [show degree 65 = 3 by decide,show coefficients 3 = poly3 by rfl]
  simp only [poly3,sumTerms,Nat.reduceMul,Nat.reduceAdd,m65,big107,big149,big191,big233,big275,big317,big359,big401,big443,big485]
  decide +kernel
theorem ok66 : linear 66 := by
  unfold linear
  rw [show degree 66 = 3 by decide,show coefficients 3 = poly3 by rfl]
  simp only [poly3,sumTerms,Nat.reduceMul,Nat.reduceAdd,m66,big108,big150,big192,big234,big276,big318,big360,big402,big444,big486]
  decide +kernel
theorem ok67 : linear 67 := by
  unfold linear
  rw [show degree 67 = 1 by decide,show coefficients 1 = poly1 by rfl]
  simp only [poly1,sumTerms,Nat.reduceMul,Nat.reduceAdd,m67,m81,m95,big109]
  decide +kernel
theorem ok68 : linear 68 := by
  unfold linear
  rw [show degree 68 = 1 by decide,show coefficients 1 = poly1 by rfl]
  simp only [poly1,sumTerms,Nat.reduceMul,Nat.reduceAdd,m68,m82,m96,big110]
  decide +kernel
theorem ok69 : linear 69 := by
  unfold linear
  rw [show degree 69 = 2 by decide,show coefficients 2 = poly2 by rfl]
  simp only [poly2,sumTerms,Nat.reduceMul,Nat.reduceAdd,m69,m97,big125,big153,big181,big209,big237]
  decide +kernel
theorem ok70 : linear 70 := by
  unfold linear
  rw [show degree 70 = 2 by decide,show coefficients 2 = poly2 by rfl]
  simp only [poly2,sumTerms,Nat.reduceMul,Nat.reduceAdd,m70,m98,big126,big154,big182,big210,big238]
  decide +kernel
theorem ok71 : linear 71 := by
  unfold linear
  rw [show degree 71 = 1 by decide,show coefficients 1 = poly1 by rfl]
  simp only [poly1,sumTerms,Nat.reduceMul,Nat.reduceAdd,m71,m85,m99,big113]
  decide +kernel
theorem ok72 : linear 72 := by
  unfold linear
  rw [show degree 72 = 2 by decide,show coefficients 2 = poly2 by rfl]
  simp only [poly2,sumTerms,Nat.reduceMul,Nat.reduceAdd,m72,big100,big128,big156,big184,big212,big240]
  decide +kernel
theorem ok73 : linear 73 := by
  unfold linear
  rw [show degree 73 = 1 by decide,show coefficients 1 = poly1 by rfl]
  simp only [poly1,sumTerms,Nat.reduceMul,Nat.reduceAdd,m73,m87,big101,big115]
  decide +kernel
theorem ok74 : linear 74 := by
  unfold linear
  rw [show degree 74 = 1 by decide,show coefficients 1 = poly1 by rfl]
  simp only [poly1,sumTerms,Nat.reduceMul,Nat.reduceAdd,m74,m88,big102,big116]
  decide +kernel
theorem ok75 : linear 75 := by
  unfold linear
  rw [show degree 75 = 2 by decide,show coefficients 2 = poly2 by rfl]
  simp only [poly2,sumTerms,Nat.reduceMul,Nat.reduceAdd,m75,big103,big131,big159,big187,big215,big243]
  decide +kernel
theorem ok76 : linear 76 := by
  unfold linear
  rw [show degree 76 = 4 by decide,show coefficients 4 = poly4 by rfl]
  simp only [poly4,sumTerms,Nat.reduceMul,Nat.reduceAdd,m76,big132,big188,big244,big300,big356,big412,big468,big524,big580,big636,big692,big748,big804,big860,big916]
  decide +kernel
theorem ok77 : linear 77 := by
  unfold linear
  rw [show degree 77 = 1 by decide,show coefficients 1 = poly1 by rfl]
  simp only [poly1,sumTerms,Nat.reduceMul,Nat.reduceAdd,m77,m91,big105,big119]
  decide +kernel
theorem ok78 : linear 78 := by
  unfold linear
  rw [show degree 78 = 1 by decide,show coefficients 1 = poly1 by rfl]
  simp only [poly1,sumTerms,Nat.reduceMul,Nat.reduceAdd,m78,m92,big106,big120]
  decide +kernel
theorem ok79 : linear 79 := by
  unfold linear
  rw [show degree 79 = 3 by decide,show coefficients 3 = poly3 by rfl]
  simp only [poly3,sumTerms,Nat.reduceMul,Nat.reduceAdd,m79,big121,big163,big205,big247,big289,big331,big373,big415,big457,big499]
  decide +kernel
theorem ok80 : linear 80 := by
  unfold linear
  rw [show degree 80 = 3 by decide,show coefficients 3 = poly3 by rfl]
  simp only [poly3,sumTerms,Nat.reduceMul,Nat.reduceAdd,m80,big122,big164,big206,big248,big290,big332,big374,big416,big458,big500]
  decide +kernel
theorem ok81 : linear 81 := by
  unfold linear
  rw [show degree 81 = 1 by decide,show coefficients 1 = poly1 by rfl]
  simp only [poly1,sumTerms,Nat.reduceMul,Nat.reduceAdd,m81,m95,big109,big123]
  decide +kernel
theorem ok82 : linear 82 := by
  unfold linear
  rw [show degree 82 = 1 by decide,show coefficients 1 = poly1 by rfl]
  simp only [poly1,sumTerms,Nat.reduceMul,Nat.reduceAdd,m82,m96,big110,big124]
  decide +kernel
theorem ok83 : linear 83 := by
  unfold linear
  rw [show degree 83 = 2 by decide,show coefficients 2 = poly2 by rfl]
  simp only [poly2,sumTerms,Nat.reduceMul,Nat.reduceAdd,m83,big111,big139,big167,big195,big223,big251]
  decide +kernel
theorem ok84 : linear 84 := by
  unfold linear
  rw [show degree 84 = 2 by decide,show coefficients 2 = poly2 by rfl]
  simp only [poly2,sumTerms,Nat.reduceMul,Nat.reduceAdd,m84,big112,big140,big168,big196,big224,big252]
  decide +kernel
theorem ok85 : linear 85 := by
  unfold linear
  rw [show degree 85 = 1 by decide,show coefficients 1 = poly1 by rfl]
  simp only [poly1,sumTerms,Nat.reduceMul,Nat.reduceAdd,m85,m99,big113,big127]
  decide +kernel
theorem ok86 : linear 86 := by
  unfold linear
  rw [show degree 86 = 2 by decide,show coefficients 2 = poly2 by rfl]
  simp only [poly2,sumTerms,Nat.reduceMul,Nat.reduceAdd,m86,big114,big142,big170,big198,big226,big254]
  decide +kernel
theorem ok87 : linear 87 := by
  unfold linear
  rw [show degree 87 = 1 by decide,show coefficients 1 = poly1 by rfl]
  simp only [poly1,sumTerms,Nat.reduceMul,Nat.reduceAdd,m87,big101,big115,big129]
  decide +kernel
theorem ok88 : linear 88 := by
  unfold linear
  rw [show degree 88 = 1 by decide,show coefficients 1 = poly1 by rfl]
  simp only [poly1,sumTerms,Nat.reduceMul,Nat.reduceAdd,m88,big102,big116,big130]
  decide +kernel
theorem ok89 : linear 89 := by
  unfold linear
  rw [show degree 89 = 2 by decide,show coefficients 2 = poly2 by rfl]
  simp only [poly2,sumTerms,Nat.reduceMul,Nat.reduceAdd,m89,big117,big145,big173,big201,big229,big257]
  decide +kernel
theorem ok90 : linear 90 := by
  unfold linear
  rw [show degree 90 = 4 by decide,show coefficients 4 = poly4 by rfl]
  simp only [poly4,sumTerms,Nat.reduceMul,Nat.reduceAdd,m90,big146,big202,big258,big314,big370,big426,big482,big538,big594,big650,big706,big762,big818,big874,big930]
  decide +kernel
theorem ok91 : linear 91 := by
  unfold linear
  rw [show degree 91 = 1 by decide,show coefficients 1 = poly1 by rfl]
  simp only [poly1,sumTerms,Nat.reduceMul,Nat.reduceAdd,m91,big105,big119,big133]
  decide +kernel
theorem ok92 : linear 92 := by
  unfold linear
  rw [show degree 92 = 1 by decide,show coefficients 1 = poly1 by rfl]
  simp only [poly1,sumTerms,Nat.reduceMul,Nat.reduceAdd,m92,big106,big120,big134]
  decide +kernel
theorem ok93 : linear 93 := by
  unfold linear
  rw [show degree 93 = 3 by decide,show coefficients 3 = poly3 by rfl]
  simp only [poly3,sumTerms,Nat.reduceMul,Nat.reduceAdd,m93,big135,big177,big219,big261,big303,big345,big387,big429,big471,big513]
  decide +kernel
theorem ok94 : linear 94 := by
  unfold linear
  rw [show degree 94 = 3 by decide,show coefficients 3 = poly3 by rfl]
  simp only [poly3,sumTerms,Nat.reduceMul,Nat.reduceAdd,m94,big136,big178,big220,big262,big304,big346,big388,big430,big472,big514]
  decide +kernel
theorem ok95 : linear 95 := by
  unfold linear
  rw [show degree 95 = 1 by decide,show coefficients 1 = poly1 by rfl]
  simp only [poly1,sumTerms,Nat.reduceMul,Nat.reduceAdd,m95,big109,big123,big137]
  decide +kernel
theorem ok96 : linear 96 := by
  unfold linear
  rw [show degree 96 = 1 by decide,show coefficients 1 = poly1 by rfl]
  simp only [poly1,sumTerms,Nat.reduceMul,Nat.reduceAdd,m96,big110,big124,big138]
  decide +kernel
theorem ok97 : linear 97 := by
  unfold linear
  rw [show degree 97 = 2 by decide,show coefficients 2 = poly2 by rfl]
  simp only [poly2,sumTerms,Nat.reduceMul,Nat.reduceAdd,m97,big125,big153,big181,big209,big237,big265]
  decide +kernel
theorem ok98 : linear 98 := by
  unfold linear
  rw [show degree 98 = 2 by decide,show coefficients 2 = poly2 by rfl]
  simp only [poly2,sumTerms,Nat.reduceMul,Nat.reduceAdd,m98,big126,big154,big182,big210,big238,big266]
  decide +kernel
theorem ok99 : linear 99 := by
  unfold linear
  rw [show degree 99 = 1 by decide,show coefficients 1 = poly1 by rfl]
  simp only [poly1,sumTerms,Nat.reduceMul,Nat.reduceAdd,m99,big113,big127,big141]
  decide +kernel
theorem linear24 (n : Nat) (hn : 24 ≤ n) : linear n := by
  by_cases h : 100 ≤ n
  · exact linear100 n h
  by_cases h24 : n=24
  · subst n; exact ok24
  by_cases h25 : n=25
  · subst n; exact ok25
  by_cases h26 : n=26
  · subst n; exact ok26
  by_cases h27 : n=27
  · subst n; exact ok27
  by_cases h28 : n=28
  · subst n; exact ok28
  by_cases h29 : n=29
  · subst n; exact ok29
  by_cases h30 : n=30
  · subst n; exact ok30
  by_cases h31 : n=31
  · subst n; exact ok31
  by_cases h32 : n=32
  · subst n; exact ok32
  by_cases h33 : n=33
  · subst n; exact ok33
  by_cases h34 : n=34
  · subst n; exact ok34
  by_cases h35 : n=35
  · subst n; exact ok35
  by_cases h36 : n=36
  · subst n; exact ok36
  by_cases h37 : n=37
  · subst n; exact ok37
  by_cases h38 : n=38
  · subst n; exact ok38
  by_cases h39 : n=39
  · subst n; exact ok39
  by_cases h40 : n=40
  · subst n; exact ok40
  by_cases h41 : n=41
  · subst n; exact ok41
  by_cases h42 : n=42
  · subst n; exact ok42
  by_cases h43 : n=43
  · subst n; exact ok43
  by_cases h44 : n=44
  · subst n; exact ok44
  by_cases h45 : n=45
  · subst n; exact ok45
  by_cases h46 : n=46
  · subst n; exact ok46
  by_cases h47 : n=47
  · subst n; exact ok47
  by_cases h48 : n=48
  · subst n; exact ok48
  by_cases h49 : n=49
  · subst n; exact ok49
  by_cases h50 : n=50
  · subst n; exact ok50
  by_cases h51 : n=51
  · subst n; exact ok51
  by_cases h52 : n=52
  · subst n; exact ok52
  by_cases h53 : n=53
  · subst n; exact ok53
  by_cases h54 : n=54
  · subst n; exact ok54
  by_cases h55 : n=55
  · subst n; exact ok55
  by_cases h56 : n=56
  · subst n; exact ok56
  by_cases h57 : n=57
  · subst n; exact ok57
  by_cases h58 : n=58
  · subst n; exact ok58
  by_cases h59 : n=59
  · subst n; exact ok59
  by_cases h60 : n=60
  · subst n; exact ok60
  by_cases h61 : n=61
  · subst n; exact ok61
  by_cases h62 : n=62
  · subst n; exact ok62
  by_cases h63 : n=63
  · subst n; exact ok63
  by_cases h64 : n=64
  · subst n; exact ok64
  by_cases h65 : n=65
  · subst n; exact ok65
  by_cases h66 : n=66
  · subst n; exact ok66
  by_cases h67 : n=67
  · subst n; exact ok67
  by_cases h68 : n=68
  · subst n; exact ok68
  by_cases h69 : n=69
  · subst n; exact ok69
  by_cases h70 : n=70
  · subst n; exact ok70
  by_cases h71 : n=71
  · subst n; exact ok71
  by_cases h72 : n=72
  · subst n; exact ok72
  by_cases h73 : n=73
  · subst n; exact ok73
  by_cases h74 : n=74
  · subst n; exact ok74
  by_cases h75 : n=75
  · subst n; exact ok75
  by_cases h76 : n=76
  · subst n; exact ok76
  by_cases h77 : n=77
  · subst n; exact ok77
  by_cases h78 : n=78
  · subst n; exact ok78
  by_cases h79 : n=79
  · subst n; exact ok79
  by_cases h80 : n=80
  · subst n; exact ok80
  by_cases h81 : n=81
  · subst n; exact ok81
  by_cases h82 : n=82
  · subst n; exact ok82
  by_cases h83 : n=83
  · subst n; exact ok83
  by_cases h84 : n=84
  · subst n; exact ok84
  by_cases h85 : n=85
  · subst n; exact ok85
  by_cases h86 : n=86
  · subst n; exact ok86
  by_cases h87 : n=87
  · subst n; exact ok87
  by_cases h88 : n=88
  · subst n; exact ok88
  by_cases h89 : n=89
  · subst n; exact ok89
  by_cases h90 : n=90
  · subst n; exact ok90
  by_cases h91 : n=91
  · subst n; exact ok91
  by_cases h92 : n=92
  · subst n; exact ok92
  by_cases h93 : n=93
  · subst n; exact ok93
  by_cases h94 : n=94
  · subst n; exact ok94
  by_cases h95 : n=95
  · subst n; exact ok95
  by_cases h96 : n=96
  · subst n; exact ok96
  by_cases h97 : n=97
  · subst n; exact ok97
  by_cases h98 : n=98
  · subst n; exact ok98
  by_cases h99 : n=99
  · subst n; exact ok99
  omega
#print axioms linear24
#print axioms ok23
end Trip.A486