import Linear
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
namespace Trip.A486
theorem power0 : pow 0 = ((1,0,0),(0,1,0),(0,0,1)) := by rfl
theorem power1 : pow 1 = ((26,15,41),(36,21,56),(35,20,56)) := by rw [pow,power0]; rfl
theorem power2 : pow 2 = ((2651,1525,4202),(3652,2101,5788),(3590,2065,5691)) := by rw [pow,power1]; rfl
theorem power3 : pow 3 = ((270896,155830,429403),(373168,214661,591516),(366865,211035,581526)) := by rw [pow,power2]; rfl
theorem power4 : pow 4 = ((27682281,15923930,43879784),(38133224,21935721,60445800),(37489160,21565230,59424881)) := by rw [pow,power3]; rfl
theorem power5 : pow 5 = ((2828793226,1627232425,4483981505),(3896752780,2241564501,6176827360),(3830937275,2203704850,6072501776)) := by rw [pow,power4]; rfl
theorem power6 : pow 6 = ((289068343851,166283409415,458208502346),(398200851916,229060693421,631196808196),(391475305910,225191896495,620535999331)) := by rw [pow,power5]; rfl
theorem power7 : pow 7 = ((29539277261176,16992146802400,46823349156507),(40691295399832,23407223504501,64500655019108),(40004026204065,23011879401665,63411249708566)) := by rw [pow,power6]; rfl
theorem power8 : pow 8 = ((3018555714154721,1736391224898180,4784778141407008),(4158156652226448,2391934224974161,6591184308715216),(4087926079565440,2351534854667260,6479860304539601)) := by rw [pow,power7]; rfl
theorem power9 : pow 9 = ((308459767613602506,177438114263322755,488946268793434089),(424913155861990004,244426654682158421,673539060627889480),(417736443495608835,240298329232286080,662163098177767256)) := by rw [pow,power8]; rfl
theorem power10 : pow 10 = ((31520845479203477451,18132022289602497225,49964375923336086010),(43420968742945575060,24977438298812966501,68827519447704272620),(42687595819469982550,24555573529867485325,67665034118282949051)) := by rw [pow,power9]; rfl
theorem power11 : pow 11 = ((3221047942201743324176,1852872668736426323690,5105752964571903236651),(4437096146743501287296,2552391124373341374821,7033337352265733968236),(4362154332521352234785,2509281663784925911095,6914545456894693609606)) := by rw [pow,power10]; rfl
theorem power12 : pow 12 = ((329152016331773287364201,189341104467929167393150,521746001095537931670312),(453417387622072011851512,260823402858307367545401,718721736708271771990328),(445759243533126767240040,256418139065197599846890,706582646391434134785441)) := by rw [pow,power11]; rfl
theorem power13 : pow 13 = ((33635342223815383106083546,19348363460713870459125405,53316110581156862329486113),(46333755365862449559435228,26652987008520970336032661,73444640708233384299912816),(45551185961908604260219515,26202822501194733801094110,72204172970429574596252176)) := by rw [pow,power12]; rfl
theorem power14 : pow 14 = ((3437123852745389478818700731,1977167977655359272822608955,5448259577521191743511670394),(4734747596607347071139440284,2723611871831544806446470621,7505151122138604291549791060),(4654778499017669238473921510,2677610521362309965651312555,7378390370849214044920392131)) := by rw [pow,power13]; rfl
theorem power15 : pow 15 = ((351232352580214771293808605176,202042576872367221781788706900,556746021052447825546286373515),(483833754172577787085941076840,278320085700344732833463308501,766935379123229579404507705780),(475661882723225050535982935825,273619305850857828754194228925,753981968423569783369446244326)) := by rw [pow,power14]; rfl
theorem power16 : pow 16 = ((35891684671326477931903440256001,20646299824071889737750419392840,56892687939578448273418357315456),(49441938963012468125396916806176,28440935694760497783881999746721,78371489951195850755849960950176),(48606872856259675567017167124160,27960573032187785829266747731320,77047808551020173350899166870881)) := by rw [pow,power15]; rfl
theorem power17 : pow 17 = ((3667694673006322146358147050839226,2109801325166975818939677557398775,5813742386288804523833492546160617),(5052366246341556867934820461098692,2906318533059074490459474965777301,8008615333657066711366263388079448),(4967032622707217921877520104036515,2857231297540242102937842546637740,7873351155766292412336995069813816)) := by rw [pow,power16]; rfl
theorem big100 : (M f 100 : Int) = 355712674811674 := by
  refine Eq.trans (valAt4 1 (by decide)) ?_
  simp only [term4,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power1,power2]
  decide +kernel
theorem big101 : (M f 101 : Int) = 495502210976338 := by
  refine Eq.trans (valAt5 6 (by decide)) ?_
  simp only [term5,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power6,power7]
  decide +kernel
theorem big102 : (M f 102 : Int) = 694590186306495 := by
  refine Eq.trans (valAt6 7 (by decide)) ?_
  simp only [term6,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power7,power8]
  decide +kernel
theorem big103 : (M f 103 : Int) = 955782366928425 := by
  refine Eq.trans (valAt7 2 (by decide)) ?_
  simp only [term7,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power2,power3]
  decide +kernel
theorem big104 : (M f 104 : Int) = 1332566983441141 := by
  refine Eq.trans (valAt10 1 (by decide)) ?_
  simp only [term10,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power1,power2]
  decide +kernel
theorem big105 : (M f 105 : Int) = 1863988630385106 := by
  refine Eq.trans (valAt13 7 (by decide)) ?_
  simp only [term13,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power7,power8]
  decide +kernel
theorem big106 : (M f 106 : Int) = 2598167254613249 := by
  refine Eq.trans (valAt14 6 (by decide)) ?_
  simp only [term14,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power6,power7]
  decide +kernel
theorem big107 : (M f 107 : Int) = 3576735197901522 := by
  refine Eq.trans (valAt17 1 (by decide)) ?_
  simp only [term17,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power1,power2]
  decide +kernel
theorem big108 : (M f 108 : Int) = 5013839428657281 := by
  refine Eq.trans (valAt18 2 (by decide)) ?_
  simp only [term18,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power2,power3]
  decide +kernel
theorem big109 : (M f 109 : Int) = 6981146263768308 := by
  refine Eq.trans (valAt21 7 (by decide)) ?_
  simp only [term21,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power7,power8]
  decide +kernel
theorem big110 : (M f 110 : Int) = 9718641604829455 := by
  refine Eq.trans (valAt22 5 (by decide)) ?_
  simp only [term22,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power5,power6]
  decide +kernel
theorem big111 : (M f 111 : Int) = 13457555033377568 := by
  refine Eq.trans (valAt23 3 (by decide)) ?_
  simp only [term23,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power3,power4]
  decide +kernel
theorem big112 : (M f 112 : Int) = 18864669927948040 := by
  refine Eq.trans (valAt1 3 (by decide)) ?_
  simp only [term1,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power3,power4]
  decide +kernel
theorem big113 : (M f 113 : Int) = 26113506899138344 := by
  refine Eq.trans (valAt2 6 (by decide)) ?_
  simp only [term2,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power6,power7]
  decide +kernel
theorem big114 : (M f 114 : Int) = 36349522733696825 := by
  refine Eq.trans (valAt3 2 (by decide)) ?_
  simp only [term3,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power2,power3]
  decide +kernel
theorem big115 : (M f 115 : Int) = 50634313666324889 := by
  refine Eq.trans (valAt5 7 (by decide)) ?_
  simp only [term5,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power7,power8]
  decide +kernel
theorem big116 : (M f 116 : Int) = 70978689063152546 := by
  refine Eq.trans (valAt6 8 (by decide)) ?_
  simp only [term6,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power8,power9]
  decide +kernel
theorem big117 : (M f 117 : Int) = 97669360800985868 := by
  refine Eq.trans (valAt8 2 (by decide)) ?_
  simp only [term8,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power2,power3]
  decide +kernel
theorem big118 : (M f 118 : Int) = 136172609225120576 := by
  refine Eq.trans (valAt11 1 (by decide)) ?_
  simp only [term11,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power1,power2]
  decide +kernel
theorem big119 : (M f 119 : Int) = 190477020870225428 := by
  refine Eq.trans (valAt13 8 (by decide)) ?_
  simp only [term13,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power8,power9]
  decide +kernel
theorem big120 : (M f 120 : Int) = 265501167933120938 := by
  refine Eq.trans (valAt14 7 (by decide)) ?_
  simp only [term14,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power7,power8]
  decide +kernel
theorem big121 : (M f 121 : Int) = 365499436851031166 := by
  refine Eq.trans (valAt15 2 (by decide)) ?_
  simp only [term15,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power2,power3]
  decide +kernel
theorem big122 : (M f 122 : Int) = 512353565730131499 := by
  refine Eq.trans (valAt19 2 (by decide)) ?_
  simp only [term19,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power2,power3]
  decide +kernel
theorem big123 : (M f 123 : Int) = 713388440736981376 := by
  refine Eq.trans (valAt21 8 (by decide)) ?_
  simp only [term21,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power8,power9]
  decide +kernel
theorem big124 : (M f 124 : Int) = 993127248534173002 := by
  refine Eq.trans (valAt22 6 (by decide)) ?_
  simp only [term22,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power6,power7]
  decide +kernel
theorem big125 : (M f 125 : Int) = 1375198834192784291 := by
  refine Eq.trans (valAt24 3 (by decide)) ?_
  simp only [term24,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power3,power4]
  decide +kernel
theorem big126 : (M f 126 : Int) = 1927740367994225946 := by
  refine Eq.trans (valAt0 4 (by decide)) ?_
  simp only [term0,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power4,power5]
  decide +kernel
theorem big127 : (M f 127 : Int) = 2668483550564523052 := by
  refine Eq.trans (valAt2 7 (by decide)) ?_
  simp only [term2,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power7,power8]
  decide +kernel
theorem big128 : (M f 128 : Int) = 3714480170486500476 := by
  refine Eq.trans (valAt4 2 (by decide)) ?_
  simp only [term4,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power2,power3]
  decide +kernel
theorem big129 : (M f 129 : Int) = 5174212473054348103 := by
  refine Eq.trans (valAt5 8 (by decide)) ?_
  simp only [term5,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power8,power9]
  decide +kernel
theorem big130 : (M f 130 : Int) = 7253160785229743118 := by
  refine Eq.trans (valAt6 9 (by decide)) ?_
  simp only [term6,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power9,power10]
  decide +kernel
theorem big131 : (M f 131 : Int) = 9980623586648584888 := by
  refine Eq.trans (valAt7 3 (by decide)) ?_
  simp only [term7,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power3,power4]
  decide +kernel
theorem big132 : (M f 132 : Int) = 13915208011169430378 := by
  refine Eq.trans (valAt12 1 (by decide)) ?_
  simp only [term12,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power1,power2]
  decide +kernel
theorem big133 : (M f 133 : Int) = 19464440334113207833 := by
  refine Eq.trans (valAt13 9 (by decide)) ?_
  simp only [term13,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power9,power10]
  decide +kernel
theorem big134 : (M f 134 : Int) = 27130997840377380974 := by
  refine Eq.trans (valAt14 8 (by decide)) ?_
  simp only [term14,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power8,power9]
  decide +kernel
theorem big135 : (M f 135 : Int) = 37349608500153119681 := by
  refine Eq.trans (valAt16 2 (by decide)) ?_
  simp only [term16,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power2,power3]
  decide +kernel
theorem big136 : (M f 136 : Int) = 52356318955088675941 := by
  refine Eq.trans (valAt20 2 (by decide)) ?_
  simp only [term20,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power2,power3]
  decide +kernel
theorem big137 : (M f 137 : Int) = 72899642572799109735 := by
  refine Eq.trans (valAt21 9 (by decide)) ?_
  simp only [term21,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power9,power10]
  decide +kernel
theorem big138 : (M f 138 : Int) = 101485554451450989398 := by
  refine Eq.trans (valAt22 7 (by decide)) ?_
  simp only [term22,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power7,power8]
  decide +kernel
theorem big139 : (M f 139 : Int) = 140528634559876285634 := by
  refine Eq.trans (valAt23 4 (by decide)) ?_
  simp only [term23,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power4,power5]
  decide +kernel
theorem big140 : (M f 140 : Int) = 196991674907110054777 := by
  refine Eq.trans (valAt1 4 (by decide)) ?_
  simp only [term1,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power4,power5]
  decide +kernel
theorem big141 : (M f 141 : Int) = 272686640179623116977 := by
  refine Eq.trans (valAt2 8 (by decide)) ?_
  simp only [term2,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power8,power9]
  decide +kernel
theorem big142 : (M f 142 : Int) = 379574803169202401318 := by
  refine Eq.trans (valAt3 3 (by decide)) ?_
  simp only [term3,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power3,power4]
  decide +kernel
theorem big145 : (M f 145 : Int) = 1019898628264117409645 := by
  refine Eq.trans (valAt8 3 (by decide)) ?_
  simp only [term8,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power3,power4]
  decide +kernel
theorem big146 : (M f 146 : Int) = 1421967420860226845489 := by
  refine Eq.trans (valAt9 2 (by decide)) ?_
  simp only [term9,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power2,power3]
  decide +kernel
theorem big149 : (M f 149 : Int) = 3816676840381930478164 := by
  refine Eq.trans (valAt17 2 (by decide)) ?_
  simp only [term17,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power2,power3]
  decide +kernel
theorem big150 : (M f 150 : Int) = 5350180578270677836593 := by
  refine Eq.trans (valAt18 3 (by decide)) ?_
  simp only [term18,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power3,power4]
  decide +kernel
theorem big153 : (M f 153 : Int) = 14360321313996645737103 := by
  refine Eq.trans (valAt24 4 (by decide)) ?_
  simp only [term24,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power4,power5]
  decide +kernel
theorem big154 : (M f 154 : Int) = 20130158929589197580692 := by
  refine Eq.trans (valAt0 5 (by decide)) ?_
  simp only [term0,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power5,power6]
  decide +kernel
theorem big156 : (M f 156 : Int) = 38787939221796735454427 := by
  refine Eq.trans (valAt4 3 (by decide)) ?_
  simp only [term4,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power3,power4]
  decide +kernel
theorem big159 : (M f 159 : Int) = 104221264623479130079821 := by
  refine Eq.trans (valAt7 4 (by decide)) ?_
  simp only [term7,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power4,power5]
  decide +kernel
theorem big160 : (M f 160 : Int) = 145307820243641780632880 := by
  refine Eq.trans (valAt10 2 (by decide)) ?_
  simp only [term10,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power2,power3]
  decide +kernel
theorem big163 : (M f 163 : Int) = 390018066685517362260613 := by
  refine Eq.trans (valAt15 3 (by decide)) ?_
  simp only [term15,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power3,power4]
  decide +kernel
theorem big164 : (M f 164 : Int) = 546723537500713214049818 := by
  refine Eq.trans (valAt19 3 (by decide)) ?_
  simp only [term19,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power3,power4]
  decide +kernel
theorem big167 : (M f 167 : Int) = 1467450593872961852558437 := by
  refine Eq.trans (valAt23 5 (by decide)) ?_
  simp only [term23,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power5,power6]
  decide +kernel
theorem big168 : (M f 168 : Int) = 2057057988470764837910416 := by
  refine Eq.trans (valAt1 5 (by decide)) ?_
  simp only [term1,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power5,power6]
  decide +kernel
theorem big170 : (M f 170 : Int) = 3963656745685348614211825 := by
  refine Eq.trans (valAt3 4 (by decide)) ?_
  simp only [term3,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power4,power5]
  decide +kernel
theorem big173 : (M f 173 : Int) = 10650148650696295512011869 := by
  refine Eq.trans (valAt8 4 (by decide)) ?_
  simp only [term8,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power4,power5]
  decide +kernel
theorem big174 : (M f 174 : Int) = 14848696470967854343583352 := by
  refine Eq.trans (valAt11 2 (by decide)) ?_
  simp only [term11,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power2,power3]
  decide +kernel
theorem big177 : (M f 177 : Int) = 39855114044845464023664629 := by
  refine Eq.trans (valAt16 3 (by decide)) ?_
  simp only [term16,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power3,power4]
  decide +kernel
theorem big178 : (M f 178 : Int) = 55868511741693104433139896 := by
  refine Eq.trans (valAt20 3 (by decide)) ?_
  simp only [term20,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power3,power4]
  decide +kernel
theorem big181 : (M f 181 : Int) = 149955645028488919076673903 := by
  refine Eq.trans (valAt24 5 (by decide)) ?_
  simp only [term24,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power5,power6]
  decide +kernel
theorem big182 : (M f 182 : Int) = 210206366613010271388179317 := by
  refine Eq.trans (valAt0 6 (by decide)) ?_
  simp only [term0,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power6,power7]
  decide +kernel
theorem big184 : (M f 184 : Int) = 405037625424984664108624761 := by
  refine Eq.trans (valAt4 4 (by decide)) ?_
  simp only [term4,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power4,power5]
  decide +kernel
theorem big187 : (M f 187 : Int) = 1088315965956647474127717682 := by
  refine Eq.trans (valAt7 5 (by decide)) ?_
  simp only [term7,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power5,power6]
  decide +kernel
theorem big188 : (M f 188 : Int) = 1517356625849816103374862586 := by
  refine Eq.trans (valAt12 2 (by decide)) ?_
  simp only [term12,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power2,power3]
  decide +kernel
theorem big191 : (M f 191 : Int) = 4072709064106745354645960986 := by
  refine Eq.trans (valAt17 3 (by decide)) ?_
  simp only [term17,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power3,power4]
  decide +kernel
theorem big192 : (M f 192 : Int) = 5709084006446979816631137241 := by
  refine Eq.trans (valAt18 4 (by decide)) ?_
  simp only [term18,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power4,power5]
  decide +kernel
theorem big195 : (M f 195 : Int) = 15323647398964293898892073244 := by
  refine Eq.trans (valAt23 6 (by decide)) ?_
  simp only [term23,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power6,power7]
  decide +kernel
theorem big196 : (M f 196 : Int) = 21480540078255914030178741676 := by
  refine Eq.trans (valAt1 6 (by decide)) ?_
  simp only [term1,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power6,power7]
  decide +kernel
theorem big198 : (M f 198 : Int) = 41389930696822651215520746852 := by
  refine Eq.trans (valAt3 5 (by decide)) ?_
  simp only [term3,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power5,power6]
  decide +kernel
theorem big201 : (M f 201 : Int) = 111212686376791543691186374334 := by
  refine Eq.trans (valAt8 5 (by decide)) ?_
  simp only [term8,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power5,power6]
  decide +kernel
theorem big202 : (M f 202 : Int) = 155055437661607896661427549217 := by
  refine Eq.trans (valAt9 3 (by decide)) ?_
  simp only [term9,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power3,power4]
  decide +kernel
theorem big205 : (M f 205 : Int) = 416181449189855357700367196921 := by
  refine Eq.trans (valAt15 4 (by decide)) ?_
  simp only [term15,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power4,power5]
  decide +kernel
theorem big206 : (M f 206 : Int) = 583399112913504869924616419352 := by
  refine Eq.trans (valAt19 4 (by decide)) ?_
  simp only [term19,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power4,power5]
  decide +kernel
theorem big209 : (M f 209 : Int) = 1565890831006551646820444737343 := by
  refine Eq.trans (valAt24 6 (by decide)) ?_
  simp only [term24,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power6,power7]
  decide +kernel
theorem big210 : (M f 210 : Int) = 2195050556689467966829484931355 := by
  refine Eq.trans (valAt0 7 (by decide)) ?_
  simp only [term0,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power7,power8]
  decide +kernel
theorem big212 : (M f 212 : Int) = 4229548702519205010268060067656 := by
  refine Eq.trans (valAt4 5 (by decide)) ?_
  simp only [term4,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power5,power6]
  decide +kernel
theorem big215 : (M f 215 : Int) = 11364587121783782005543258608521 := by
  refine Eq.trans (valAt7 6 (by decide)) ?_
  simp only [term7,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power6,power7]
  decide +kernel
theorem big216 : (M f 216 : Int) = 15844784329592912849472454884074 := by
  refine Eq.trans (valAt10 3 (by decide)) ?_
  simp only [term10,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power3,power4]
  decide +kernel
theorem big219 : (M f 219 : Int) = 42528694269384875422336255592897 := by
  refine Eq.trans (valAt16 4 (by decide)) ?_
  simp only [term16,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power4,power5]
  decide +kernel
theorem big220 : (M f 220 : Int) = 59616310526157830918888327733247 := by
  refine Eq.trans (valAt20 4 (by decide)) ?_
  simp only [term20,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power4,power5]
  decide +kernel
theorem big223 : (M f 223 : Int) = 160015042815205818017613915730132 := by
  refine Eq.trans (valAt23 7 (by decide)) ?_
  simp only [term23,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power7,power8]
  decide +kernel
theorem big224 : (M f 224 : Int) = 224307532718886572726714128000646 := by
  refine Eq.trans (valAt1 7 (by decide)) ?_
  simp only [term1,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power7,power8]
  decide +kernel
theorem big226 : (M f 226 : Int) = 432208557149267415721275192813129 := by
  refine Eq.trans (valAt3 6 (by decide)) ?_
  simp only [term3,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power6,power7]
  decide +kernel
theorem big229 : (M f 229 : Int) = 1161322908890421806964268135923966 := by
  refine Eq.trans (valAt8 6 (by decide)) ?_
  simp only [term8,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power6,power7]
  decide +kernel
theorem big230 : (M f 230 : Int) = 1619144702291698496320483048229350 := by
  refine Eq.trans (valAt11 3 (by decide)) ?_
  simp only [term11,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power3,power4]
  decide +kernel
theorem big233 : (M f 233 : Int) = 4345916522175836026070006184371490 := by
  refine Eq.trans (valAt17 4 (by decide)) ?_
  simp only [term17,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power4,power5]
  decide +kernel
theorem big234 : (M f 234 : Int) = 6092063566910489672332759111488409 := by
  refine Eq.trans (valAt18 5 (by decide)) ?_
  simp only [term18,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power5,power6]
  decide +kernel
theorem big237 : (M f 237 : Int) = 16351595794640054440170173424289645 := by
  refine Eq.trans (valAt24 7 (by decide)) ?_
  simp only [term24,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power7,power8]
  decide +kernel
theorem big238 : (M f 238 : Int) = 22921508154380169422151324003154330 := by
  refine Eq.trans (valAt0 8 (by decide)) ?_
  simp only [term0,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power8,power9]
  decide +kernel
theorem big240 : (M f 240 : Int) = 44166470233996146624197360818360174 := by
  refine Eq.trans (valAt4 6 (by decide)) ?_
  simp only [term4,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power6,power7]
  decide +kernel
theorem big243 : (M f 243 : Int) = 118673110097291769333402074110734540 := by
  refine Eq.trans (valAt7 7 (by decide)) ?_
  simp only [term7,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power7,power8]
  decide +kernel
theorem big244 : (M f 244 : Int) = 165456942306169914856925157825473019 := by
  refine Eq.trans (valAt12 3 (by decide)) ?_
  simp only [term12,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power3,power4]
  decide +kernel
theorem big247 : (M f 247 : Int) = 444099936341489663197737923357404312 := by
  refine Eq.trans (valAt15 5 (by decide)) ?_
  simp only [term15,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power5,power6]
  decide +kernel
theorem big248 : (M f 248 : Int) = 622534977017226334126250175920511865 := by
  refine Eq.trans (valAt19 5 (by decide)) ?_
  simp only [term19,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power5,power6]
  decide +kernel
theorem big251 : (M f 251 : Int) = 1670934684185094531508658503634966088 := by
  refine Eq.trans (valAt23 8 (by decide)) ?_
  simp only [term23,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power8,power9]
  decide +kernel
theorem big252 : (M f 252 : Int) = 2342300009736046554413032447730262105 := by
  refine Eq.trans (valAt1 8 (by decide)) ?_
  simp only [term1,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power8,power9]
  decide +kernel
theorem big254 : (M f 254 : Int) = 4513277353406916438640102637035275210 := by
  refine Eq.trans (valAt3 7 (by decide)) ?_
  simp only [term3,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power7,power8]
  decide +kernel
theorem big257 : (M f 257 : Int) = 12126951903170269015297419216331530803 := by
  refine Eq.trans (valAt8 7 (by decide)) ?_
  simp only [term8,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power7,power8]
  decide +kernel
theorem big258 : (M f 258 : Int) = 16907691893479259550615747645143891808 := by
  refine Eq.trans (valAt9 4 (by decide)) ?_
  simp only [term9,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power4,power5]
  decide +kernel
theorem big261 : (M f 261 : Int) = 45381624900527415922862199157182636437 := by
  refine Eq.trans (valAt16 5 (by decide)) ?_
  simp only [term16,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power5,power6]
  decide +kernel
theorem big262 : (M f 262 : Int) = 63615520973032021247370220431872509553 := by
  refine Eq.trans (valAt20 5 (by decide)) ?_
  simp only [term20,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power5,power6]
  decide +kernel
theorem big265 : (M f 265 : Int) = 170749250035152427433227312293002285741 := by
  refine Eq.trans (valAt24 8 (by decide)) ?_
  simp only [term24,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power8,power9]
  decide +kernel
theorem big266 : (M f 266 : Int) = 239354640133531959930436057466378872356 := by
  refine Eq.trans (valAt0 9 (by decide)) ?_
  simp only [term0,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power9,power10]
  decide +kernel
theorem big272 : (M f 272 : Int) = 1727760957963101869261971309136548966601 := by
  refine Eq.trans (valAt10 4 (by decide)) ?_
  simp only [term10,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power4,power5]
  decide +kernel
theorem big275 : (M f 275 : Int) = 4637451415954526494727632009398176159764 := by
  refine Eq.trans (valAt17 5 (by decide)) ?_
  simp only [term17,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power5,power6]
  decide +kernel
theorem big276 : (M f 276 : Int) = 6500734349193469121739747015575104583593 := by
  refine Eq.trans (valAt18 6 (by decide)) ?_
  simp only [term18,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power6,power7]
  decide +kernel
theorem big286 : (M f 286 : Int) = 176556205700250112593789190856288472443535 := by
  refine Eq.trans (valAt11 4 (by decide)) ?_
  simp only [term11,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power4,power5]
  decide +kernel
theorem big289 : (M f 289 : Int) = 473891265076511203110500746205718466943974 := by
  refine Eq.trans (valAt15 6 (by decide)) ?_
  simp only [term15,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power6,power7]
  decide +kernel
theorem big290 : (M f 290 : Int) = 664296172261142713117821394461888078170073 := by
  refine Eq.trans (valAt19 6 (by decide)) ?_
  simp only [term19,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power6,power7]
  decide +kernel
theorem big300 : (M f 300 : Int) = 18041901935318704595401036865372311115568376 := by
  refine Eq.trans (valAt12 4 (by decide)) ?_
  simp only [term12,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power4,power5]
  decide +kernel
theorem big303 : (M f 303 : Int) = 48425937216981331301520539885760990605540687 := by
  refine Eq.trans (valAt16 6 (by decide)) ?_
  simp only [term16,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power6,power7]
  decide +kernel
theorem big304 : (M f 304 : Int) = 67883008407435620838393216266258446742058705 := by
  refine Eq.trans (valAt20 6 (by decide)) ?_
  simp only [term20,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power6,power7]
  decide +kernel
theorem big314 : (M f 314 : Int) = 1843663462026901130258228178344355229242037882 := by
  refine Eq.trans (valAt9 5 (by decide)) ?_
  simp only [term9,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power5,power6]
  decide +kernel
theorem big317 : (M f 317 : Int) = 4948543195799142850202858520731736203525502442 := by
  refine Eq.trans (valAt17 6 (by decide)) ?_
  simp only [term17,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power6,power7]
  decide +kernel
theorem big318 : (M f 318 : Int) = 6936819784402543577031933597319122808437072881 := by
  refine Eq.trans (valAt18 7 (by decide)) ?_
  simp only [term18,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power7,power8]
  decide +kernel
theorem big328 : (M f 328 : Int) = 188400035284346300093463259422622073069301322507 := by
  refine Eq.trans (valAt10 5 (by decide)) ?_
  simp only [term10,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power5,power6]
  decide +kernel
theorem big331 : (M f 331 : Int) = 505681070269567359699264402717864121896364929351 := by
  refine Eq.trans (valAt15 7 (by decide)) ?_
  simp only [term15,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power7,power8]
  decide +kernel
theorem big332 : (M f 332 : Int) = 708858812391817093332379740220544265176168202514 := by
  refine Eq.trans (valAt19 7 (by decide)) ?_
  simp only [term19,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power7,power8]
  decide +kernel
theorem big342 : (M f 342 : Int) = 19252197608841599413699388124458829179341317706488 := by
  refine Eq.trans (valAt11 5 (by decide)) ?_
  simp only [term11,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power5,power6]
  decide +kernel
theorem big345 : (M f 345 : Int) = 51674469578451326195111711313560032301921727934751 := by
  refine Eq.trans (valAt16 7 (by decide)) ?_
  simp only [term16,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power7,power8]
  decide +kernel
theorem big346 : (M f 346 : Int) = 72436769517260156984521229813406526677642160239006 := by
  refine Eq.trans (valAt20 7 (by decide)) ?_
  simp only [term20,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power7,power8]
  decide +kernel
theorem big356 : (M f 356 : Int) = 1967340994445556255195360549956900633586914093393374 := by
  refine Eq.trans (valAt12 5 (by decide)) ?_
  simp only [term12,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power5,power6]
  decide +kernel
theorem big359 : (M f 359 : Int) = 5280503786291308308067230767333217370337201428204974 := by
  refine Eq.trans (valAt17 7 (by decide)) ?_
  simp only [term17,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power7,power8]
  decide +kernel
theorem big360 : (M f 360 : Int) = 7402158915669059755561494476565028682538962172420643 := by
  refine Eq.trans (valAt18 8 (by decide)) ?_
  simp only [term18,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power8,power9]
  decide +kernel
theorem big370 : (M f 370 : Int) = 201038378426394782034158485525579648931857216805699689 := by
  refine Eq.trans (valAt9 6 (by decide)) ?_
  simp only [term9,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power6,power7]
  decide +kernel
theorem big373 : (M f 373 : Int) = 539603414694063565392109227213478191042991385220773023 := by
  refine Eq.trans (valAt15 8 (by decide)) ?_
  simp only [term15,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power8,power9]
  decide +kernel
theorem big374 : (M f 374 : Int) = 756410825302792953612592261505052040109849151172968988 := by
  refine Eq.trans (valAt19 8 (by decide)) ?_
  simp only [term19,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power8,power9]
  decide +kernel
theorem big384 : (M f 384 : Int) = 20543682927577291276857199893320437787172555662674592146 := by
  refine Eq.trans (valAt10 6 (by decide)) ?_
  simp only [term10,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power6,power7]
  decide +kernel
theorem big387 : (M f 387 : Int) = 55140921573695947097321973125858885953193175441406149749 := by
  refine Eq.trans (valAt16 8 (by decide)) ?_
  simp only [term16,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power8,power9]
  decide +kernel
theorem big388 : (M f 388 : Int) = 77296008252956659522981399845306802734851796870560037581 := by
  refine Eq.trans (valAt20 8 (by decide)) ?_
  simp only [term20,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power8,power9]
  decide +kernel
theorem big398 : (M f 398 : Int) = 2099315123472064874757416864596892868067278753023606165916 := by
  refine Eq.trans (valAt11 6 (by decide)) ?_
  simp only [term11,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power6,power7]
  decide +kernel
theorem big401 : (M f 401 : Int) = 5634733119174861566418983341888259921421514414242512561186 := by
  refine Eq.trans (valAt17 8 (by decide)) ?_
  simp only [term17,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power8,power9]
  decide +kernel
theorem big402 : (M f 402 : Int) = 7898714153713319784796697424527764164135336076393939269091 := by
  refine Eq.trans (valAt18 9 (by decide)) ?_
  simp only [term18,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power9,power10]
  decide +kernel
theorem big412 : (M f 412 : Int) = 214524533073012202052084474267528920332441080316997391804948 := by
  refine Eq.trans (valAt12 6 (by decide)) ?_
  simp only [term12,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power6,power7]
  decide +kernel
theorem big415 : (M f 415 : Int) = 575801354387808671797046388984880303104135390356506213444956 := by
  refine Eq.trans (valAt15 9 (by decide)) ?_
  simp only [term15,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power9,power10]
  decide +kernel
theorem big416 : (M f 416 : Int) = 807152745558301837886625873068279721894513812534435749087427 := by
  refine Eq.trans (valAt19 9 (by decide)) ?_
  simp only [term19,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power9,power10]
  decide +kernel
theorem big426 : (M f 426 : Int) = 21921804294955003905541041375299827194560130954212665597413529 := by
  refine Eq.trans (valAt9 7 (by decide)) ?_
  simp only [term9,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power7,power8]
  decide +kernel
theorem big429 : (M f 429 : Int) = 58839911793974353381031587476070611289841888813432265491465917 := by
  refine Eq.trans (valAt16 9 (by decide)) ?_
  simp only [term16,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power9,power10]
  decide +kernel
theorem big430 : (M f 430 : Int) = 82481216813755136716847529056108683922226848027429032376365177 := by
  refine Eq.trans (valAt20 9 (by decide)) ?_
  simp only [term20,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power9,power10]
  decide +kernel
theorem big440 : (M f 440 : Int) = 2240142405450428862465716160421335697858896995183559719189665270 := by
  refine Eq.trans (valAt10 7 (by decide)) ?_
  simp only [term10,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power7,power8]
  decide +kernel
theorem big443 : (M f 443 : Int) = 6012725037098289453348782495540597287060604709420664349258166710 := by
  refine Eq.trans (valAt17 9 (by decide)) ?_
  simp only [term17,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power9,power10]
  decide +kernel
theorem big444 : (M f 444 : Int) = 8428579552649593742610654916695036522019703820338088443983606569 := by
  refine Eq.trans (valAt18 10 (by decide)) ?_
  simp only [term18,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power10,power11]
  decide +kernel
theorem big454 : (M f 454 : Int) = 228915372529445980688108139737099095175596990511860492916751424202 := by
  refine Eq.trans (valAt11 7 (by decide)) ?_
  simp only [term11,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power7,power8]
  decide +kernel
theorem big457 : (M f 457 : Int) = 614427541943578330172982495009419355496838566707573324919029321502 := by
  refine Eq.trans (valAt15 10 (by decide)) ?_
  simp only [term15,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power10,power11]
  decide +kernel
theorem big458 : (M f 458 : Int) = 861298560080112037443237164204483140039795154074370989665074308255 := by
  refine Eq.trans (valAt19 10 (by decide)) ?_
  simp only [term19,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power10,power11]
  decide +kernel
theorem big468 : (M f 468 : Int) = 23392373472684845377748749642984154983425757297753932422084744013441 := by
  refine Eq.trans (valAt12 7 (by decide)) ?_
  simp only [term12,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power7,power8]
  decide +kernel
theorem big471 : (M f 471 : Int) = 62787039482021203957542641497001330856083827176569379141385645539037 := by
  refine Eq.trans (valAt16 10 (by decide)) ?_
  simp only [term16,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power10,power11]
  decide +kernel
theorem big472 : (M f 472 : Int) = 88014262066598437331153491032668621877563964439955939004581539223413 := by
  refine Eq.trans (valAt20 10 (by decide)) ?_
  simp only [term20,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power10,power11]
  decide +kernel
theorem big482 : (M f 482 : Int) = 2390416731909000508709345643709726697948402633879791181696516757398372 := by
  refine Eq.trans (valAt9 8 (by decide)) ?_
  simp only [term9,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power8,power9]
  decide +kernel
theorem big485 : (M f 485 : Int) = 6416073593391904104511988856651902337199576676388484931102517004554864 := by
  refine Eq.trans (valAt17 10 (by decide)) ?_
  simp only [term17,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power10,power11]
  decide +kernel
theorem big486 : (M f 486 : Int) = 8993989640952542395594764877057149474494082604555409829106753817507833 := by
  refine Eq.trans (valAt18 11 (by decide)) ?_
  simp only [term18,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power11,power12]
  decide +kernel
theorem big496 : (M f 496 : Int) = 244271585303766739677458719523220093561834165943990574477294736508173759 := by
  refine Eq.trans (valAt10 8 (by decide)) ?_
  simp only [term10,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power8,power9]
  decide +kernel
theorem big499 : (M f 499 : Int) = 655644870269900306414589083891108449929950751474685037108410873557576929 := by
  refine Eq.trans (valAt15 11 (by decide)) ?_
  simp only [term15,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power11,power12]
  decide +kernel
theorem big500 : (M f 500 : Int) = 919076610565144276559812487205501253596834109658581212703001686865478298 := by
  refine Eq.trans (valAt19 11 (by decide)) ?_
  simp only [term19,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power11,power12]
  decide +kernel
theorem big510 : (M f 510 : Int) = 24961592089912999829542523974406862508159505996349964923948400131361889255 := by
  refine Eq.trans (valAt11 8 (by decide)) ?_
  simp only [term11,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power8,power9]
  decide +kernel
theorem big513 : (M f 513 : Int) = 66998950316587685541232138212120765646277828575088518773023270830279199977 := by
  refine Eq.trans (valAt16 11 (by decide)) ?_
  simp only [term16,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power11,power12]
  decide +kernel
theorem big514 : (M f 514 : Int) = 93918477762272866065263652106710836651815015464567110380697158590910700140 := by
  refine Eq.trans (valAt20 11 (by decide)) ?_
  simp only [term20,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power11,power12]
  decide +kernel
theorem big524 : (M f 524 : Int) = 2550771834097558252056522341993617966737688903864220518972224984943117030394 := by
  refine Eq.trans (valAt12 8 (by decide)) ?_
  simp only [term12,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power8,power9]
  decide +kernel
theorem big538 : (M f 538 : Int) = 260657931040171024743366241538310900141671735423104141863307004506614265955238 := by
  refine Eq.trans (valAt9 9 (by decide)) ?_
  simp only [term9,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power9,power10]
  decide +kernel
theorem big552 : (M f 552 : Int) = 26636077796499608126646517091914445975119588139427394476722737972630049581057921 := by
  refine Eq.trans (valAt10 9 (by decide)) ?_
  simp only [term10,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power9,power10]
  decide +kernel
theorem big566 : (M f 566 : Int) = 2721883955534959539549264931262915163236512609067402984523928891271181041049094760 := by
  refine Eq.trans (valAt11 9 (by decide)) ?_
  simp only [term11,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power9,power10]
  decide +kernel
theorem big580 : (M f 580 : Int) = 278143513620922405270092801339818193211607107849626647125189862810776641976758042186 := by
  refine Eq.trans (valAt12 9 (by decide)) ?_
  simp only [term12,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power9,power10]
  decide +kernel
theorem big594 : (M f 594 : Int) = 28422892170723402600645656806311276325458850483874651855716424257138011031898206834337 := by
  refine Eq.trans (valAt9 10 (by decide)) ?_
  simp only [term9,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power10,power11]
  decide +kernel
theorem big608 : (M f 608 : Int) = 2904474703837929443188625057760183585529423520988765690239875743590420437899530318378732 := by
  refine Eq.trans (valAt10 10 (by decide)) ?_
  simp only [term10,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power10,power11]
  decide +kernel
theorem big622 : (M f 622 : Int) = 296802072588650311154980164818345301182772809499557666291354125392804800077542556704315568 := by
  refine Eq.trans (valAt11 10 (by decide)) ?_
  simp only [term11,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power10,power11]
  decide +kernel
theorem big636 : (M f 636 : Int) = 30329570499104604628580906377808002746902109020886211790909816521359897355035783926187948014 := by
  refine Eq.trans (valAt12 10 (by decide)) ?_
  simp only [term12,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power10,power11]
  decide +kernel
theorem big650 : (M f 650 : Int) = 3099314093857620138847413670374059653448131140787000489022553599533011191507241459595490003809 := by
  refine Eq.trans (valAt9 11 (by decide)) ?_
  simp only [term9,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power11,power12]
  decide +kernel
theorem big664 : (M f 664 : Int) = 316712294117981780767422548277290780405922052236449857327877025498080039251977931599560408748826 := by
  refine Eq.trans (valAt10 11 (by decide)) ?_
  simp only [term10,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power11,power12]
  decide +kernel
theorem big678 : (M f 678 : Int) = 32364153553932440052124815806991399272409825733720406714778481834070515995300756199996899939812406 := by
  refine Eq.trans (valAt11 11 (by decide)) ?_
  simp only [term11,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power11,power12]
  decide +kernel
theorem big692 : (M f 692 : Int) = 3307223794957342695185298807983575532928367123292907444188963788155427091463458826749896706346722743 := by
  refine Eq.trans (valAt12 11 (by decide)) ?_
  simp only [term12,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power11,power12]
  decide +kernel
theorem big706 : (M f 706 : Int) = 337958142847924023061540185341316852018379493332197870153314410876035701174289291006351568184420729544 := by
  refine Eq.trans (valAt9 12 (by decide)) ?_
  simp only [term9,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power12,power13]
  decide +kernel
theorem big720 : (M f 720 : Int) = 34535221502508268864078311414316769576596123881635841993401688519943202638251570268442414379027124943085 := by
  refine Eq.trans (valAt10 12 (by decide)) ?_
  simp only [term10,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power12,power13]
  decide +kernel
theorem big734 : (M f 734 : Int) = 3529080596125768956428653425665360090798766832391495500654445994849316791994773094392083239028083683138127 := by
  refine Eq.trans (valAt11 12 (by decide)) ?_
  simp only [term11,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power12,power13]
  decide +kernel
theorem big748 : (M f 748 : Int) = 360629215974388864120455864539706506740103473040704383707435894493223567809562288418022089880038982770263996 := by
  refine Eq.trans (valAt12 12 (by decide)) ?_
  simp only [term12,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power12,power13]
  decide +kernel
theorem big762 : (M f 762 : Int) = 36851930091105116689292239891919587801644105421586833495515971767970746226255473991715380271915668587472091202 := by
  refine Eq.trans (valAt9 13 (by decide)) ?_
  simp only [term9,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power13,power14]
  decide +kernel
theorem big776 : (M f 776 : Int) = 3765820103538548869044059300764695789913772904830350916942415921025456966840684616626574915495282518668768315719 := by
  refine Eq.trans (valAt10 13 (by decide)) ?_
  simp only [term10,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power13,power14]
  decide +kernel
theorem big790 : (M f 790 : Int) = 384821121096124783215190972523663114136356648750874397324720834667218455338154836725474506957784783873179751930960 := by
  refine Eq.trans (valAt11 13 (by decide)) ?_
  simp only [term11,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power13,power14]
  decide +kernel
theorem big804 : (M f 804 : Int) = 39324049256237244220150702540216605708242678915326390916125563043612786841591443852580218673202458384389231480723294 := by
  refine Eq.trans (valAt12 13 (by decide)) ?_
  simp only [term12,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power13,power14]
  decide +kernel
theorem big818 : (M f 818 : Int) = 4018440686161561336217530554982444688928440021361649573608136014346428648977321262293128499103405828511487043421851193 := by
  refine Eq.trans (valAt9 14 (by decide)) ?_
  simp only [term9,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power14,power15]
  decide +kernel
theorem big832 : (M f 832 : Int) = 410635879407494222484916354043326645576203001950186145731899168593768751100915602880799041765749916526243109923026799966 := by
  refine Eq.trans (valAt10 14 (by decide)) ?_
  simp only [term10,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power14,power15]
  decide +kernel
theorem big846 : (M f 846 : Int) = 41962004326069751562284549581101696629166649515915367433753098289561277360303623112457887980109013659768475753306349951060 := by
  refine Eq.trans (valAt11 14 (by decide)) ?_
  simp only [term11,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power14,power15]
  decide +kernel
theorem big860 : (M f 860 : Int) = 4288007686035048552010396766998436084291864164209902522117787203803665999725262400614513712006898645894386274759862582582696 := by
  refine Eq.trans (valAt12 14 (by decide)) ?_
  simp only [term12,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power14,power15]
  decide +kernel
theorem big874 : (M f 874 : Int) = 438182355938425618971623734301961773186131031553630564726155302211041246436122228335009543097465862727753425710680964797673817 := by
  refine Eq.trans (valAt9 15 (by decide)) ?_
  simp only [term9,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power15,power16]
  decide +kernel
theorem big888 : (M f 888 : Int) = 44776919985721255794011943985990773798572921838762142153169565689044635534922113691144336879462868273307508268333699769477814982 := by
  refine Eq.trans (valAt10 15 (by decide)) ?_
  simp only [term10,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power15,power16]
  decide +kernel
theorem big902 : (M f 902 : Int) = 4575657910994086055457137471006753919313067136128047282471537215142276412923078561594473705320769409563329015288005642829918336298 := by
  refine Eq.trans (valAt11 15 (by decide)) ?_
  simp only [term11,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power15,power16]
  decide +kernel
theorem big916 : (M f 916 : Int) = 467576718655931937906801139786592723526027142916730422482721317140562325431023277303020264028813203990650524516694646260783195783629 := by
  refine Eq.trans (valAt12 15 (by decide)) ?_
  simp only [term12,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power15,power16]
  decide +kernel
theorem big930 : (M f 930 : Int) = 47780667191868466183053368999869476155453612536989316007621916694344954999149523515622758257386150912016913315578848947764754952290604 := by
  refine Eq.trans (valAt9 16 (by decide)) ?_
  simp only [term9,val,play_cat,play_ys,play,mat,init,Nat.reduceAdd,power16,power17]
  decide +kernel
end Trip.A486