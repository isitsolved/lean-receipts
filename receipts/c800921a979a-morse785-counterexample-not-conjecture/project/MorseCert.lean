import MorseBase
namespace Morse785
set_option maxHeartbeats 800000
private def v0 : Row := ⟨[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],rfl⟩
private theorem s0 : row 0 = v0 := by unfold row; decide
private def v1 : Row := ⟨[1,0,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],rfl⟩
private theorem s1 : row 2 = v1 := pair_step 0 v0 v1 s0 (by decide)
private def v2 : Row := ⟨[10,0,315,0,11025,0,0,0,0,0,0,0,0,0,0,0,0,0],rfl⟩
private theorem s2 : row 4 = v2 := pair_step 2 v1 v2 s1 (by decide)
private def v3 : Row := ⟨[325,0,21825,0,1819125,0,634150,0,0,0,0,0,0,0,0,0,0,0],rfl⟩
private theorem s3 : row 6 = v3 := pair_step 4 v2 v3 s2 (by decide)
private def v4 : Row := ⟨[22150,0,2564100,0,184150,0,5335125,0,2225625,0,0,0,0,0,0,0,0,0],rfl⟩
private theorem s4 : row 8 = v4 := pair_step 6 v3 v4 s3 (by decide)
private def v5 : Row := ⟨[2586250,0,9437900,0,6234625,0,4656650,0,8193125,0,9730625,0,0,0,0,0,0,0],rfl⟩
private theorem s5 : row 10 = v5 := pair_step 8 v4 v5 s4 (by decide)
private def v6 : Row := ⟨[2258525,0,8602600,0,3538525,0,3243750,0,1050625,0,6374375,0,8713125,0,0,0,0,0],rfl⟩
private theorem s6 : row 12 = v6 := pair_step 10 v5 v6 s5 (by decide)
private def v7 : Row := ⟨[1095500,0,3853650,0,5343250,0,7587275,0,3270625,0,5055000,0,7375000,0,5468750,0,0,0],rfl⟩
private theorem s7 : row 14 = v7 := pair_step 12 v6 v7 s6 (by decide)
private def v8 : Row := ⟨[4949150,0,9508100,0,3009150,0,2461125,0,6741250,0,9083125,0,8910625,0,1953125,0,5468750,0],rfl⟩
private theorem s8 : row 16 = v8 := pair_step 14 v7 v8 s7 (by decide)
private def v9 : Row := ⟨[4691625,0,9498775,0,57500,0,8068525,0,7582500,0,5745000,0,618750,0,6640625,0,1953125,0],rfl⟩
private theorem s9 : row 18 = v9 := pair_step 16 v8 v9 s8 (by decide)
private def v10 : Row := ⟨[4424775,0,3912350,0,1152275,0,856000,0,5688125,0,8923125,0,8951875,0,1953125,0,6640625,0],rfl⟩
private theorem s10 : row 20 = v10 := pair_step 18 v9 v10 s9 (by decide)
private def v11 : Row := ⟨[8337125,0,7979525,0,1874250,0,4406650,0,3503750,0,5988125,0,7137500,0,3515625,0,1953125,0],rfl⟩
private theorem s11 : row 22 = v11 := pair_step 20 v10 v11 s10 (by decide)
private def v12 : Row := ⟨[6551025,0,6415350,0,3446025,0,2519000,0,4547500,0,785000,0,8571250,0,5859375,0,3515625,0],rfl⟩
private theorem s12 : row 24 = v12 := pair_step 22 v11 v12 s11 (by decide)
private def v13 : Row := ⟨[3200750,0,7089650,0,8524750,0,7595400,0,7940625,0,5909375,0,1603125,0,5859375,0,5859375,0],rfl⟩
private theorem s13 : row 26 = v13 := pair_step 24 v12 v13 s12 (by decide)
private def v14 : Row := ⟨[524775,0,4942100,0,5712275,0,9728250,0,2085000,0,4559375,0,8596875,0,0,0,5859375,0],rfl⟩
private theorem s14 : row 28 = v14 := pair_step 26 v13 v14 s13 (by decide)
private def v15 : Row := ⟨[5466875,0,2685400,0,9521500,0,691025,0,6627500,0,9540000,0,8375000,0,3906250,0,0,0],rfl⟩
private theorem s15 : row 30 = v15 := pair_step 28 v14 v15 s14 (by decide)
private def v16 : Row := ⟨[8152275,0,3542600,0,6616650,0,1855625,0,4800625,0,8105625,0,1575625,0,0,0,3906250,0],rfl⟩
private theorem s16 : row 32 = v16 := pair_step 30 v15 v16 s15 (by decide)
private def v17 : Row := ⟨[1929250,0,5123025,0,6392625,0,2093525,0,8423750,0,2942500,0,7750000,0,7421875,0,0,0],rfl⟩
private theorem s17 : row 34 = v17 := pair_step 32 v16 v17 s16 (by decide)
private def v18 : Row := ⟨[7052275,0,2626225,0,9231025,0,7944875,0,3491250,0,7876875,0,3413750,0,1953125,0,7421875,0],rfl⟩
private theorem s18 : row 36 = v18 := pair_step 34 v17 v18 s17 (by decide)
private def v19 : Row := ⟨[9678500,0,5743150,0,1275625,0,7343525,0,1250,0,2648125,0,6275000,0,6640625,0,1953125,0],rfl⟩
private theorem s19 : row 38 = v19 := pair_step 36 v18 v19 s18 (by decide)
private def v20 : Row := ⟨[5656025,0,446100,0,1502275,0,3117875,0,2547500,0,4623125,0,6892500,0,1953125,0,6640625,0],rfl⟩
private theorem s20 : row 40 = v20 := pair_step 38 v19 v20 s19 (by decide)
private def v21 : Row := ⟨[6102125,0,8980150,0,2698625,0,5528525,0,7953750,0,578750,0,5496875,0,1562500,0,1953125,0],rfl⟩
private theorem s21 : row 42 = v21 := pair_step 40 v20 v21 s20 (by decide)
private def v22 : Row := ⟨[5316650,0,1614725,0,9377275,0,3809000,0,4328750,0,3000625,0,3543125,0,5859375,0,1562500,0],rfl⟩
private theorem s22 : row 44 = v22 := pair_step 42 v21 v22 s21 (by decide)
private def v23 : Row := ⟨[6931375,0,4705900,0,7533500,0,7798525,0,4656250,0,765625,0,5868750,0,1953125,0,5859375,0],rfl⟩
private theorem s23 : row 46 = v23 := pair_step 44 v22 v23 s22 (by decide)
private def v24 : Row := ⟨[1871650,0,5307100,0,3834150,0,8312000,0,7210000,0,5321875,0,5521875,0,0,0,1953125,0],rfl⟩
private theorem s24 : row 48 = v24 := pair_step 46 v23 v24 s23 (by decide)
private def v25 : Row := ⟨[7178750,0,5807900,0,5995875,0,5959775,0,9436875,0,1380625,0,6750000,0,7812500,0,0,0],rfl⟩
private theorem s25 : row 50 = v25 := pair_step 48 v24 v25 s24 (by decide)
private def v26 : Row := ⟨[3221025,0,4401350,0,9476025,0,5295625,0,7535000,0,9211875,0,8891250,0,0,0,7812500,0],rfl⟩
private theorem s26 : row 52 = v26 := pair_step 50 v25 v26 s25 (by decide)
private def v27 : Row := ⟨[7622375,0,2564275,0,7738875,0,3724775,0,4201875,0,205000,0,2500000,0,9375000,0,0,0],rfl⟩
private theorem s27 : row 54 = v27 := pair_step 52 v26 v27 s26 (by decide)
private def v28 : Row := ⟨[421025,0,7275600,0,624775,0,9272375,0,5475625,0,9170625,0,5729375,0,1953125,0,9375000,0],rfl⟩
private theorem s28 : row 56 = v28 := pair_step 54 v27 v28 s27 (by decide)
private def v29 : Row := ⟨[7696625,0,7643775,0,8962500,0,9290400,0,5310625,0,4004375,0,3962500,0,6640625,0,1953125,0],rfl⟩
private theorem s29 : row 58 = v29 := pair_step 56 v28 v29 s28 (by decide)
private def v30 : Row := ⟨[5574775,0,6089225,0,930400,0,3879750,0,5031875,0,2041875,0,6005000,0,1953125,0,6640625,0],rfl⟩
private theorem s30 : row 60 = v30 := pair_step 58 v29 v30 s29 (by decide)
private def v31 : Row := ⟨[1898375,0,4230775,0,6007375,0,4869150,0,8497500,0,2747500,0,7215625,0,9375000,0,1953125,0],rfl⟩
private theorem s31 : row 62 = v31 := pair_step 60 v30 v31 s30 (by decide)
private def v32 : Row := ⟨[6129150,0,923475,0,1730400,0,5864625,0,8172500,0,6153750,0,858750,0,5859375,0,9375000,0],rfl⟩
private theorem s32 : row 64 = v32 := pair_step 62 v31 v32 s31 (by decide)
private def v33 : Row := ⟨[7052625,0,400275,0,4651625,0,6454775,0,2153125,0,6325000,0,7243750,0,7812500,0,5859375,0],rfl⟩
private theorem s33 : row 66 = v33 := pair_step 64 v32 v33 s32 (by decide)
private def v34 : Row := ⟨[7452900,0,3609600,0,7752900,0,3677000,0,3116250,0,6240625,0,4009375,0,0,0,7812500,0],rfl⟩
private theorem s34 : row 68 = v34 := pair_step 66 v33 v34 s33 (by decide)
private def v35 : Row := ⟨[1296875,0,2242900,0,3626500,0,4837900,0,136875,0,7049375,0,7703125,0,1953125,0,0,0],rfl⟩
private theorem s35 : row 70 = v35 := pair_step 68 v34 v35 s34 (by decide)
private def v36 : Row := ⟨[3539775,0,3666350,0,1179150,0,3095000,0,5347500,0,9693125,0,5269375,0,0,0,1953125,0],rfl⟩
private theorem s36 : row 72 = v36 := pair_step 70 v35 v36 s35 (by decide)
private def v37 : Row := ⟨[7206125,0,1443025,0,8991375,0,8574775,0,6230000,0,4655000,0,7250000,0,1562500,0,0,0],rfl⟩
private theorem s37 : row 74 = v37 := pair_step 72 v36 v37 s36 (by decide)
private def v38 : Row := ⟨[8649150,0,5721850,0,5706025,0,2146750,0,4881875,0,9058125,0,2185625,0,1953125,0,1562500,0],rfl⟩
private theorem s38 : row 76 = v38 := pair_step 74 v37 v38 s37 (by decide)
private def v39 : Row := ⟨[4605375,0,4653775,0,9055625,0,9221650,0,7885625,0,5907500,0,1493750,0,6640625,0,1953125,0],rfl⟩
private theorem s39 : row 78 = v39 := pair_step 76 v38 v39 s38 (by decide)
private def v40 : Row := ⟨[9259150,0,3654225,0,2561650,0,797875,0,5328750,0,7038750,0,2383125,0,1953125,0,6640625,0],rfl⟩
private theorem s40 : row 80 = v40 := pair_step 78 v39 v40 s39 (by decide)
private def v41 : Row := ⟨[3147750,0,5059525,0,5550500,0,1647275,0,9041250,0,8588125,0,575000,0,7421875,0,1953125,0],rfl⟩
private theorem s41 : row 82 = v41 := pair_step 80 v40 v41 s40 (by decide)
private def v42 : Row := ⟨[8207275,0,825975,0,7067900,0,4389000,0,8266250,0,6338125,0,6377500,0,5859375,0,7421875,0],rfl⟩
private theorem s42 : row 84 = v42 := pair_step 82 v41 v42 s41 (by decide)
private def v43 : Row := ⟨[9033250,0,1594650,0,1441625,0,6689150,0,4337500,0,8915625,0,3775000,0,3906250,0,5859375,0],rfl⟩
private theorem s43 : row 86 = v43 := pair_step 84 v42 v43 s42 (by decide)
private def v44 : Row := ⟨[862275,0,240225,0,8874775,0,9104500,0,1522500,0,3409375,0,153125,0,0,0,3906250,0],rfl⟩
private theorem s44 : row 88 = v44 := pair_step 86 v43 v44 s43 (by decide)
private def v45 : Row := ⟨[1102500,0,5271650,0,2022750,0,4356650,0,2165000,0,3108750,0,9281250,0,5859375,0,0,0],rfl⟩
private theorem s45 : row 90 = v45 := pair_step 88 v44 v45 s44 (by decide)
private def v46 : Row := ⟨[6374150,0,5634475,0,6335400,0,6581875,0,191250,0,5643125,0,6335000,0,0,0,5859375,0],rfl⟩
private theorem s46 : row 92 = v46 := pair_step 90 v45 v46 s45 (by decide)
private def v47 : Row := ⟨[2243000,0,1368650,0,7806375,0,8049775,0,8648750,0,2620625,0,515625,0,3515625,0,0,0],rfl⟩
private theorem s47 : row 94 = v47 := pair_step 92 v46 v47 s46 (by decide)
private def v48 : Row := ⟨[3611650,0,6168100,0,4162275,0,5708625,0,3663125,0,3633125,0,8407500,0,1953125,0,3515625,0],rfl⟩
private theorem s48 : row 96 = v48 := pair_step 94 v47 v48 s47 (by decide)
private def v49 : Row := ⟨[14125,0,2241900,0,7023750,0,2449775,0,1866875,0,4451250,0,6681250,0,6640625,0,1953125,0],rfl⟩
private theorem s49 : row 98 = v49 := pair_step 96 v48 v49 s48 (by decide)
private def v50 : Row := ⟨[2256025,0,5250475,0,9521025,0,1294125,0,5391250,0,5941875,0,1886250,0,1953125,0,6640625,0],rfl⟩
private theorem s50 : row 100 = v50 := pair_step 98 v49 v50 s49 (by decide)
private def v51 : Row := ⟨[7506500,0,3263275,0,4843625,0,4847275,0,3725625,0,4428750,0,3153125,0,5468750,0,1953125,0],rfl⟩
private theorem s51 : row 102 = v51 := pair_step 100 v50 v51 s50 (by decide)
private def v52 : Row := ⟨[1004150,0,7572225,0,3124150,0,4850875,0,6563125,0,9413125,0,6427500,0,5859375,0,5468750,0],rfl⟩
private theorem s52 : row 104 = v52 := pair_step 102 v51 v52 s51 (by decide)
private def v53 : Row := ⟨[8576375,0,5945275,0,9231625,0,1861025,0,5350000,0,4631250,0,3275000,0,0,0,5859375,0],rfl⟩
private theorem s53 : row 106 = v53 := pair_step 104 v52 v53 s52 (by decide)
private def v54 : Row := ⟨[4756025,0,5355225,0,8371650,0,8578875,0,4381875,0,2687500,0,9578125,0,0,0,0,0],rfl⟩
private theorem s54 : row 108 = v54 := pair_step 106 v53 v54 s53 (by decide)
private def v55 : Row := ⟨[345625,0,8644150,0,794000,0,1781650,0,9661875,0,5183750,0,9531250,0,0,0,0,0],rfl⟩
private theorem s55 : row 110 = v55 := pair_step 108 v54 v55 s54 (by decide)
private def v56 : Row := ⟨[8989775,0,4836975,0,726025,0,7553125,0,3785000,0,2921250,0,8181875,0,0,0,0,0],rfl⟩
private theorem s56 : row 112 = v56 := pair_step 110 v55 v56 s55 (by decide)
private def v57 : Row := ⟨[4061125,0,1950525,0,1840125,0,3321650,0,5598750,0,9726875,0,9640625,0,5468750,0,0,0],rfl⟩
private theorem s57 : row 114 = v57 := pair_step 112 v56 v57 s56 (by decide)
private def v58 : Row := ⟨[6011650,0,7051850,0,4977900,0,36125,0,3772500,0,8520625,0,957500,0,1953125,0,5468750,0],rfl⟩
private theorem s58 : row 116 = v58 := pair_step 114 v57 v58 s57 (by decide)
private def v59 : Row := ⟨[3297875,0,5876900,0,8335625,0,3818525,0,926250,0,5495000,0,7806250,0,6640625,0,1953125,0],rfl⟩
private theorem s59 : row 118 = v59 := pair_step 116 v58 v59 s58 (by decide)
private def v60 : Row := ⟨[9174775,0,3456100,0,5402275,0,3024750,0,7172500,0,4610625,0,608125,0,1953125,0,6640625,0],rfl⟩
private theorem s60 : row 120 = v60 := pair_step 118 v59 v60 s59 (by decide)
private def v61 : Row := ⟨[2865250,0,404525,0,7402375,0,3922275,0,6222500,0,5894375,0,3231250,0,3515625,0,1953125,0],rfl⟩
private theorem s61 : row 122 = v61 := pair_step 120 v60 v61 s60 (by decide)
private def v62 : Row := ⟨[3269775,0,7880975,0,6696025,0,2953375,0,5016250,0,1706875,0,6868125,0,5859375,0,3515625,0],rfl⟩
private theorem s62 : row 124 = v62 := pair_step 122 v61 v62 s61 (by decide)
private def v63 : Row := ⟨[1385125,0,1342775,0,287250,0,4861025,0,9096875,0,9096875,0,3790625,0,5859375,0,5859375,0],rfl⟩
private theorem s63 : row 126 = v63 := pair_step 124 v62 v63 s62 (by decide)
private def v64 : Row := ⟨[2727900,0,9579600,0,7415400,0,5615750,0,3881875,0,168750,0,8846875,0,0,0,5859375,0],rfl⟩
private theorem s64 : row 128 = v64 := pair_step 126 v63 v64 s63 (by decide)
private def v65 : Row := ⟨[2541875,0,6110400,0,9315250,0,4144150,0,7002500,0,9368125,0,6500000,0,3906250,0,0,0],rfl⟩
private theorem s65 : row 130 = v65 := pair_step 128 v64 v65 s64 (by decide)
private def v66 : Row := ⟨[8652275,0,5570725,0,8960400,0,7571250,0,8316250,0,7386875,0,6903750,0,0,0,3906250,0],rfl⟩
private theorem s66 : row 132 = v66 := pair_step 130 v65 v66 s65 (by decide)
private def v67 : Row := ⟨[4457375,0,2798025,0,8280125,0,5327900,0,986250,0,2536250,0,3375000,0,7421875,0,0,0],rfl⟩
private theorem s67 : row 134 = v67 := pair_step 132 v66 v67 s66 (by decide)
private def v68 : Row := ⟨[7255400,0,6810600,0,7371650,0,4269875,0,7163125,0,283125,0,5226250,0,1953125,0,7421875,0],rfl⟩
private theorem s68 : row 136 = v68 := pair_step 134 v67 v68 s67 (by decide)
private def v69 : Row := ⟨[4300375,0,1496275,0,8694375,0,8640400,0,8970000,0,5132500,0,2915625,0,6640625,0,1953125,0],rfl⟩
private theorem s69 : row 138 = v69 := pair_step 136 v68 v69 s68 (by decide)
private def v70 : Row := ⟨[5796650,0,614850,0,3096025,0,3646000,0,2860000,0,8904375,0,4408125,0,1953125,0,6640625,0],rfl⟩
private theorem s70 : row 140 = v70 := pair_step 138 v69 v70 s69 (by decide)
private def v71 : Row := ⟨[6411500,0,7811400,0,6976750,0,7856650,0,906875,0,9078750,0,8621875,0,1562500,0,1953125,0],rfl⟩
private theorem s71 : row 142 = v71 := pair_step 140 v70 v71 s70 (by decide)
private def v72 : Row := ⟨[4457275,0,8002225,0,5283525,0,4165250,0,5578750,0,8610000,0,3793125,0,5859375,0,1562500,0],rfl⟩
private theorem s72 : row 144 = v72 := pair_step 142 v71 v72 s71 (by decide)
private def v73 : Row := ⟨[2693875,0,4974650,0,5467875,0,9048525,0,9718750,0,8640625,0,3368750,0,1953125,0,5859375,0],rfl⟩
private theorem s73 : row 146 = v73 := pair_step 144 v72 v73 s72 (by decide)
private def v74 : Row := ⟨[7668525,0,3538350,0,7177900,0,3730750,0,1975625,0,1712500,0,3818750,0,0,0,1953125,0],rfl⟩
private theorem s74 : row 148 = v74 := pair_step 146 v73 v74 s73 (by decide)
private def v75 : Row := ⟨[1441250,0,1186025,0,7664625,0,8709775,0,7858750,0,1990000,0,8000000,0,7812500,0,0,0],rfl⟩
private theorem s75 : row 150 = v75 := pair_step 148 v74 v75 s74 (by decide)
private def v76 : Row := ⟨[2627275,0,2366975,0,6819775,0,8198750,0,5972500,0,5368125,0,8360000,0,0,0,7812500,0],rfl⟩
private theorem s76 : row 152 = v76 := pair_step 150 v75 v76 s75 (by decide)
private def v77 : Row := ⟨[4994250,0,3520525,0,5251375,0,5474775,0,8483125,0,6439375,0,9062500,0,9375000,0,0,0],rfl⟩
private theorem s77 : row 154 = v77 := pair_step 152 v76 v77 s76 (by decide)
private def v78 : Row := ⟨[8514775,0,3881850,0,796650,0,8253625,0,6022500,0,4311250,0,7541875,0,1953125,0,9375000,0],rfl⟩
private theorem s78 : row 156 = v78 := pair_step 154 v77 v78 s77 (by decide)
private def v79 : Row := ⟨[2631000,0,4334400,0,3803125,0,2462275,0,607500,0,9223125,0,9587500,0,6640625,0,1953125,0],rfl⟩
private theorem s79 : row 158 = v79 := pair_step 156 v78 v79 s78 (by decide)
private def v80 : Row := ⟨[6965400,0,8836100,0,5727275,0,814125,0,4172500,0,5151250,0,9380000,0,1953125,0,6640625,0],rfl⟩
private theorem s80 : row 160 = v80 := pair_step 158 v79 v80 s79 (by decide)
private def v81 : Row := ⟨[6035875,0,7515150,0,7082375,0,6103525,0,1450625,0,310000,0,7606250,0,9375000,0,1953125,0],rfl⟩
private theorem s81 : row 162 = v81 := pair_step 160 v80 v81 s80 (by decide)
private def v82 : Row := ⟨[3785400,0,4420350,0,5917900,0,4189625,0,438125,0,6685000,0,3061875,0,5859375,0,9375000,0],rfl⟩
private theorem s82 : row 164 = v82 := pair_step 162 v81 v82 s81 (by decide)
private def v83 : Row := ⟨[8205750,0,4731525,0,6804750,0,7782900,0,1356250,0,9121875,0,56250,0,7812500,0,5859375,0],rfl⟩
private theorem s83 : row 166 = v83 := pair_step 164 v82 v83 s82 (by decide)
private def v84 : Row := ⟨[3171650,0,7153350,0,8831025,0,6439500,0,616250,0,3412500,0,353125,0,0,0,7812500,0],rfl⟩
private theorem s84 : row 168 = v84 := pair_step 166 v83 v84 s83 (by decide)
private def v85 : Row := ⟨[559375,0,7152275,0,5217125,0,2978525,0,6371250,0,8440000,0,2312500,0,1953125,0,0,0],rfl⟩
private theorem s85 : row 170 = v85 := pair_step 168 v84 v85 s84 (by decide)
private def v86 : Row := ⟨[7711650,0,9288225,0,9147900,0,1232500,0,8472500,0,2724375,0,8644375,0,0,0,1953125,0],rfl⟩
private theorem s86 : row 172 = v86 := pair_step 170 v85 v86 s85 (by decide)
private def v87 : Row := ⟨[7234250,0,3727400,0,175750,0,4934150,0,2698750,0,7764375,0,5218750,0,1562500,0,0,0],rfl⟩
private theorem s87 : row 174 = v87 := pair_step 172 v86 v87 s86 (by decide)
private def v88 : Row := ⟨[1196025,0,6468725,0,4002900,0,1831125,0,2303750,0,6933125,0,3998125,0,1953125,0,1562500,0],rfl⟩
private theorem s88 : row 176 = v88 := pair_step 174 v87 v88 s87 (by decide)
private def v89 : Row := ⟨[7664750,0,328775,0,8896250,0,127900,0,9041875,0,4095000,0,6337500,0,6640625,0,1953125,0],rfl⟩
private theorem s89 : row 178 = v89 := pair_step 176 v88 v89 s88 (by decide)
private def v90 : Row := ⟨[7993525,0,1166725,0,6655400,0,1951000,0,3297500,0,8976250,0,1851875,0,1953125,0,6640625,0],rfl⟩
private theorem s90 : row 180 = v90 := pair_step 178 v89 v90 s89 (by decide)
private def v91 : Row := ⟨[9160250,0,1078275,0,1469250,0,7647275,0,1994375,0,4978750,0,7996875,0,7421875,0,1953125,0],rfl⟩
private theorem s91 : row 182 = v91 := pair_step 180 v90 v91 s90 (by decide)
private def v92 : Row := ⟨[472900,0,3385350,0,5864775,0,8495250,0,1313125,0,1791250,0,768125,0,5859375,0,7421875,0],rfl⟩
private theorem s92 : row 184 = v92 := pair_step 182 v91 v92 s91 (by decide)
private def v93 : Row := ⟨[3858250,0,8035275,0,5860375,0,4189150,0,7446875,0,6634375,0,1665625,0,3906250,0,5859375,0],rfl⟩
private theorem s93 : row 186 = v93 := pair_step 184 v92 v93 s92 (by decide)
private def v94 : Row := ⟨[2127900,0,1283975,0,3781025,0,7492000,0,1756875,0,1362500,0,4309375,0,0,0,3906250,0],rfl⟩
private theorem s94 : row 188 = v94 := pair_step 186 v93 v94 s93 (by decide)
private def v95 : Row := ⟨[3411875,0,7993525,0,1582125,0,3747275,0,6446250,0,5280625,0,7015625,0,5859375,0,0,0],rfl⟩
private theorem s95 : row 190 = v95 := pair_step 188 v94 v95 s94 (by decide)
private def v96 : Row := ⟨[1639775,0,1334475,0,1491650,0,7766250,0,8003750,0,5315000,0,3850625,0,0,0,5859375,0],rfl⟩
private theorem s96 : row 192 = v96 := pair_step 190 v95 v96 s95 (by decide)
private def v97 : Row := ⟨[2974250,0,3028025,0,475125,0,4877900,0,7070625,0,2605000,0,9421875,0,3515625,0,0,0],rfl⟩
private theorem s97 : row 194 = v97 := pair_step 192 v96 v97 s96 (by decide)
private def v98 : Row := ⟨[6002275,0,3243100,0,6443525,0,4143000,0,7725625,0,4242500,0,454375,0,1953125,0,3515625,0],rfl⟩
private theorem s98 : row 196 = v98 := pair_step 194 v97 v98 s97 (by decide)
private def v99 : Row := ⟨[9245375,0,4713775,0,145625,0,6715400,0,8882500,0,5373125,0,978125,0,6640625,0,1953125,0],rfl⟩
private theorem s99 : row 198 = v99 := pair_step 196 v98 v99 s98 (by decide)
private def v100 : Row := ⟨[4193525,0,9247350,0,9005400,0,4712875,0,2188125,0,6707500,0,7214375,0,1953125,0,6640625,0],rfl⟩
private theorem s100 : row 200 = v100 := pair_step 198 v99 v100 s99 (by decide)
private def v101 : Row := ⟨[3675250,0,9594525,0,3418625,0,1941025,0,6444375,0,9413125,0,7840625,0,5468750,0,1953125,0],rfl⟩
private theorem s101 : row 202 = v101 := pair_step 200 v100 v101 s100 (by decide)
private def v102 : Row := ⟨[3504150,0,1381600,0,2389775,0,3019625,0,391250,0,9553750,0,2771250,0,5859375,0,5468750,0],rfl⟩
private theorem s102 : row 204 = v102 := pair_step 202 v101 v102 s101 (by decide)
private def v103 : Row := ⟨[4885750,0,2776525,0,4197250,0,1392275,0,2600000,0,7037500,0,6243750,0,0,0,5859375,0],rfl⟩
private theorem s103 : row 206 = v103 := pair_step 204 v102 v103 s102 (by decide)
private def v104 : Row := ⟨[7662275,0,5852100,0,2965400,0,638250,0,7350625,0,1421875,0,2015625,0,0,0,0,0],rfl⟩
private theorem s104 : row 208 = v104 := pair_step 206 v103 v104 s103 (by decide)
private def v105 : Row := ⟨[3748750,0,7225400,0,6134625,0,8281650,0,2224375,0,8136875,0,625000,0,0,0,0,0],rfl⟩
private theorem s105 : row 210 = v105 := pair_step 208 v104 v105 s104 (by decide)
private def v106 : Row := ⟨[1208525,0,2333850,0,8460400,0,65625,0,6519375,0,9233750,0,9603750,0,0,0,0,0],rfl⟩
private theorem s106 : row 212 = v106 := pair_step 210 v105 v106 s105 (by decide)
private def v107 : Row := ⟨[3542375,0,1031775,0,3805750,0,6477900,0,5973750,0,6586250,0,187500,0,5468750,0,0,0],rfl⟩
private theorem s107 : row 214 = v107 := pair_step 212 v106 v107 s106 (by decide)
private def v108 : Row := ⟨[4574150,0,2408100,0,7337275,0,5033000,0,4710000,0,2098750,0,2770000,0,1953125,0,5468750,0],rfl⟩
private theorem s108 : row 216 = v108 := pair_step 214 v107 v108 s107 (by decide)
private def v109 : Row := ⟨[6982250,0,3426900,0,2551250,0,7771650,0,4035625,0,9151250,0,1321875,0,6640625,0,1953125,0],rfl⟩
private theorem s109 : row 218 = v109 := pair_step 216 v108 v109 s108 (by decide)
private def v110 : Row := ⟨[643525,0,6124850,0,6136650,0,6756000,0,2797500,0,4204375,0,2030000,0,1953125,0,6640625,0],rfl⟩
private theorem s110 : row 220 = v110 := pair_step 218 v109 v110 s109 (by decide)
private def v111 : Row := ⟨[6768375,0,5329525,0,6680500,0,7734775,0,8941250,0,9706875,0,5184375,0,3515625,0,1953125,0],rfl⟩
private theorem s111 : row 222 = v111 := pair_step 220 v110 v111 s110 (by decide)
private def v112 : Row := ⟨[2332275,0,4659100,0,2524150,0,2997125,0,9391250,0,6535000,0,5165000,0,5859375,0,3515625,0],rfl⟩
private theorem s112 : row 224 = v112 := pair_step 222 v111 v112 s111 (by decide)
private def v113 : Row := ⟨[6991375,0,6142775,0,3377875,0,2517275,0,487500,0,6425000,0,2071875,0,5859375,0,5859375,0],rfl⟩
private theorem s113 : row 226 = v113 := pair_step 224 v112 v113 s112 (by decide)
private def v114 : Row := ⟨[3368525,0,1717100,0,7556025,0,8925125,0,9585000,0,9450000,0,9096875,0,0,0,5859375,0],rfl⟩
private theorem s114 : row 228 = v114 := pair_step 226 v113 v114 s113 (by decide)
private def v115 : Row := ⟨[5085625,0,8363525,0,8718375,0,4081650,0,7377500,0,3336875,0,718750,0,3906250,0,0,0],rfl⟩
private theorem s115 : row 230 = v115 := pair_step 228 v114 v115 s114 (by decide)
private def v116 : Row := ⟨[3683525,0,6817600,0,5835400,0,8990000,0,5972500,0,808750,0,2466250,0,0,0,3906250,0],rfl⟩
private theorem s116 : row 232 = v116 := pair_step 230 v115 v116 s115 (by decide)
private def v117 : Row := ⟨[735500,0,7113650,0,7823875,0,1140400,0,3314375,0,6036250,0,4859375,0,7421875,0,0,0],rfl⟩
private theorem s117 : row 234 = v117 := pair_step 232 v116 v117 s116 (by decide)
private def v118 : Row := ⟨[7849150,0,2401225,0,5902900,0,4110500,0,4975625,0,6361250,0,7038750,0,1953125,0,7421875,0],rfl⟩
private theorem s118 : row 236 = v118 := pair_step 234 v117 v118 s117 (by decide)
private def v119 : Row := ⟨[484750,0,1936900,0,2050625,0,8374775,0,8173125,0,1757500,0,5415625,0,6640625,0,1953125,0],rfl⟩
private theorem s119 : row 238 = v119 := pair_step 236 v118 v119 s118 (by decide)
private def v120 : Row := ⟨[2421650,0,3908600,0,1174150,0,5736625,0,7078750,0,7326250,0,1923750,0,1953125,0,6640625,0],rfl⟩
private theorem s120 : row 240 = v120 := pair_step 238 v119 v120 s119 (by decide)
private def v121 : Row := ⟨[6330250,0,9377025,0,5004875,0,4716025,0,3625625,0,1953750,0,7840625,0,1562500,0,1953125,0],rfl⟩
private theorem s121 : row 242 = v121 := pair_step 240 v120 v121 s120 (by decide)
private def v122 : Row := ⟨[5941650,0,9702225,0,3533525,0,4130875,0,969375,0,8360000,0,4043125,0,5859375,0,1562500,0],rfl⟩
private theorem s122 : row 244 = v122 := pair_step 242 v121 v122 s121 (by decide)
private def v123 : Row := ⟨[5878250,0,6024650,0,4964750,0,923525,0,5015625,0,890625,0,6728125,0,1953125,0,5859375,0],rfl⟩
private theorem s123 : row 246 = v123 := pair_step 244 v122 v123 s122 (by decide)
private def v124 : Row := ⟨[2137275,0,8800850,0,8959150,0,6571375,0,647500,0,2009375,0,2115625,0,0,0,1953125,0],rfl⟩
private theorem s124 : row 248 = v124 := pair_step 246 v123 v124 s123 (by decide)
private def v125 : Row := ⟨[1172500,0,5157900,0,8942750,0,7944150,0,6280625,0,6505625,0,5343750,0,7812500,0,0,0],rfl⟩
private theorem s125 : row 250 = v125 := pair_step 248 v124 v125 s124 (by decide)
private def v126 : Row := ⟨[6330400,0,9316975,0,8460400,0,6805000,0,8316250,0,5430625,0,7828750,0,0,0,7812500,0],rfl⟩
private theorem s126 : row 252 = v126 := pair_step 250 v125 v126 s125 (by decide)
private def v127 : Row := ⟨[5881750,0,1351775,0,420125,0,9568525,0,2998750,0,6814375,0,1953125,0,9375000,0,0,0],rfl⟩
private theorem s127 : row 254 = v127 := pair_step 252 v126 v127 s126 (by decide)
private def v128 : Row := ⟨[7233525,0,1659975,0,1359150,0,984875,0,710000,0,3358125,0,9354375,0,1953125,0,9375000,0],rfl⟩
private theorem s128 : row 256 = v128 := pair_step 254 v127 v128 s127 (by decide)
private def v129 : Row := ⟨[8893500,0,5712525,0,4112500,0,3837275,0,5670000,0,8582500,0,1540625,0,6640625,0,1953125,0],rfl⟩
private theorem s129 : row 258 = v129 := pair_step 256 v128 v129 s128 (by decide)
private def v130 : Row := ⟨[4840400,0,4942350,0,7008525,0,9076625,0,7219375,0,2401250,0,2989375,0,1953125,0,6640625,0],rfl⟩
private theorem s130 : row 260 = v130 := pair_step 258 v129 v130 s129 (by decide)
private def v131 : Row := ⟨[17125,0,3768275,0,1907375,0,1869150,0,4169375,0,1778750,0,4090625,0,9375000,0,1953125,0],rfl⟩
private theorem s131 : row 262 = v131 := pair_step 260 v130 v131 s130 (by decide)
private def v132 : Row := ⟨[3785400,0,3229725,0,2683525,0,2124000,0,6375625,0,1356875,0,5265000,0,5859375,0,9375000,0],rfl⟩
private theorem s132 : row 264 = v132 := pair_step 262 v131 v132 s131 (by decide)
private def v133 : Row := ⟨[7015125,0,78400,0,754750,0,9501650,0,559375,0,6059375,0,8493750,0,7812500,0,5859375,0],rfl⟩
private theorem s133 : row 266 = v133 := pair_step 264 v132 v133 s132 (by decide)
private def v134 : Row := ⟨[7093525,0,7962725,0,8346650,0,6858250,0,2022500,0,4490625,0,6462500,0,0,0,7812500,0],rfl⟩
private theorem s134 : row 268 = v134 := pair_step 266 v133 v134 s133 (by decide)
private def v135 : Row := ⟨[5290625,0,1124150,0,6417125,0,7369150,0,2840000,0,3971250,0,2781250,0,1953125,0,0,0],rfl⟩
private theorem s135 : row 270 = v135 := pair_step 268 v134 v135 s134 (by decide)
private def v136 : Row := ⟨[6414775,0,4363225,0,1882275,0,4838750,0,5738125,0,9427500,0,2253750,0,0,0,1953125,0],rfl⟩
private theorem s136 : row 272 = v136 := pair_step 270 v135 v136 s135 (by decide)
private def v137 : Row := ⟨[1012375,0,2886775,0,8547625,0,3637275,0,8933125,0,5014375,0,9046875,0,1562500,0,0,0],rfl⟩
private theorem s137 : row 274 = v137 := pair_step 272 v136 v137 s136 (by decide)
private def v138 : Row := ⟨[3899150,0,8387475,0,2690400,0,5031125,0,3631875,0,8714375,0,5810625,0,1953125,0,1562500,0],rfl⟩
private theorem s138 : row 276 = v138 := pair_step 274 v137 v138 s137 (by decide)
private def v139 : Row := ⟨[2521000,0,691275,0,4440000,0,9002900,0,432500,0,6188750,0,7275000,0,6640625,0,1953125,0],rfl⟩
private theorem s139 : row 278 = v139 := pair_step 276 v138 v139 s138 (by decide)
private def v140 : Row := ⟨[3212275,0,1804225,0,7233525,0,4666625,0,5172500,0,5054375,0,1320625,0,1953125,0,6640625,0],rfl⟩
private theorem s140 : row 280 = v140 := pair_step 278 v139 v140 s139 (by decide)
private def v141 : Row := ⟨[5016500,0,9597025,0,903625,0,8178525,0,4713125,0,5275625,0,1746875,0,7421875,0,1953125,0],rfl⟩
private theorem s141 : row 282 = v141 := pair_step 280 v140 v141 s140 (by decide)
private def v142 : Row := ⟨[4847900,0,1257225,0,7005400,0,2445250,0,8031875,0,1150625,0,4924375,0,5859375,0,7421875,0],rfl⟩
private theorem s142 : row 284 = v142 := pair_step 282 v141 v142 s141 (by decide)
private def v143 : Row := ⟨[6105125,0,5491525,0,2076000,0,2079775,0,790625,0,8259375,0,5415625,0,3906250,0,5859375,0],rfl⟩
private theorem s143 : row 286 = v143 := pair_step 284 v142 v143 s142 (by decide)
private def v144 : Row := ⟨[1831025,0,9358975,0,6890400,0,3535750,0,5897500,0,3221875,0,8465625,0,0,0,3906250,0],rfl⟩
private theorem s144 : row 288 = v144 := pair_step 286 v143 v144 s143 (by decide)
private def v145 : Row := ⟨[1424375,0,9543525,0,750875,0,9387900,0,961875,0,1593125,0,843750,0,5859375,0,0,0],rfl⟩
private theorem s145 : row 290 = v145 := pair_step 288 v144 v145 s144 (by decide)
private def v146 : Row := ⟨[1202275,0,6018850,0,944775,0,4653750,0,191250,0,8893125,0,1366250,0,0,0,5859375,0],rfl⟩
private theorem s146 : row 292 = v146 := pair_step 290 v145 v146 s145 (by decide)
private def v147 : Row := ⟨[7221125,0,1562400,0,565750,0,4049775,0,5492500,0,6495625,0,4656250,0,3515625,0,0,0],rfl⟩
private theorem s147 : row 294 = v147 := pair_step 292 v146 v147 s146 (by decide)
private def v148 : Row := ⟨[8783525,0,1489975,0,9115400,0,6093000,0,5928750,0,8758125,0,2266875,0,1953125,0,3515625,0],rfl⟩
private theorem s148 : row 296 = v148 := pair_step 294 v147 v148 s147 (by decide)
private def v149 : Row := ⟨[507875,0,2107525,0,8501875,0,9418525,0,6132500,0,435625,0,1134375,0,6640625,0,1953125,0],rfl⟩
private theorem s149 : row 298 = v149 := pair_step 296 v148 v149 s148 (by decide)
private def v150 : Row := ⟨[2615400,0,6603600,0,4974150,0,9694125,0,2891250,0,1613750,0,2776875,0,1953125,0,6640625,0],rfl⟩
private theorem s150 : row 300 = v150 := pair_step 298 v149 v150 s149 (by decide)
private def v151 : Row := ⟨[9219000,0,8894525,0,5509250,0,3331650,0,9163125,0,8538125,0,8621875,0,5468750,0,1953125,0],rfl⟩
private theorem s151 : row 302 = v151 := pair_step 300 v150 v151 s150 (by decide)
private def v152 : Row := ⟨[8347900,0,269100,0,3999150,0,797750,0,7891250,0,3835000,0,8880625,0,5859375,0,5468750,0],rfl⟩
private theorem s152 : row 304 = v152 := pair_step 302 v151 v152 s151 (by decide)
private def v153 : Row := ⟨[8617000,0,389025,0,725375,0,1314150,0,9615625,0,3584375,0,5306250,0,0,0,5859375,0],rfl⟩
private theorem s153 : row 306 = v153 := pair_step 304 v152 v153 s152 (by decide)
private def v154 : Row := ⟨[9006025,0,3614600,0,5762275,0,119500,0,4460000,0,4062500,0,4218750,0,0,0,0,0],rfl⟩
private theorem s154 : row 308 = v154 := pair_step 306 v153 v154 s153 (by decide)
private def v155 : Row := ⟨[2855000,0,4634775,0,1319000,0,1500400,0,4552500,0,5230625,0,7343750,0,0,0,0,0],rfl⟩
private theorem s155 : row 310 = v155 := pair_step 308 v154 v155 s154 (by decide)
private def v156 : Row := ⟨[7489775,0,8815100,0,960400,0,7812500,0,3394375,0,9686875,0,1260000,0,0,0,0,0],rfl⟩
private theorem s156 : row 312 = v156 := pair_step 310 v155 v156 s155 (by decide)
private def v157 : Row := ⟨[6539250,0,6753650,0,3427625,0,2212275,0,6348750,0,7351875,0,6359375,0,5468750,0,0,0],rfl⟩
private theorem s157 : row 314 = v157 := pair_step 312 v156 v157 s156 (by decide)
private def v158 : Row := ⟨[3527275,0,8701850,0,321650,0,3779875,0,9553750,0,9348750,0,4582500,0,1953125,0,5468750,0],rfl⟩
private theorem s158 : row 316 = v158 := pair_step 314 v157 v158 s157 (by decide)
private def v159 : Row := ⟨[2463500,0,5664400,0,2235625,0,396650,0,7145000,0,6948125,0,696875,0,6640625,0,1953125,0],rfl⟩
private theorem s159 : row 318 = v159 := pair_step 316 v158 v159 s158 (by decide)
private def v160 : Row := ⟨[8127900,0,2152975,0,3355400,0,2284125,0,2328750,0,7704375,0,3451875,0,1953125,0,6640625,0],rfl⟩
private theorem s160 : row 320 = v160 := pair_step 318 v159 v160 s159 (by decide)
private def v161 : Row := ⟨[515250,0,3223275,0,9474250,0,6078525,0,1894375,0,7660000,0,3231250,0,3515625,0,1953125,0],rfl⟩
private theorem s161 : row 322 = v161 := pair_step 320 v160 v161 s160 (by decide)
private def v162 : Row := ⟨[3738525,0,6515350,0,696025,0,2650250,0,7906875,0,5503750,0,3461875,0,5859375,0,3515625,0],rfl⟩
private theorem s162 : row 324 = v162 := pair_step 322 v161 v162 s161 (by decide)
private def v163 : Row := ⟨[488250,0,1958400,0,8031000,0,564150,0,1643750,0,7659375,0,6212500,0,5859375,0,5859375,0],rfl⟩
private theorem s163 : row 326 = v163 := pair_step 324 v162 v163 s162 (by decide)
private def v164 : Row := ⟨[2446650,0,885850,0,6134150,0,125125,0,9428750,0,3106250,0,9346875,0,0,0,5859375,0],rfl⟩
private theorem s164 : row 328 = v164 := pair_step 326 v163 v164 s163 (by decide)
private def v165 : Row := ⟨[3332500,0,9444775,0,7730875,0,503525,0,7752500,0,1211875,0,796875,0,3906250,0,0,0],rfl⟩
private theorem s165 : row 330 = v165 := pair_step 328 v164 v165 s164 (by decide)
private def v166 : Row := ⟨[3011650,0,7283225,0,7007275,0,6111875,0,7535000,0,7902500,0,7794375,0,0,0,3906250,0],rfl⟩
private theorem s166 : row 332 = v166 := pair_step 330 v165 v166 s165 (by decide)
private def v167 : Row := ⟨[529250,0,8304275,0,5023875,0,9062275,0,5642500,0,3676875,0,2437500,0,7421875,0,0,0],rfl⟩
private theorem s167 : row 334 = v167 := pair_step 332 v166 v167 s166 (by decide)
private def v168 : Row := ⟨[8833525,0,8929350,0,4824775,0,7466750,0,6694375,0,6580000,0,8851250,0,1953125,0,7421875,0],rfl⟩
private theorem s168 : row 336 = v168 := pair_step 334 v167 v168 s167 (by decide)
private def v169 : Row := ⟨[7997250,0,7065025,0,875625,0,6546650,0,7376250,0,2288750,0,4009375,0,6640625,0,1953125,0],rfl⟩
private theorem s169 : row 338 = v169 := pair_step 336 v168 v169 s168 (by decide)
private def v170 : Row := ⟨[5296650,0,561725,0,5502275,0,9389750,0,5438125,0,9654375,0,9205000,0,1953125,0,6640625,0],rfl⟩
private theorem s170 : row 340 = v170 := pair_step 338 v169 v170 s169 (by decide)
private def v171 : Row := ⟨[5858375,0,3911400,0,6548625,0,5872275,0,6344375,0,8500625,0,3153125,0,1562500,0,1953125,0],rfl⟩
private theorem s171 : row 342 = v171 := pair_step 340 v170 v171 s170 (by decide)
private def v172 : Row := ⟨[4150,0,6714725,0,4127275,0,3705875,0,266250,0,2250625,0,4293125,0,5859375,0,1562500,0],rfl⟩
private theorem s172 : row 344 = v172 := pair_step 342 v171 v172 s171 (by decide)
private def v173 : Row := ⟨[6718875,0,7855900,0,6024125,0,2954775,0,312500,0,6812500,0,6181250,0,1953125,0,5859375,0],rfl⟩
private theorem s173 : row 346 = v173 := pair_step 344 v172 v173 s172 (by decide)
private def v174 : Row := ⟨[4809150,0,1563350,0,9177900,0,7068250,0,3225625,0,6212500,0,412500,0,0,0,1953125,0],rfl⟩
private theorem s174 : row 348 = v174 := pair_step 346 v173 v174 s173 (by decide)
private def v175 : Row := ⟨[6372500,0,7957900,0,64625,0,3662900,0,4702500,0,5161875,0,8546875,0,7812500,0,0,0],rfl⟩
private theorem s175 : row 350 = v175 := pair_step 348 v174 v175 s174 (by decide)
private def v176 : Row := ⟨[4564775,0,5720100,0,4632275,0,1114375,0,4800625,0,9399375,0,7297500,0,0,0,7812500,0],rfl⟩
private theorem s176 : row 352 = v176 := pair_step 350 v175 v176 s175 (by decide)
private def v177 : Row := ⟨[519250,0,5823650,0,3010750,0,6240400,0,7280000,0,1330000,0,703125,0,9375000,0,0,0],rfl⟩
private theorem s177 : row 354 = v177 := pair_step 352 v176 v177 s176 (by decide)
private def v178 : Row := ⟨[6342900,0,609975,0,2312275,0,6997375,0,9069375,0,6311250,0,1401250,0,1953125,0,9375000,0],rfl⟩
private theorem s178 : row 356 = v178 := pair_step 354 v177 v178 s177 (by decide)
private def v179 : Row := ⟨[6952875,0,2012525,0,125000,0,3649775,0,966875,0,2082500,0,9118750,0,6640625,0,1953125,0],rfl⟩
private theorem s179 : row 358 = v179 := pair_step 356 v178 v179 s178 (by decide)
private def v180 : Row := ⟨[8965400,0,4173600,0,4774150,0,9136000,0,4406875,0,3557500,0,6364375,0,1953125,0,6640625,0],rfl⟩
private theorem s180 : row 360 = v180 := pair_step 358 v179 v180 s179 (by decide)
private def v181 : Row := ⟨[3373375,0,2755775,0,248000,0,1931650,0,6888125,0,7153750,0,6434375,0,9375000,0,1953125,0],rfl⟩
private theorem s181 : row 362 = v181 := pair_step 360 v180 v181 s180 (by decide)
private def v182 : Row := ⟨[6129150,0,7117225,0,1792900,0,9433375,0,6453750,0,9700625,0,7468125,0,5859375,0,9375000,0],rfl⟩
private theorem s182 : row 364 = v182 := pair_step 362 v181 v182 s181 (by decide)
private def v183 : Row := ⟨[3480750,0,5972150,0,6032875,0,1845400,0,9528125,0,6903125,0,3259375,0,7812500,0,5859375,0],rfl⟩
private theorem s183 : row 366 = v183 := pair_step 364 v182 v183 s182 (by decide)
private def v184 : Row := ⟨[9452900,0,6037725,0,6299775,0,4933250,0,7335000,0,9475000,0,2806250,0,0,0,7812500,0],rfl⟩
private theorem s184 : row 368 = v184 := pair_step 366 v183 v184 s183 (by decide)
private def v185 : Row := ⟨[5725000,0,3689775,0,7226500,0,8244150,0,9074375,0,3408750,0,9109375,0,1953125,0,0,0],rfl⟩
private theorem s185 : row 370 = v185 := pair_step 368 v184 v185 s184 (by decide)
private def v186 : Row := ⟨[9414775,0,8422600,0,8679150,0,4148125,0,6910000,0,505625,0,5628750,0,0,0,1953125,0],rfl⟩
private theorem s186 : row 372 = v186 := pair_step 370 v185 v186 s185 (by decide)
private def v187 : Row := ⟨[8071750,0,8686775,0,4810125,0,4684150,0,5401875,0,6170625,0,8968750,0,1562500,0,0,0],rfl⟩
private theorem s187 : row 374 = v187 := pair_step 372 v186 v187 s186 (by decide)
private def v188 : Row := ⟨[6992900,0,1712475,0,1768525,0,1981125,0,8866250,0,4636250,0,7623125,0,1953125,0,1562500,0],rfl⟩
private theorem s188 : row 376 = v188 := pair_step 374 v187 v188 s187 (by decide)
private def v189 : Row := ⟨[8705375,0,5741275,0,5452500,0,6549775,0,1588750,0,2423125,0,4306250,0,6640625,0,1953125,0],rfl⟩
private theorem s189 : row 378 = v189 := pair_step 376 v188 v189 s188 (by decide)
private def v190 : Row := ⟨[4681025,0,5566725,0,4296025,0,8944750,0,1188125,0,5038750,0,789375,0,1953125,0,6640625,0],rfl⟩
private theorem s190 : row 380 = v190 := pair_step 378 v189 v190 s189 (by decide)
private def v191 : Row := ⟨[482125,0,1318900,0,3853625,0,3241025,0,7431875,0,9478750,0,1356250,0,7421875,0,1953125,0],rfl⟩
private theorem s191 : row 382 = v191 := pair_step 380 v190 v191 s190 (by decide)
private def v192 : Row := ⟨[1801025,0,4207225,0,724150,0,5770250,0,8891250,0,4416250,0,9080625,0,5859375,0,7421875,0],rfl⟩
private theorem s192 : row 384 = v192 := pair_step 382 v191 v192 s191 (by decide)
private def v193 : Row := ⟨[6008250,0,3729025,0,9619750,0,361025,0,3900000,0,4025000,0,5259375,0,3906250,0,5859375,0],rfl⟩
private theorem s193 : row 386 = v193 := pair_step 384 v192 v193 s192 (by decide)
private def v194 : Row := ⟨[9737275,0,4933975,0,8437275,0,7001375,0,4178750,0,8987500,0,2856250,0,0,0,3906250,0],rfl⟩
private theorem s194 : row 388 = v194 := pair_step 386 v193 v194 s193 (by decide)
private def v195 : Row := ⟨[4905625,0,156025,0,9294625,0,1747275,0,5243125,0,1811875,0,531250,0,5859375,0,0,0],rfl⟩
private theorem s195 : row 390 = v195 := pair_step 388 v194 v195 s194 (by decide)
private def v196 : Row := ⟨[5061650,0,156350,0,4694775,0,7010000,0,6050625,0,6611875,0,8647500,0,0,0,5859375,0],rfl⟩
private theorem s196 : row 392 = v196 := pair_step 390 v195 v196 s195 (by decide)
private def v197 : Row := ⟨[5218000,0,6737400,0,8078250,0,5565400,0,3914375,0,4526875,0,5750000,0,3515625,0,0,0],rfl⟩
private theorem s197 : row 394 = v197 := pair_step 392 v196 v197 s196 (by decide)
private def v198 : Row := ⟨[2189775,0,908725,0,2412275,0,1793000,0,8038125,0,7414375,0,4079375,0,1953125,0,3515625,0],rfl⟩
private theorem s198 : row 396 = v198 := pair_step 394 v197 v198 s197 (by decide)
private def v199 : Row := ⟨[3098500,0,4188775,0,2795625,0,793525,0,3382500,0,9170000,0,7150000,0,6640625,0,1953125,0],rfl⟩
private theorem s199 : row 398 = v199 := pair_step 396 v198 v199 s198 (by decide)
private def v200 : Row := ⟨[7287275,0,7084850,0,7192900,0,6472250,0,7500625,0,426250,0,8105000,0,1953125,0,6640625,0],rfl⟩
private theorem s200 : row 400 = v200 := pair_step 398 v199 v200 s199 (by decide)
private def v201 : Row := ⟨[4606500,0,1163275,0,1349875,0,9019150,0,2116250,0,1803750,0,5496875,0,5468750,0,1953125,0],rfl⟩
private theorem s201 : row 402 = v201 := pair_step 400 v200 v201 s200 (by decide)
private def v202 : Row := ⟨[5769775,0,4234725,0,7952275,0,7950875,0,9531875,0,2022500,0,5224375,0,5859375,0,5468750,0],rfl⟩
private theorem s202 : row 404 = v202 := pair_step 402 v201 v202 s201 (by decide)
private def v203 : Row := ⟨[238875,0,8548400,0,8581625,0,1626650,0,6865625,0,4037500,0,462500,0,0,0,5859375,0],rfl⟩
private theorem s203 : row 406 = v203 := pair_step 404 v202 v203 s202 (by decide)
private def v204 : Row := ⟨[8787275,0,8408350,0,6996650,0,7022625,0,5475625,0,843750,0,6421875,0,0,0,0,0],rfl⟩
private theorem s204 : row 408 = v204 := pair_step 406 v203 v204 s203 (by decide)
private def v205 : Row := ⟨[7430000,0,872275,0,5878375,0,969150,0,6880625,0,6230625,0,390625,0,0,0,0,0],rfl⟩
private theorem s205 : row 410 = v205 := pair_step 408 v204 v205 s204 (by decide)
private def v206 : Row := ⟨[8302275,0,4749475,0,7522900,0,1496875,0,4175625,0,4280625,0,2681875,0,0,0,0,0],rfl⟩
private theorem s206 : row 412 = v206 := pair_step 410 v205 v206 s205 (by decide)
private def v207 : Row := ⟨[3286125,0,9350525,0,705750,0,290400,0,6723750,0,2258125,0,8625000,0,5468750,0,0,0],rfl⟩
private theorem s207 : row 414 = v207 := pair_step 412 v206 v207 s206 (by decide)
private def v208 : Row := ⟨[2871025,0,6401850,0,3462275,0,6042375,0,8538125,0,973750,0,6395000,0,1953125,0,5468750,0],rfl⟩
private theorem s208 : row 416 = v208 := pair_step 414 v207 v208 s207 (by decide)
private def v209 : Row := ⟨[9272875,0,2823775,0,7388750,0,1224775,0,488750,0,8651250,0,5931250,0,6640625,0,1953125,0],rfl⟩
private theorem s209 : row 418 = v209 := pair_step 416 v208 v209 s208 (by decide)
private def v210 : Row := ⟨[2331025,0,1306100,0,6824150,0,9140375,0,5766250,0,5345000,0,4873750,0,1953125,0,6640625,0],rfl⟩
private theorem s210 : row 420 = v210 := pair_step 418 v209 v210 s209 (by decide)
private def v211 : Row := ⟨[3637125,0,3851400,0,6018000,0,8719150,0,4613125,0,9519375,0,7137500,0,3515625,0,1953125,0],rfl⟩
private theorem s211 : row 422 = v211 := pair_step 420 v210 v211 s210 (by decide)
private def v212 : Row := ⟨[7488525,0,3684100,0,1211650,0,1912750,0,563125,0,8378750,0,1758750,0,5859375,0,3515625,0],rfl⟩
private theorem s212 : row 424 = v212 := pair_step 422 v211 v212 s211 (by decide)
private def v213 : Row := ⟨[1407000,0,8320900,0,4481000,0,8767275,0,2800000,0,3034375,0,6446875,0,5859375,0,5859375,0],rfl⟩
private theorem s213 : row 426 = v213 := pair_step 424 v212 v213 s212 (by decide)
private def v214 : Row := ⟨[9727900,0,7085850,0,3149775,0,8512625,0,3413125,0,668750,0,9596875,0,0,0,5859375,0],rfl⟩
private theorem s214 : row 428 = v214 := pair_step 426 v213 v214 s213 (by decide)
private def v215 : Row := ⟨[7048125,0,9354150,0,6352750,0,3175400,0,8127500,0,2993125,0,6734375,0,3906250,0,0,0],rfl⟩
private theorem s215 : row 430 = v215 := pair_step 428 v214 v215 s214 (by decide)
private def v216 : Row := ⟨[6636650,0,6967600,0,2710400,0,8702500,0,3238125,0,9136875,0,3356875,0,0,0,3906250,0],rfl⟩
private theorem s216 : row 432 = v216 := pair_step 430 v215 v216 s215 (by decide)
private def v217 : Row := ⟨[3838625,0,6369900,0,9645750,0,9562275,0,7970625,0,5223750,0,5875000,0,7421875,0,0,0],rfl⟩
private theorem s217 : row 434 = v217 := pair_step 432 v216 v217 s216 (by decide)
private def v218 : Row := ⟨[442900,0,6863725,0,4137275,0,4573000,0,2553750,0,939375,0,898125,0,1953125,0,7421875,0],rfl⟩
private theorem s218 : row 436 = v218 := pair_step 434 v217 v218 s217 (by decide)
private def v219 : Row := ⟨[7306625,0,7115025,0,5169375,0,3156025,0,6579375,0,6726250,0,8462500,0,6640625,0,1953125,0],rfl⟩
private theorem s219 : row 438 = v219 := pair_step 436 v218 v219 s218 (by decide)
private def v220 : Row := ⟨[4656025,0,339850,0,6314775,0,4839750,0,7703750,0,6123125,0,6720625,0,1953125,0,6640625,0],rfl⟩
private theorem s220 : row 440 = v220 := pair_step 438 v219 v220 s219 (by decide)
private def v221 : Row := ⟨[4995875,0,1180150,0,1842375,0,1559775,0,9063125,0,9188125,0,4325000,0,1562500,0,1953125,0],rfl⟩
private theorem s221 : row 442 = v221 := pair_step 440 v220 v221 s220 (by decide)
private def v222 : Row := ⟨[6176025,0,8805350,0,7064775,0,2890250,0,3469375,0,47500,0,4543125,0,5859375,0,1562500,0],rfl⟩
private theorem s222 : row 444 = v222 := pair_step 442 v221 v222 s221 (by decide)
private def v223 : Row := ⟨[5215750,0,702775,0,8646000,0,5376650,0,5375000,0,6875000,0,1728125,0,1953125,0,5859375,0],rfl⟩
private theorem s223 : row 446 = v223 := pair_step 444 v222 v223 s222 (by decide)
private def v224 : Row := ⟨[5918525,0,1357100,0,7834150,0,5221375,0,9710000,0,4556250,0,8475000,0,0,0,1953125,0],rfl⟩
private theorem s224 : row 448 = v224 := pair_step 446 v223 v224 s223 (by decide)
private def v225 : Row := ⟨[7275625,0,9586025,0,561500,0,5631650,0,3124375,0,7724375,0,7843750,0,7812500,0,0,0],rfl⟩
private theorem s225 : row 450 = v225 := pair_step 448 v224 v225 s224 (by decide)
private def v226 : Row := ⟨[7096025,0,1341975,0,5101025,0,892500,0,5191250,0,7508750,0,6766250,0,0,0,7812500,0],rfl⟩
private theorem s226 : row 452 = v226 := pair_step 450 v225 v226 s225 (by decide)
private def v227 : Row := ⟨[8438000,0,7170525,0,3257625,0,5256025,0,1795625,0,9517500,0,5312500,0,9375000,0,0,0],rfl⟩
private theorem s227 : row 454 = v227 := pair_step 452 v226 v227 s226 (by decide)
private def v228 : Row := ⟨[5842900,0,731850,0,3656025,0,6759875,0,1803750,0,3405000,0,3213750,0,1953125,0,9375000,0],rfl⟩
private theorem s228 : row 456 = v228 := pair_step 454 v227 v228 s227 (by decide)
private def v229 : Row := ⟨[6574750,0,3000025,0,1606250,0,1899775,0,6029375,0,9254375,0,3025000,0,6640625,0,1953125,0],rfl⟩
private theorem s229 : row 458 = v229 := pair_step 456 v228 v229 s228 (by decide)
private def v230 : Row := ⟨[9574775,0,6529850,0,8789775,0,992250,0,5500625,0,8620000,0,9739375,0,1953125,0,6640625,0],rfl⟩
private theorem s230 : row 460 = v230 := pair_step 458 v229 v230 s229 (by decide)
private def v231 : Row := ⟨[6339000,0,4477650,0,2104250,0,6291025,0,9606875,0,6669375,0,4871875,0,9375000,0,1953125,0],rfl⟩
private theorem s231 : row 462 = v231 := pair_step 460 v230 v231 s230 (by decide)
private def v232 : Row := ⟨[1051025,0,6317225,0,3246025,0,6586500,0,672500,0,2419375,0,9671250,0,5859375,0,9375000,0],rfl⟩
private theorem s232 : row 464 = v232 := pair_step 462 v231 v232 s231 (by decide)
private def v233 : Row := ⟨[7368250,0,2881525,0,3107875,0,4345400,0,8731250,0,1887500,0,3884375,0,7812500,0,5859375,0],rfl⟩
private theorem s233 : row 466 = v233 := pair_step 464 v232 v233 s232 (by decide)
private def v234 : Row := ⟨[484150,0,1378350,0,2690400,0,664500,0,6788125,0,8600000,0,8915625,0,0,0,7812500,0],rfl⟩
private theorem s234 : row 468 = v234 := pair_step 466 v233 v234 s233 (by decide)
private def v235 : Row := ⟨[1862500,0,5083525,0,7645250,0,5603525,0,5543125,0,6752500,0,1765625,0,1953125,0,0,0],rfl⟩
private theorem s235 : row 470 = v235 := pair_step 468 v234 v235 s234 (by decide)
private def v236 : Row := ⟨[6946025,0,1935100,0,241650,0,8926250,0,2222500,0,5255625,0,9003750,0,0,0,1953125,0],rfl⟩
private theorem s236 : row 472 = v236 := pair_step 470 v235 v236 s235 (by decide)
private def v237 : Row := ⟨[8881125,0,1596150,0,8494500,0,8074775,0,1870625,0,1467500,0,4984375,0,1562500,0,0,0],rfl⟩
private theorem s237 : row 474 = v237 := pair_step 472 v236 v237 s236 (by decide)
private def v238 : Row := ⟨[711650,0,5974975,0,1237275,0,2446750,0,8241250,0,4464375,0,9435625,0,1953125,0,1562500,0],rfl⟩
private theorem s238 : row 476 = v238 := pair_step 474 v237 v238 s237 (by decide)
private def v239 : Row := ⟨[6686625,0,5713150,0,2168125,0,2534150,0,2745000,0,2563750,0,7196875,0,6640625,0,1953125,0],rfl⟩
private theorem s239 : row 478 = v239 := pair_step 476 v238 v239 s238 (by decide)
private def v240 : Row := ⟨[2634150,0,2688600,0,7608525,0,5019750,0,1110000,0,8929375,0,258125,0,1953125,0,6640625,0],rfl⟩
private theorem s240 : row 480 = v240 := pair_step 478 v239 v240 s239 (by decide)
private def v241 : Row := ⟨[5322750,0,5540775,0,553625,0,2600400,0,385000,0,7822500,0,6825000,0,7421875,0,1953125,0],rfl⟩
private theorem s241 : row 482 = v241 := pair_step 480 v240 v241 s240 (by decide)
private def v242 : Row := ⟨[1097900,0,2469725,0,6552275,0,8704625,0,3891250,0,1822500,0,3471250,0,5859375,0,7421875,0],rfl⟩
private theorem s242 : row 484 = v242 := pair_step 482 v241 v242 s241 (by decide)
private def v243 : Row := ⟨[3567625,0,2747775,0,8960375,0,8798525,0,7009375,0,3696875,0,1196875,0,3906250,0,5859375,0],rfl⟩
private theorem s243 : row 486 = v243 := pair_step 484 v242 v243 s242 (by decide)
private def v244 : Row := ⟨[6315400,0,7540225,0,8421650,0,8123250,0,6366250,0,8893750,0,7012500,0,0,0,3906250,0],rfl⟩
private theorem s244 : row 488 = v244 := pair_step 486 v243 v244 s243 (by decide)
private def v245 : Row := ⟨[4090000,0,9127900,0,7682125,0,356650,0,9524375,0,5936875,0,6078125,0,5859375,0,0,0],rfl⟩
private theorem s245 : row 490 = v245 := pair_step 488 v244 v245 s244 (by decide)
private def v246 : Row := ⟨[3452275,0,3278225,0,2976025,0,5069375,0,6050625,0,8236875,0,6163125,0,0,0,5859375,0],rfl⟩
private theorem s246 : row 492 = v246 := pair_step 490 v245 v246 s245 (by decide)
private def v247 : Row := ⟨[6730500,0,8787400,0,3481375,0,9424775,0,2336250,0,6464375,0,2937500,0,3515625,0,0,0],rfl⟩
private theorem s247 : row 494 = v247 := pair_step 492 v246 v247 s246 (by decide)
private def v248 : Row := ⟨[5752275,0,1499350,0,5865400,0,1008625,0,4288125,0,211250,0,5891875,0,1953125,0,3515625,0],rfl⟩
private theorem s248 : row 496 = v248 := pair_step 494 v247 v248 s247 (by decide)
private def v249 : Row := ⟨[7251625,0,1191900,0,2558125,0,371650,0,632500,0,2279375,0,9259375,0,6640625,0,1953125,0],rfl⟩
private theorem s249 : row 498 = v249 := pair_step 496 v248 v249 s248 (by decide)
private def v250 : Row := ⟨[8443525,0,925475,0,5896025,0,4812875,0,6250625,0,3145000,0,3667500,0,1953125,0,6640625,0],rfl⟩
private theorem s250 : row 500 = v250 := pair_step 498 v249 v250 s249 (by decide)
private def v251 : Row := ⟨[9369000,0,5932025,0,706125,0,9237900,0,4835000,0,8741250,0,8231250,0,5468750,0,1953125,0],rfl⟩
private theorem s251 : row 502 = v251 := pair_step 500 v250 v251 s250 (by decide)
private def v252 : Row := ⟨[5535400,0,3512850,0,4483525,0,4947750,0,5313125,0,4116250,0,1568125,0,5859375,0,5468750,0],rfl⟩
private theorem s252 : row 504 = v252 := pair_step 502 v251 v252 s251 (by decide)
private def v253 : Row := ⟨[9048250,0,7723400,0,8234750,0,2329775,0,4115625,0,8396875,0,1478125,0,0,0,5859375,0],rfl⟩
private theorem s253 : row 506 = v253 := pair_step 504 v252 v253 s252 (by decide)
private def v254 : Row := ⟨[7006025,0,702100,0,6668525,0,1816375,0,631875,0,1531250,0,8625000,0,0,0,0,0],rfl⟩
private theorem s254 : row 508 = v254 := pair_step 506 v253 v254 s253 (by decide)
private def v255 : Row := ⟨[7708125,0,5703525,0,281500,0,6687900,0,9208750,0,1371250,0,9062500,0,0,0,0,0],rfl⟩
private theorem s255 : row 510 = v255 := pair_step 508 v254 v255 s254 (by decide)
private def v256 : Row := ⟨[3646025,0,9668225,0,8616650,0,650000,0,8863125,0,2780625,0,4103750,0,0,0,0,0],rfl⟩
private theorem s256 : row 512 = v256 := pair_step 510 v255 v256 s255 (by decide)
private def v257 : Row := ⟨[3548625,0,8822400,0,5405750,0,712275,0,7098750,0,1070625,0,6984375,0,5468750,0,0,0],rfl⟩
private theorem s257 : row 514 = v257 := pair_step 512 v256 v257 s256 (by decide)
private def v258 : Row := ⟨[2605400,0,5273725,0,6993525,0,2054875,0,1663125,0,6270625,0,8207500,0,1953125,0,5468750,0],rfl⟩
private theorem s258 : row 516 = v258 := pair_step 514 v257 v258 s257 (by decide)
private def v259 : Row := ⟨[7879125,0,4670650,0,8245000,0,490400,0,3598125,0,4495000,0,7259375,0,6640625,0,1953125,0],rfl⟩
private theorem s259 : row 518 = v259 := pair_step 516 v258 v259 s258 (by decide)
private def v260 : Row := ⟨[2784150,0,3584225,0,6777275,0,7793500,0,3344375,0,6891875,0,6295625,0,1953125,0,6640625,0],rfl⟩
private theorem s260 : row 520 = v260 := pair_step 518 v259 v260 s259 (by decide)
private def v261 : Row := ⟨[6368375,0,7213900,0,6077375,0,5891025,0,7331875,0,5519375,0,7137500,0,3515625,0,1953125,0],rfl⟩
private theorem s261 : row 522 = v261 := pair_step 520 v260 v261 s260 (by decide)
private def v262 : Row := ⟨[3816650,0,5930975,0,4071025,0,784625,0,6891250,0,5394375,0,55625,0,5859375,0,3515625,0],rfl⟩
private theorem s262 : row 524 = v262 := pair_step 522 v261 v262 s261 (by decide)
private def v263 : Row := ⟨[9747625,0,5699025,0,2493500,0,7595400,0,3956250,0,2315625,0,2775000,0,5859375,0,5859375,0],rfl⟩
private theorem s263 : row 526 = v263 := pair_step 524 v262 v263 s262 (by decide)
private def v264 : Row := ⟨[5681025,0,785850,0,8368525,0,4790750,0,1303750,0,2137500,0,81250,0,0,0,5859375,0],rfl⟩
private theorem s264 : row 528 = v264 := pair_step 526 v263 v264 s263 (by decide)
private def v265 : Row := ⟨[6466875,0,8091650,0,4584000,0,2331650,0,8502500,0,8680625,0,8765625,0,3906250,0,0,0],rfl⟩
private theorem s265 : row 530 = v265 := pair_step 528 v264 v265 s264 (by decide)
private def v266 : Row := ⟨[4792900,0,5870725,0,2710400,0,6996250,0,2847500,0,4511875,0,8685000,0,0,0,3906250,0],rfl⟩
private theorem s266 : row 532 = v266 := pair_step 530 v265 v266 s265 (by decide)
private def v267 : Row := ⟨[898000,0,1310525,0,2158250,0,2640400,0,533125,0,911250,0,5406250,0,7421875,0,0,0],rfl⟩
private theorem s267 : row 534 = v267 := pair_step 532 v266 v267 s266 (by decide)
private def v268 : Row := ⟨[2208525,0,5969975,0,3840400,0,5194875,0,2319375,0,8970625,0,2710625,0,1953125,0,7421875,0],rfl⟩
private theorem s268 : row 536 = v268 := pair_step 534 v267 v268 s267 (by decide)
private def v269 : Row := ⟨[8178500,0,2086900,0,5166250,0,7968525,0,5782500,0,5304375,0,9009375,0,6640625,0,1953125,0],rfl⟩
private theorem s269 : row 538 = v269 := pair_step 536 v268 v269 s268 (by decide)
private def v270 : Row := ⟨[499775,0,3242975,0,3611650,0,1852250,0,4110000,0,6498125,0,4236250,0,1953125,0,6640625,0],rfl⟩
private theorem s270 : row 540 = v270 := pair_step 538 v269 v270 s269 (by decide)
private def v271 : Row := ⟨[3742750,0,1183275,0,651750,0,1544150,0,2016250,0,4016250,0,1590625,0,1562500,0,1953125,0],rfl⟩
private theorem s271 : row 542 = v271 := pair_step 540 v270 v271 s270 (by decide)
private def v272 : Row := ⟨[4926025,0,6208475,0,2580400,0,1684000,0,813125,0,1750625,0,4793125,0,5859375,0,1562500,0],rfl⟩
private theorem s272 : row 544 = v272 := pair_step 542 v271 v272 s271 (by decide)
private def v273 : Row := ⟨[1368875,0,4096525,0,3064750,0,8189150,0,671875,0,1078125,0,3134375,0,1953125,0,5859375,0],rfl⟩
private theorem s273 : row 546 = v273 := pair_step 544 v272 v273 s272 (by decide)
private def v274 : Row := ⟨[5465400,0,8182100,0,4927900,0,1030750,0,569375,0,6806250,0,6771875,0,0,0,1953125,0],rfl⟩
private theorem s274 : row 548 = v274 := pair_step 546 v273 v274 s273 (by decide)
private def v275 : Row := ⟨[3881875,0,276650,0,667750,0,4084775,0,1546250,0,4427500,0,3234375,0,7812500,0,0,0],rfl⟩
private theorem s275 : row 550 = v275 := pair_step 548 v274 v275 s274 (by decide)
private def v276 : Row := ⟨[4158525,0,5948225,0,101025,0,6139375,0,9488125,0,9524375,0,6235000,0,0,0,7812500,0],rfl⟩
private theorem s276 : row 552 = v276 := pair_step 550 v275 v276 s275 (by decide)
private def v277 : Row := ⟨[341125,0,5392400,0,1160750,0,6615400,0,6076875,0,2080000,0,6015625,0,9375000,0,0,0],rfl⟩
private theorem s277 : row 554 = v277 := pair_step 552 v276 v277 s276 (by decide)
private def v278 : Row := ⟨[5733525,0,2025600,0,5390400,0,272375,0,8210000,0,4405000,0,5026250,0,1953125,0,9375000,0],rfl⟩
private theorem s278 : row 556 = v278 := pair_step 554 v277 v278 s277 (by decide)
private def v279 : Row := ⟨[7759125,0,8675025,0,8556250,0,8352900,0,1326250,0,801250,0,2790625,0,6640625,0,1953125,0],rfl⟩
private theorem s279 : row 558 = v279 := pair_step 556 v278 v279 s278 (by decide)
private def v280 : Row := ⟨[6668525,0,2245475,0,9289775,0,4176625,0,735000,0,7823125,0,3348750,0,1953125,0,6640625,0],rfl⟩
private theorem s280 : row 560 = v280 := pair_step 558 v279 v280 s279 (by decide)
private def v281 : Row := ⟨[8914000,0,8933900,0,7476125,0,5181650,0,2560000,0,325625,0,9168750,0,9375000,0,1953125,0],rfl⟩
private theorem s281 : row 562 = v281 := pair_step 560 v280 v281 s280 (by decide)
private def v282 : Row := ⟨[8082275,0,829725,0,7042900,0,3349000,0,8563125,0,8810000,0,2108750,0,5859375,0,9375000,0],rfl⟩
private theorem s282 : row 564 = v282 := pair_step 562 v281 v282 s281 (by decide)
private def v283 : Row := ⟨[8912000,0,572150,0,1745375,0,7236025,0,7934375,0,778125,0,603125,0,7812500,0,5859375,0],rfl⟩
private theorem s283 : row 566 = v283 := pair_step 564 v282 v283 s282 (by decide)
private def v284 : Row := ⟨[9484150,0,3750225,0,7284150,0,3817625,0,381875,0,1865625,0,5259375,0,0,0,7812500,0],rfl⟩
private theorem s284 : row 568 = v284 := pair_step 566 v283 v284 s283 (by decide)
private def v285 : Row := ⟨[3468750,0,5305400,0,7673375,0,9212900,0,2011875,0,4236875,0,281250,0,1953125,0,0,0],rfl⟩
private theorem s285 : row 570 = v285 := pair_step 568 v284 v285 s284 (by decide)
private def v286 : Row := ⟨[8774150,0,4431975,0,5866650,0,9407500,0,1441250,0,4146250,0,2613125,0,0,0,1953125,0],rfl⟩
private theorem s286 : row 572 = v286 := pair_step 570 v285 v286 s285 (by decide)
private def v287 : Row := ⟨[3440500,0,1146150,0,69500,0,4043525,0,8105000,0,670625,0,6859375,0,1562500,0,0,0],rfl⟩
private theorem s287 : row 574 = v287 := pair_step 572 v286 v287 s286 (by decide)
private def v288 : Row := ⟨[4586650,0,1643725,0,1096650,0,6428000,0,1756875,0,8198750,0,1482500,0,1953125,0,1562500,0],rfl⟩
private theorem s288 : row 576 = v288 := pair_step 574 v287 v288 s287 (by decide)
private def v289 : Row := ⟨[6230375,0,606900,0,4352500,0,6721650,0,3901250,0,6610625,0,6181250,0,6640625,0,1953125,0],rfl⟩
private theorem s289 : row 578 = v289 := pair_step 576 v288 v289 s288 (by decide)
private def v290 : Row := ⟨[6837275,0,2935475,0,7405400,0,2657250,0,4938125,0,6960625,0,9492500,0,1953125,0,6640625,0],rfl⟩
private theorem s290 : row 580 = v290 := pair_step 578 v289 v290 s289 (by decide)
private def v291 : Row := ⟨[7125,0,2731400,0,769250,0,6256650,0,3103750,0,306875,0,8387500,0,7421875,0,1953125,0],rfl⟩
private theorem s291 : row 582 = v291 := pair_step 580 v290 v291 s290 (by decide)
private def v292 : Row := ⟨[2738525,0,5810350,0,4958525,0,1482750,0,2797500,0,3135000,0,7627500,0,5859375,0,7421875,0],rfl⟩
private theorem s292 : row 584 = v292 := pair_step 582 v291 v292 s291 (by decide)
private def v293 : Row := ⟨[8548875,0,2547775,0,97875,0,7861025,0,353125,0,7275000,0,2993750,0,3906250,0,5859375,0],rfl⟩
private theorem s293 : row 586 = v293 := pair_step 584 v292 v293 s292 (by decide)
private def v294 : Row := ⟨[1331025,0,7412100,0,6843525,0,6901375,0,2694375,0,2940625,0,1403125,0,0,0,3906250,0],rfl⟩
private theorem s294 : row 588 = v294 := pair_step 586 v293 v294 s293 (by decide)
private def v295 : Row := ⟨[8743125,0,7162275,0,5679000,0,5216025,0,4040000,0,4202500,0,7718750,0,5859375,0,0,0],rfl⟩
private theorem s295 : row 590 = v295 := pair_step 588 v294 v295 s294 (by decide)
private def v296 : Row := ⟨[6139775,0,5618850,0,5554150,0,8597500,0,191250,0,4002500,0,3678750,0,0,0,5859375,0],rfl⟩
private theorem s296 : row 592 = v296 := pair_step 590 v295 v296 s295 (by decide)
private def v297 : Row := ⟨[1993000,0,7712400,0,6306375,0,5862275,0,758125,0,2542500,0,5984375,0,3515625,0,0,0],rfl⟩
private theorem s297 : row 594 = v297 := pair_step 592 v296 v297 s296 (by decide)
private def v298 : Row := ⟨[9705400,0,3261850,0,9709150,0,3739875,0,4444375,0,6680000,0,7704375,0,1953125,0,3515625,0],rfl⟩
private theorem s298 : row 596 = v298 := pair_step 594 v297 v298 s297 (by decide)
private def v299 : Row := ⟨[3201625,0,2882525,0,7789375,0,8152900,0,7648125,0,9060625,0,7462500,0,6640625,0,1953125,0],rfl⟩
private theorem s299 : row 598 = v299 := pair_step 596 v298 v299 s298 (by decide)
private def v300 : Row := ⟨[6084150,0,7656725,0,1083525,0,4716000,0,8906875,0,4375,0,8995625,0,1953125,0,6640625,0],rfl⟩
private theorem s300 : row 600 = v300 := pair_step 598 v299 v300 s299 (by decide)
private def v301 : Row := ⟨[3975250,0,3669525,0,3578000,0,3987900,0,7553750,0,53750,0,7059375,0,5468750,0,1953125,0],rfl⟩
private theorem s301 : row 602 = v301 := pair_step 600 v300 v301 s300 (by decide)
private def v302 : Row := ⟨[7644775,0,7869100,0,3358525,0,1554000,0,5000625,0,350625,0,7677500,0,5859375,0,5468750,0],rfl⟩
private theorem s302 : row 604 = v302 := pair_step 602 v301 v302 s301 (by decide)
private def v303 : Row := ⟨[5748250,0,7679650,0,9450375,0,3423525,0,1365625,0,6896875,0,8353125,0,0,0,5859375,0],rfl⟩
private theorem s303 : row 606 = v303 := pair_step 604 v302 v303 s302 (by decide)
private def v304 : Row := ⟨[3662275,0,27100,0,4777900,0,4032000,0,9460000,0,6125000,0,1062500,0,0,0,0,0],rfl⟩
private theorem s304 : row 608 = v304 := pair_step 606 v303 v304 s303 (by decide)
private def v305 : Row := ⟨[3689375,0,9362900,0,4059625,0,8891025,0,1771250,0,418125,0,4062500,0,0,0,0,0],rfl⟩
private theorem s305 : row 610 = v305 := pair_step 608 v304 v305 s304 (by decide)
private def v306 : Row := ⟨[3286650,0,4040100,0,4241650,0,5271875,0,7691250,0,5186875,0,5525625,0,0,0,0,0],rfl⟩
private theorem s306 : row 612 = v306 := pair_step 610 v305 v306 s305 (by decide)
private def v307 : Row := ⟨[7326750,0,5169275,0,7762000,0,3477900,0,7473750,0,3789375,0,1437500,0,5468750,0,0,0],rfl⟩
private theorem s307 : row 614 = v307 := pair_step 612 v306 v307 s306 (by decide)
private def v308 : Row := ⟨[2730400,0,5317475,0,1149775,0,1583000,0,8460000,0,5708125,0,254375,0,1953125,0,5468750,0],rfl⟩
private theorem s308 : row 616 = v308 := pair_step 614 v307 v308 s307 (by decide)
private def v309 : Row := ⟨[8047875,0,1439400,0,4804375,0,7959150,0,6707500,0,4245000,0,4681250,0,6640625,0,1953125,0],rfl⟩
private theorem s309 : row 618 = v309 := pair_step 616 v308 v309 s308 (by decide)
private def v310 : Row := ⟨[9487275,0,8987350,0,3214775,0,8009125,0,4828750,0,2579375,0,7717500,0,1953125,0,6640625,0],rfl⟩
private theorem s310 : row 620 = v310 := pair_step 618 v309 v310 s309 (by decide)
private def v311 : Row := ⟨[8709000,0,3545150,0,9652375,0,7359775,0,285000,0,5425625,0,3231250,0,3515625,0,1953125,0],rfl⟩
private theorem s311 : row 622 = v311 := pair_step 620 v310 v311 s310 (by decide)
private def v312 : Row := ⟨[2488525,0,3490350,0,9274150,0,9031500,0,7360000,0,6316250,0,8118125,0,5859375,0,3515625,0],rfl⟩
private theorem s312 : row 624 = v312 := pair_step 622 v311 v312 s311 (by decide)
private def v313 : Row := ⟨[5978875,0,3858400,0,2068500,0,6814150,0,5112500,0,5503125,0,4962500,0,5859375,0,5859375,0],rfl⟩
private theorem s313 : row 626 = v313 := pair_step 624 v312 v313 s312 (by decide)
private def v314 : Row := ⟨[71650,0,1517100,0,2259150,0,8490750,0,3100625,0,7512500,0,331250,0,0,0,5859375,0],rfl⟩
private theorem s314 : row 628 = v314 := pair_step 626 v313 v314 s313 (by decide)
private def v315 : Row := ⟨[1588750,0,5657275,0,2424625,0,7737900,0,8877500,0,8508750,0,6890625,0,3906250,0,0,0],rfl⟩
private theorem s315 : row 630 = v315 := pair_step 628 v314 v315 s314 (by decide)
private def v316 : Row := ⟨[7246025,0,3992600,0,7007275,0,993125,0,6363125,0,3793125,0,4247500,0,0,0,3906250,0],rfl⟩
private theorem s316 : row 632 = v316 := pair_step 630 v315 v316 s315 (by decide)
private def v317 : Row := ⟨[1473000,0,2891775,0,2092625,0,7827900,0,2861250,0,505000,0,1031250,0,7421875,0,0,0],rfl⟩
private theorem s317 : row 634 = v317 := pair_step 632 v316 v317 s316 (by decide)
private def v318 : Row := ⟨[4364775,0,6248100,0,3934150,0,9332375,0,5991250,0,1376875,0,4523125,0,1953125,0,7421875,0],rfl⟩
private theorem s318 : row 636 = v318 := pair_step 634 v317 v318 s317 (by decide)
private def v319 : Row := ⟨[847250,0,1746275,0,866250,0,1452900,0,4985625,0,7788750,0,5650000,0,6640625,0,1953125,0],rfl⟩
private theorem s319 : row 638 = v319 := pair_step 636 v318 v319 s318 (by decide)
private def v320 : Row := ⟨[2593525,0,9271100,0,7158525,0,427250,0,4422500,0,1013750,0,1751875,0,1953125,0,6640625,0],rfl⟩
private theorem s320 : row 640 = v320 := pair_step 638 v319 v320 s319 (by decide)
private def v321 : Row := ⟨[2099000,0,3920775,0,2976750,0,5825400,0,4735000,0,2750625,0,4715625,0,1562500,0,1953125,0],rfl⟩
private theorem s321 : row 642 = v321 := pair_step 640 v320 v321 s320 (by decide)
private def v322 : Row := ⟨[6019775,0,8689725,0,439775,0,87125,0,2063125,0,7360000,0,5043125,0,5859375,0,1562500,0],rfl⟩
private theorem s322 : row 644 = v322 := pair_step 642 v321 v322 s321 (by decide)
private def v323 : Row := ⟨[4943875,0,8271525,0,8811625,0,1626650,0,5734375,0,8953125,0,634375,0,1953125,0,5859375,0],rfl⟩
private theorem s323 : row 646 = v323 := pair_step 644 v322 v323 s322 (by decide)
private def v324 : Row := ⟨[3449775,0,2507100,0,459150,0,4262000,0,5100625,0,3196875,0,5068750,0,0,0,1953125,0],rfl⟩
private theorem s324 : row 648 = v324 := pair_step 646 v323 v324 s323 (by decide)
private def v325 : Row := ⟨[5956875,0,9326650,0,383375,0,8787900,0,9733750,0,5036875,0,4484375,0,7812500,0,0,0],rfl⟩
private theorem s325 : row 650 = v325 := pair_step 648 v324 v325 s324 (by decide)
private def v326 : Row := ⟨[5517900,0,7600,0,9163525,0,7089375,0,7925625,0,5680625,0,5703750,0,0,0,7812500,0],rfl⟩
private theorem s326 : row 652 = v326 := pair_step 650 v325 v326 s325 (by decide)
private def v327 : Row := ⟨[5525500,0,489275,0,6485750,0,552900,0,592500,0,8314375,0,2812500,0,9375000,0,0,0],rfl⟩
private theorem s327 : row 654 = v327 := pair_step 652 v326 v327 s326 (by decide)
private def v328 : Row := ⟨[6014775,0,4491225,0,7515400,0,7066125,0,8756875,0,9311250,0,6838750,0,1953125,0,9375000,0],rfl⟩
private theorem s328 : row 656 = v328 := pair_step 654 v327 v328 s327 (by decide)
private def v329 : Row := ⟨[740375,0,9271900,0,1443750,0,3477900,0,6388750,0,6020000,0,8415625,0,6640625,0,1953125,0],rfl⟩
private theorem s329 : row 658 = v329 := pair_step 656 v328 v329 s328 (by decide)
private def v330 : Row := ⟨[246650,0,1086100,0,6274150,0,8923500,0,9641250,0,1166875,0,6723750,0,1953125,0,6640625,0],rfl⟩
private theorem s330 : row 660 = v330 := pair_step 658 v329 v330 s329 (by decide)
private def v331 : Row := ⟨[1332750,0,6358900,0,6598000,0,8369150,0,5278750,0,7653750,0,9559375,0,9375000,0,1953125,0],rfl⟩
private theorem s331 : row 662 = v331 := pair_step 660 v330 v331 s330 (by decide)
private def v332 : Row := ⟨[7691650,0,420350,0,3417900,0,9486500,0,828750,0,9341250,0,4311875,0,5859375,0,9375000,0],rfl⟩
private theorem s332 : row 664 = v332 := pair_step 662 v331 v332 s331 (by decide)
private def v333 : Row := ⟨[8112000,0,8809650,0,1945375,0,751650,0,7137500,0,3575000,0,3181250,0,7812500,0,5859375,0],rfl⟩
private theorem s333 : row 666 = v333 := pair_step 664 v332 v333 s332 (by decide)
private def v334 : Row := ⟨[7156025,0,3387725,0,549775,0,4627000,0,7647500,0,8803125,0,1603125,0,0,0,7812500,0],rfl⟩
private theorem s334 : row 668 = v334 := pair_step 666 v333 v334 s333 (by decide)
private def v335 : Row := ⟨[778125,0,4355400,0,7310875,0,9306650,0,8246250,0,5627500,0,4656250,0,1953125,0,0,0],rfl⟩
private theorem s335 : row 670 = v335 := pair_step 668 v334 v335 s334 (by decide)
private def v336 : Row := ⟨[5133525,0,6147600,0,6022900,0,5591875,0,4566250,0,6943125,0,5988125,0,0,0,1953125,0],rfl⟩
private theorem s336 : row 672 = v336 := pair_step 670 v335 v336 s335 (by decide)
private def v337 : Row := ⟨[1515500,0,7336775,0,8832000,0,2356025,0,4573750,0,3780000,0,4828125,0,1562500,0,0,0],rfl⟩
private theorem s337 : row 674 = v337 := pair_step 672 v336 v337 s336 (by decide)
private def v338 : Row := ⟨[8852275,0,8249975,0,1346650,0,4159250,0,8944375,0,6073750,0,3295000,0,1953125,0,1562500,0],rfl⟩
private theorem s338 : row 676 = v338 := pair_step 674 v337 v338 s337 (by decide)
private def v339 : Row := ⟨[7336625,0,188150,0,2240000,0,9346650,0,5057500,0,4798125,0,1259375,0,6640625,0,1953125,0],rfl⟩
private theorem s339 : row 678 = v339 := pair_step 676 v338 v339 s338 (by decide)
private def v340 : Row := ⟨[7524775,0,6307350,0,3686650,0,1857250,0,2906875,0,8898125,0,8961250,0,1953125,0,6640625,0],rfl⟩
private theorem s340 : row 680 = v340 := pair_step 678 v339 v340 s339 (by decide)
private def v341 : Row := ⟨[4066500,0,2656400,0,4500500,0,4444150,0,5822500,0,6463125,0,6043750,0,7421875,0,1953125,0],rfl⟩
private theorem s341 : row 682 = v341 := pair_step 680 v340 v341 s340 (by decide)
private def v342 : Row := ⟨[6722900,0,4463475,0,5708525,0,3635875,0,5610000,0,8353750,0,2018125,0,5859375,0,7421875,0],rfl⟩
private theorem s342 : row 684 = v342 := pair_step 682 v341 v342 s341 (by decide)
private def v343 : Row := ⟨[1420750,0,3129025,0,2563500,0,7314150,0,3462500,0,4993750,0,884375,0,3906250,0,5859375,0],rfl⟩
private theorem s343 : row 686 = v343 := pair_step 684 v342 v343 s342 (by decide)
private def v344 : Row := ⟨[4549775,0,4549600,0,3702900,0,3335750,0,2928750,0,893750,0,5559375,0,0,0,3906250,0],rfl⟩
private theorem s344 : row 688 = v344 := pair_step 686 v343 v344 s343 (by decide)
private def v345 : Row := ⟨[9099375,0,4024775,0,3285250,0,6559775,0,8321250,0,6374375,0,5453125,0,5859375,0,0,0],rfl⟩
private theorem s345 : row 690 = v345 := pair_step 688 v344 v345 s344 (by decide)
private def v346 : Row := ⟨[3358525,0,7178225,0,2663525,0,7828750,0,8003750,0,3674375,0,1194375,0,0,0,5859375,0],rfl⟩
private theorem s346 : row 692 = v346 := pair_step 690 v345 v346 s345 (by decide)
private def v347 : Row := ⟨[771125,0,3512400,0,6787625,0,4643525,0,8945625,0,2526875,0,5125000,0,3515625,0,0,0],rfl⟩
private theorem s347 : row 694 = v347 := pair_step 692 v346 v347 s346 (by decide)
private def v348 : Row := ⟨[4283525,0,6196225,0,4177900,0,221125,0,8506875,0,7289375,0,9516875,0,1953125,0,3515625,0],rfl⟩
private theorem s348 : row 696 = v348 := pair_step 694 v347 v348 s347 (by decide)
private def v349 : Row := ⟨[714125,0,9260650,0,8723750,0,4606025,0,4898125,0,216875,0,1759375,0,6640625,0,1953125,0],rfl⟩
private theorem s349 : row 698 = v349 := pair_step 696 v348 v349 s348 (by decide)
private def v350 : Row := ⟨[209150,0,7747350,0,2521025,0,6181625,0,5703750,0,770000,0,4558125,0,1953125,0,6640625,0],rfl⟩
private theorem s350 : row 700 = v350 := pair_step 698 v349 v350 s349 (by decide)
private def v351 : Row := ⟨[7956500,0,4141400,0,199875,0,3034775,0,506875,0,5038125,0,1981250,0,5468750,0,1953125,0],rfl⟩
private theorem s351 : row 702 = v351 := pair_step 700 v350 v351 s350 (by decide)
private def v352 : Row := ⟨[2332275,0,7537850,0,4577275,0,7535250,0,8594375,0,491250,0,4021250,0,5859375,0,5468750,0],rfl⟩
private theorem s352 : row 704 = v352 := pair_step 702 v351 v352 s351 (by decide)
private def v353 : Row := ⟨[104500,0,8417150,0,2462875,0,4907900,0,8381250,0,9303125,0,1556250,0,0,0,5859375,0],rfl⟩
private theorem s353 : row 706 = v353 := pair_step 704 v352 v353 s352 (by decide)
private def v354 : Row := ⟨[8521650,0,6383350,0,1324775,0,3903875,0,2663125,0,4859375,0,3265625,0,0,0,0,0],rfl⟩
private theorem s354 : row 708 = v354 := pair_step 706 v353 v354 s353 (by decide)
private def v355 : Row := ⟨[5139375,0,2084775,0,7447125,0,7578525,0,4099375,0,3371250,0,4921875,0,0,0,0,0],rfl⟩
private theorem s355 : row 710 = v355 := pair_step 708 v354 v355 s354 (by decide)
private def v356 : Row := ⟨[7224150,0,7396350,0,4163525,0,5596875,0,660000,0,1733750,0,6947500,0,0,0,0,0],rfl⟩
private theorem s356 : row 712 = v356 := pair_step 710 v355 v356 s355 (by decide)
private def v357 : Row := ⟨[4854875,0,8156775,0,7774500,0,8587275,0,7848750,0,648750,0,1750000,0,5468750,0,0,0],rfl⟩
private theorem s357 : row 714 = v357 := pair_step 712 v356 v357 s356 (by decide)
private def v358 : Row := ⟨[3246025,0,6533100,0,5462275,0,4626750,0,9397500,0,9051875,0,2066875,0,1953125,0,5468750,0],rfl⟩
private theorem s358 : row 716 = v358 := pair_step 714 v357 v358 s357 (by decide)
private def v359 : Row := ⟨[13500,0,2895650,0,6832500,0,4099775,0,51250,0,7901250,0,7962500,0,6640625,0,1953125,0],rfl⟩
private theorem s359 : row 718 = v359 := pair_step 716 v358 v359 s358 (by decide)
private def v360 : Row := ⟨[2909150,0,7749850,0,5902275,0,21625,0,453750,0,2173125,0,9139375,0,1953125,0,6640625,0],rfl⟩
private theorem s360 : row 720 = v360 := pair_step 718 v359 v360 s359 (by decide)
private def v361 : Row := ⟨[893375,0,2610775,0,6977375,0,3359775,0,3003750,0,9238125,0,5184375,0,3515625,0,1953125,0],rfl⟩
private theorem s361 : row 722 = v361 := pair_step 720 v360 v361 s360 (by decide)
private def v362 : Row := ⟨[3504150,0,6127850,0,7055400,0,7122125,0,1969375,0,1378750,0,6415000,0,5859375,0,3515625,0],rfl⟩
private theorem s362 : row 724 = v362 := pair_step 722 v361 v362 s361 (by decide)
private def v363 : Row := ⟨[9632000,0,2799025,0,3206000,0,6423525,0,6268750,0,2831250,0,3243750,0,5859375,0,5859375,0],rfl⟩
private theorem s363 : row 726 = v363 := pair_step 724 v362 v363 s362 (by decide)
private def v364 : Row := ⟨[2665400,0,9279600,0,4352900,0,81375,0,8803750,0,7028125,0,581250,0,0,0,5859375,0],rfl⟩
private theorem s364 : row 728 = v364 := pair_step 726 v363 v364 s363 (by decide)
private def v365 : Row := ⟨[2179375,0,2051025,0,9640250,0,9628525,0,9252500,0,2477500,0,1109375,0,3906250,0,0,0],rfl⟩
private theorem s365 : row 730 = v365 := pair_step 728 v364 v365 s364 (by decide)
private def v366 : Row := ⟨[4230400,0,1333225,0,5835400,0,458750,0,4019375,0,6980625,0,9575625,0,0,0,3906250,0],rfl⟩
private theorem s366 : row 732 = v366 := pair_step 730 v365 v366 s365 (by decide)
private def v367 : Row := ⟨[5563625,0,1348025,0,9448875,0,5593525,0,5189375,0,4005000,0,2515625,0,7421875,0,0,0],rfl⟩
private theorem s367 : row 734 = v367 := pair_step 732 v366 v367 s366 (by decide)
private def v368 : Row := ⟨[6911650,0,7698100,0,4418525,0,7219875,0,3803750,0,7455000,0,6335625,0,1953125,0,7421875,0],rfl⟩
private theorem s368 : row 736 = v368 := pair_step 734 v367 v368 s367 (by decide)
private def v369 : Row := ⟨[4844125,0,6093150,0,2035000,0,3140400,0,4188750,0,4413750,0,8150000,0,6640625,0,1953125,0],rfl⟩
private theorem s369 : row 738 = v369 := pair_step 736 v368 v369 s368 (by decide)
private def v370 : Row := ⟨[1171650,0,8658600,0,7189775,0,564750,0,8641250,0,9201250,0,9033125,0,1953125,0,6640625,0],rfl⟩
private theorem s370 : row 740 = v370 := pair_step 738 v369 v370 s369 (by decide)
private def v371 : Row := ⟨[64625,0,9392650,0,8817375,0,4637900,0,7453750,0,5391250,0,3934375,0,1562500,0,1953125,0],rfl⟩
private theorem s371 : row 742 = v371 := pair_step 740 v370 v371 s370 (by decide)
private def v372 : Row := ⟨[9457275,0,6483475,0,642900,0,7865250,0,7219375,0,7110000,0,5293125,0,5859375,0,1562500,0],rfl⟩
private theorem s372 : row 744 = v372 := pair_step 742 v371 v372 s371 (by decide)
private def v373 : Row := ⟨[6175125,0,3462150,0,6355375,0,5220400,0,1031250,0,1203125,0,3993750,0,1953125,0,5859375,0],rfl⟩
private theorem s373 : row 746 = v373 := pair_step 744 v372 v373 s372 (by decide)
private def v374 : Row := ⟨[9637275,0,3863350,0,4193525,0,5149500,0,3772500,0,3493750,0,3365625,0,0,0,1953125,0],rfl⟩
private theorem s374 : row 748 = v374 := pair_step 746 v373 v374 s373 (by decide)
private def v375 : Row := ⟨[3735000,0,7439150,0,9474000,0,209775,0,8155625,0,9552500,0,1828125,0,7812500,0,0,0],rfl⟩
private theorem s375 : row 750 = v375 := pair_step 748 v374 v375 s374 (by decide)
private def v376 : Row := ⟨[1408525,0,3051350,0,2991650,0,3742500,0,503750,0,5743125,0,5172500,0,0,0,7812500,0],rfl⟩
private theorem s376 : row 752 = v376 := pair_step 750 v375 v376 s375 (by decide)
private def v377 : Row := ⟨[4459875,0,2226775,0,9467000,0,6599775,0,4873750,0,8689375,0,5468750,0,9375000,0,0,0],rfl⟩
private theorem s377 : row 754 = v377 := pair_step 752 v376 v377 s376 (by decide)
private def v378 : Row := ⟨[6686650,0,8128725,0,265400,0,7609875,0,3444375,0,8358125,0,8651250,0,1953125,0,9375000,0],rfl⟩
private theorem s378 : row 756 = v378 := pair_step 754 v377 v378 s377 (by decide)
private def v379 : Row := ⟨[5049750,0,4790650,0,9565625,0,6806025,0,1685625,0,5379375,0,368750,0,6640625,0,1953125,0],rfl⟩
private theorem s379 : row 758 = v379 := pair_step 756 v378 v379 s378 (by decide)
private def v380 : Row := ⟨[74775,0,3051725,0,9508525,0,5467250,0,2922500,0,8182500,0,333125,0,1953125,0,6640625,0],rfl⟩
private theorem s380 : row 760 = v380 := pair_step 758 v379 v380 s379 (by decide)
private def v381 : Row := ⟨[3126500,0,6518275,0,9235500,0,6087900,0,7997500,0,9122500,0,6043750,0,9375000,0,1953125,0],rfl⟩
private theorem s381 : row 762 = v381 := pair_step 760 v380 v381 s380 (by decide)
private def v382 : Row := ⟨[9644775,0,5089100,0,2136650,0,5467750,0,6766250,0,4013125,0,6515000,0,5859375,0,9375000,0],rfl⟩
private theorem s382 : row 764 = v382 := pair_step 762 v381 v382 s381 (by decide)
private def v383 : Row := ⟨[4968250,0,8062775,0,3707875,0,4423525,0,6340625,0,512500,0,1853125,0,7812500,0,5859375,0],rfl⟩
private theorem s383 : row 766 = v383 := pair_step 764 v382 v383 s382 (by decide)
private def v384 : Row := ⟨[3265400,0,290850,0,2018525,0,3092625,0,9053750,0,115625,0,7712500,0,0,0,7812500,0],rfl⟩
private theorem s384 : row 768 = v384 := pair_step 766 v383 v384 s383 (by decide)
private def v385 : Row := ⟨[3556250,0,2233525,0,6557750,0,5884775,0,4715000,0,1158750,0,5125000,0,1953125,0,0,0],rfl⟩
private theorem s385 : row 770 = v385 := pair_step 768 v384 v385 s384 (by decide)
private def v386 : Row := ⟨[5789775,0,7081975,0,710400,0,7245000,0,1831875,0,3880625,0,9363125,0,0,0,1953125,0],rfl⟩
private theorem s386 : row 772 = v386 := pair_step 770 v385 v386 s385 (by decide)
private def v387 : Row := ⟨[3106125,0,636775,0,5485125,0,3012275,0,1042500,0,1030000,0,8656250,0,1562500,0,0,0],rfl⟩
private theorem s387 : row 774 = v387 := pair_step 772 v386 v387 s386 (by decide)
private def v388 : Row := ⟨[3742900,0,6262475,0,1987275,0,5406125,0,506875,0,7855000,0,5107500,0,1953125,0,1562500,0],rfl⟩
private theorem s388 : row 776 = v388 := pair_step 774 v387 v388 s387 (by decide)
private def v389 : Row := ⟨[239750,0,4456900,0,5596250,0,643525,0,6213750,0,6891875,0,2196875,0,6640625,0,1953125,0],rfl⟩
private theorem s389 : row 778 = v389 := pair_step 776 v388 v389 s388 (by decide)
private def v390 : Row := ⟨[4696650,0,3038600,0,6217900,0,2619750,0,4781875,0,4976250,0,8430000,0,1953125,0,6640625,0],rfl⟩
private theorem s390 : row 780 = v390 := pair_step 778 v389 v390 s389 (by decide)
private def v391 : Row := ⟨[7735250,0,5315775,0,1981750,0,6928525,0,8541250,0,6760000,0,9559375,0,7421875,0,1953125,0],rfl⟩
private theorem s391 : row 782 = v391 := pair_step 780 v390 v391 s390 (by decide)
private def v392 : Row := ⟨[3285400,0,8194725,0,8802275,0,5398375,0,2563125,0,7713125,0,6174375,0,5859375,0,7421875,0],rfl⟩
private theorem s392 : row 784 = v392 := pair_step 782 v391 v392 s391 (by decide)
private def v393 : Row := ⟨[1714500,0,4491525,0,6591625,0,7157900,0,6571875,0,6618750,0,4634375,0,3906250,0,5859375,0],rfl⟩
private theorem s393 : row 786 = v393 := pair_step 784 v392 v393 s392 (by decide)
private def v394 : Row := ⟨[6206025,0,8718350,0,8765400,0,7192000,0,7069375,0,2753125,0,9715625,0,0,0,3906250,0],rfl⟩
private theorem s394 : row 788 = v394 := pair_step 786 v393 v394 s393 (by decide)
private def v395 : Row := ⟨[5158750,0,9481025,0,500875,0,4387900,0,2836875,0,2686875,0,9046875,0,5859375,0,0,0],rfl⟩
private theorem s395 : row 790 = v395 := pair_step 788 v394 v395 s394 (by decide)
private def v396 : Row := ⟨[4874150,0,7956350,0,4069775,0,2763125,0,191250,0,7252500,0,8475625,0,0,0,5859375,0],rfl⟩
private theorem s396 : row 792 = v396 := pair_step 790 v395 v396 s395 (by decide)
private def v397 : Row := ⟨[3064875,0,5953025,0,4925125,0,5768525,0,7367500,0,6417500,0,359375,0,3515625,0,0,0],rfl⟩
private theorem s397 : row 794 = v397 := pair_step 792 v396 v397 s396 (by decide)
private def v398 : Row := ⟨[9017900,0,536850,0,8802900,0,218000,0,6710000,0,2039375,0,1563750,0,1953125,0,3515625,0],rfl⟩
private theorem s398 : row 796 = v398 := pair_step 794 v397 v398 s397 (by decide)
private def v399 : Row := ⟨[9554750,0,795025,0,5361250,0,9262275,0,2148125,0,5045000,0,1915625,0,6640625,0,1953125,0],rfl⟩
private theorem s399 : row 798 = v399 := pair_step 796 v398 v399 s398 (by decide)
private def v400 : Row := ⟨[584150,0,1197350,0,442900,0,9209750,0,6406875,0,5441875,0,120625,0,1953125,0,6640625,0],rfl⟩
private theorem s400 : row 800 = v400 := pair_step 798 v399 v400 s399 (by decide)
private def v401 : Row := ⟨[1781500,0,7347650,0,337375,0,6378525,0,3225625,0,4163125,0,2762500,0,5468750,0,1953125,0],rfl⟩
private theorem s401 : row 802 = v401 := pair_step 800 v400 v401 s400 (by decide)
private def v402 : Row := ⟨[9129150,0,2519100,0,8139775,0,3360250,0,6328750,0,4538125,0,365000,0,5859375,0,5468750,0],rfl⟩
private theorem s402 : row 804 = v402 := pair_step 802 v401 v402 s401 (by decide)
private def v403 : Row := ⟨[1882625,0,170275,0,6803500,0,6782900,0,5631250,0,5850000,0,618750,0,0,0,5859375,0],rfl⟩
private theorem s403 : row 806 = v403 := pair_step 804 v402 v403 s402 (by decide)
private def v404 : Row := ⟨[2052900,0,239600,0,6074775,0,1432000,0,9538125,0,7500000,0,5468750,0,0,0,0,0],rfl⟩
private theorem s404 : row 808 = v404 := pair_step 806 v403 v404 s403 (by decide)
private def v405 : Row := ⟨[2292500,0,3400400,0,678375,0,2750400,0,6427500,0,465000,0,1875000,0,0,0,0,0],rfl⟩
private theorem s405 : row 810 = v405 := pair_step 808 v404 v405 s404 (by decide)
private def v406 : Row := ⟨[5692900,0,205725,0,8382275,0,1625000,0,7300625,0,2186875,0,8369375,0,0,0,0,0],rfl⟩
private theorem s406 : row 812 = v406 := pair_step 810 v405 v406 s405 (by decide)
private def v407 : Row := ⟨[5898625,0,8019275,0,5443250,0,6274775,0,8223750,0,1414375,0,7921875,0,5468750,0,0,0],rfl⟩
private theorem s407 : row 814 = v407 := pair_step 812 v406 v407 s406 (by decide)
private def v408 : Row := ⟨[4152275,0,8920600,0,399775,0,1420500,0,4475625,0,6536250,0,3879375,0,1953125,0,5468750,0],rfl⟩
private theorem s408 : row 816 = v408 := pair_step 814 v407 v408 s407 (by decide)
private def v409 : Row := ⟨[3307250,0,9039400,0,4563750,0,8443525,0,3160625,0,5698125,0,7337500,0,6640625,0,1953125,0],rfl⟩
private theorem s409 : row 818 = v409 := pair_step 816 v408 v409 s408 (by decide)
private def v410 : Row := ⟨[2581025,0,9637350,0,5074150,0,3362250,0,9750625,0,5673125,0,795625,0,1953125,0,6640625,0],rfl⟩
private theorem s410 : row 820 = v410 := pair_step 818 v409 v410 s409 (by decide)
private def v411 : Row := ⟨[2452750,0,4410775,0,7818000,0,3656650,0,5722500,0,7191250,0,3231250,0,3515625,0,1953125,0],rfl⟩
private theorem s411 : row 822 = v411 := pair_step 820 v410 v411 s410 (by decide)
private def v412 : Row := ⟨[6863525,0,4077850,0,7180400,0,4822125,0,485000,0,347500,0,4711875,0,5859375,0,3515625,0],rfl⟩
private theorem s412 : row 824 = v412 := pair_step 822 v411 v412 s411 (by decide)
private def v413 : Row := ⟨[1175750,0,2520900,0,5906000,0,6423525,0,7425000,0,4065625,0,7384375,0,5859375,0,5859375,0],rfl⟩
private theorem s413 : row 826 = v413 := pair_step 824 v412 v413 s412 (by decide)
private def v414 : Row := ⟨[3696650,0,4542100,0,4884150,0,8859500,0,8647500,0,684375,0,831250,0,0,0,5859375,0],rfl⟩
private theorem s414 : row 828 = v414 := pair_step 826 v413 v414 s413 (by decide)
private def v415 : Row := ⟨[8238750,0,7038525,0,6699625,0,8003525,0,9627500,0,352500,0,1187500,0,3906250,0,0,0],rfl⟩
private theorem s415 : row 830 = v415 := pair_step 828 v414 v415 s414 (by decide)
private def v416 : Row := ⟨[5511650,0,7658225,0,8960400,0,5393125,0,5581875,0,4308750,0,5138125,0,0,0,3906250,0],rfl⟩
private theorem s416 : row 832 = v416 := pair_step 830 v415 v416 s415 (by decide)
private def v417 : Row := ⟨[3404250,0,6444900,0,4695750,0,5702900,0,7517500,0,1645625,0,93750,0,7421875,0,0,0],rfl⟩
private theorem s417 : row 834 = v417 := pair_step 832 v416 v417 s416 (by decide)
private def v418 : Row := ⟨[83525,0,554350,0,5293525,0,8623000,0,5522500,0,7673750,0,8148125,0,1953125,0,7421875,0],rfl⟩
private theorem s418 : row 836 = v418 := pair_step 834 v417 v418 s417 (by decide)
private def v419 : Row := ⟨[637875,0,5361900,0,8672500,0,3265400,0,3391875,0,4945000,0,6743750,0,6640625,0,1953125,0],rfl⟩
private theorem s419 : row 838 = v419 := pair_step 836 v418 v419 s418 (by decide)
private def v420 : Row := ⟨[5999775,0,1405475,0,3705400,0,2264750,0,7000625,0,1763750,0,6548750,0,1953125,0,6640625,0],rfl⟩
private theorem s420 : row 840 = v420 := pair_step 838 v419 v420 s419 (by decide)
private def v421 : Row := ⟨[7405250,0,7833275,0,8408000,0,7747275,0,406875,0,2172500,0,9012500,0,1562500,0,1953125,0],rfl⟩
private theorem s421 : row 842 = v421 := pair_step 840 v420 v421 s420 (by decide)
private def v422 : Row := ⟨[5472900,0,9355350,0,3189775,0,5487125,0,6516250,0,1000625,0,5543125,0,5859375,0,1562500,0],rfl⟩
private theorem s422 : row 844 = v422 := pair_step 842 v421 v422 s421 (by decide)
private def v423 : Row := ⟨[5062625,0,9199650,0,5461625,0,9204775,0,6093750,0,7125000,0,3446875,0,1953125,0,5859375,0],rfl⟩
private theorem s423 : row 846 = v423 := pair_step 844 v422 v423 s422 (by decide)
private def v424 : Row := ⟨[4496650,0,2485225,0,6365400,0,3693250,0,6350625,0,7696875,0,1662500,0,0,0,1953125,0],rfl⟩
private theorem s424 : row 848 = v424 := pair_step 846 v423 v424 s423 (by decide)
private def v425 : Row := ⟨[6981875,0,4379775,0,8408375,0,7647275,0,6577500,0,8208750,0,5031250,0,7812500,0,0,0],rfl⟩
private theorem s425 : row 850 = v425 := pair_step 848 v424 v425 s424 (by decide)
private def v426 : Row := ⟨[1596025,0,5313850,0,1116650,0,5864375,0,6753750,0,9711875,0,4641250,0,0,0,7812500,0],rfl⟩
private theorem s426 : row 852 = v426 := pair_step 850 v425 v426 s425 (by decide)
private def v427 : Row := ⟨[6909875,0,839275,0,338875,0,5224775,0,9155000,0,3205000,0,4218750,0,9375000,0,0,0],rfl⟩
private theorem s427 : row 854 = v427 := pair_step 852 v426 v427 s426 (by decide)
private def v428 : Row := ⟨[7749150,0,3172475,0,3171650,0,1903625,0,2038125,0,1545625,0,698125,0,1953125,0,9375000,0],rfl⟩
private theorem s428 : row 856 = v428 := pair_step 854 v427 v428 s427 (by decide)
private def v429 : Row := ⟨[1156000,0,4996900,0,3625000,0,8571650,0,6748125,0,8645000,0,7946875,0,6640625,0,1953125,0],rfl⟩
private theorem s429 : row 858 = v429 := pair_step 856 v428 v429 s428 (by decide)
private def v430 : Row := ⟨[6152900,0,8142350,0,9227275,0,3573500,0,110000,0,9338750,0,3708125,0,1953125,0,6640625,0],rfl⟩
private theorem s430 : row 860 = v430 := pair_step 858 v429 v430 s429 (by decide)
private def v431 : Row := ⟨[4529625,0,9412025,0,5623000,0,8103525,0,950625,0,4731875,0,8387500,0,9375000,0,1953125,0],rfl⟩
private theorem s431 : row 862 = v431 := pair_step 860 v430 v431 s430 (by decide)
private def v432 : Row := ⟨[4176025,0,5070350,0,3199150,0,1058375,0,6844375,0,2591250,0,8718125,0,5859375,0,9375000,0],rfl⟩
private theorem s432 : row 864 = v432 := pair_step 862 v431 v432 s431 (by decide)
private def v433 : Row := ⟨[9246375,0,8097150,0,7032875,0,8486025,0,5543750,0,1356250,0,6384375,0,7812500,0,5859375,0],rfl⟩
private theorem s433 : row 866 = v433 := pair_step 864 v432 v433 s432 (by decide)
private def v434 : Row := ⟨[7577900,0,4225225,0,1924775,0,8980125,0,4600625,0,5100000,0,4056250,0,0,0,7812500,0],rfl⟩
private theorem s434 : row 868 = v434 := pair_step 866 v433 v434 s433 (by decide)
private def v435 : Row := ⟨[2037500,0,8705400,0,5414000,0,8712900,0,1183750,0,596250,0,1687500,0,1953125,0,0,0],rfl⟩
private theorem s435 : row 870 = v435 := pair_step 868 v434 v435 s434 (by decide)
private def v436 : Row := ⟨[977275,0,7235100,0,9460400,0,4601250,0,3003750,0,4724375,0,2972500,0,0,0,1953125,0],rfl⟩
private theorem s436 : row 872 = v436 := pair_step 870 v435 v436 s435 (by decide)
private def v437 : Row := ⟨[8212375,0,577400,0,9560125,0,6012275,0,7276875,0,2186250,0,8578125,0,1562500,0,0,0],rfl⟩
private theorem s437 : row 874 = v437 := pair_step 872 v436 v437 s436 (by decide)
private def v438 : Row := ⟨[8789775,0,5446850,0,3018525,0,403000,0,5741250,0,3776875,0,6920000,0,1953125,0,1562500,0],rfl⟩
private theorem s438 : row 876 = v438 := pair_step 874 v437 v438 s437 (by decide)
private def v439 : Row := ⟨[4471000,0,3647525,0,4655625,0,143525,0,7370000,0,3126250,0,8993750,0,6640625,0,1953125,0],rfl⟩
private theorem s439 : row 878 = v439 := pair_step 876 v438 v439 s438 (by decide)
private def v440 : Row := ⟨[8118525,0,2894850,0,5233525,0,4944750,0,797500,0,4960625,0,7898750,0,1953125,0,6640625,0],rfl⟩
private theorem s440 : row 880 = v440 := pair_step 878 v439 v440 s439 (by decide)
private def v441 : Row := ⟨[1247750,0,943900,0,2978625,0,3944150,0,1494375,0,1197500,0,9168750,0,7421875,0,1953125,0],rfl⟩
private theorem s441 : row 882 = v441 := pair_step 880 v440 v441 s440 (by decide)
private def v442 : Row := ⟨[2191650,0,7238475,0,4474150,0,6770250,0,3422500,0,1213125,0,565000,0,5859375,0,7421875,0],rfl⟩
private theorem s442 : row 884 = v442 := pair_step 882 v441 v442 s441 (by decide)
private def v443 : Row := ⟨[9430125,0,6635275,0,2416625,0,7392275,0,9681250,0,2384375,0,4478125,0,3906250,0,5859375,0],rfl⟩
private theorem s443 : row 886 = v443 := pair_step 884 v442 v443 s442 (by decide)
private def v444 : Row := ⟨[6299775,0,387100,0,2499775,0,8704500,0,5350625,0,8518750,0,4106250,0,0,0,3906250,0],rfl⟩
private theorem s444 : row 888 = v444 := pair_step 886 v443 v444 s443 (by decide)
private def v445 : Row := ⟨[6686875,0,3999775,0,7091500,0,8466025,0,7118125,0,2905625,0,8734375,0,5859375,0,0,0],rfl⟩
private theorem s445 : row 890 = v445 := pair_step 888 v444 v445 s444 (by decide)
private def v446 : Row := ⟨[921025,0,7953225,0,7275,0,3166250,0,6050625,0,4971250,0,5991250,0,0,0,5859375,0],rfl⟩
private theorem s446 : row 892 = v446 := pair_step 890 v445 v446 s445 (by decide)
private def v447 : Row := ⟨[8874250,0,5268650,0,718875,0,9237275,0,5789375,0,4448750,0,1453125,0,3515625,0,0,0],rfl⟩
private theorem s447 : row 894 = v447 := pair_step 892 v446 v447 s446 (by decide)
private def v448 : Row := ⟨[4377275,0,5814975,0,4052900,0,3730500,0,8819375,0,695625,0,3376250,0,1953125,0,3515625,0],rfl⟩
private theorem s448 : row 896 = v448 := pair_step 894 v447 v448 s447 (by decide)
private def v449 : Row := ⟨[426625,0,6782525,0,7467500,0,2590400,0,9163750,0,4013750,0,7931250,0,6640625,0,1953125,0],rfl⟩
private theorem s449 : row 898 = v449 := pair_step 896 v448 v449 s448 (by decide)
private def v450 : Row := ⟨[7209150,0,7537975,0,4614775,0,4034750,0,1250625,0,4254375,0,5448750,0,1953125,0,6640625,0],rfl⟩
private theorem s450 : row 900 = v450 := pair_step 898 v449 v450 s449 (by decide)
private def v451 : Row := ⟨[4981500,0,3522650,0,3990500,0,4253525,0,5944375,0,7194375,0,9403125,0,5468750,0,1953125,0],rfl⟩
private theorem s451 : row 902 = v451 := pair_step 900 v450 v451 s450 (by decide)
private def v452 : Row := ⟨[8504150,0,2578475,0,4280400,0,8560250,0,7969375,0,2725625,0,6474375,0,5859375,0,5468750,0],rfl⟩
private theorem s452 : row 904 = v452 := pair_step 902 v451 v452 s451 (by decide)
private def v453 : Row := ⟨[1317000,0,2470275,0,2941000,0,9048525,0,2881250,0,6303125,0,5540625,0,0,0,5859375,0],rfl⟩
private theorem s453 : row 906 = v453 := pair_step 904 v452 v453 s452 (by decide)
private def v454 : Row := ⟨[3787275,0,1127100,0,9262275,0,6382000,0,788125,0,4281250,0,7671875,0,0,0,0,0],rfl⟩
private theorem s454 : row 908 = v454 := pair_step 906 v453 v454 s453 (by decide)
private def v455 : Row := ⟨[4914375,0,3544150,0,3284625,0,4172275,0,8755625,0,1465000,0,4687500,0,0,0,0,0],rfl⟩
private theorem s455 : row 910 = v455 := pair_step 908 v454 v455 s454 (by decide)
private def v456 : Row := ⟨[8458525,0,1999475,0,7132275,0,3121875,0,8081875,0,6546250,0,25625,0,0,0,0,0],rfl⟩
private theorem s456 : row 912 = v456 := pair_step 910 v455 v456 s455 (by decide)
private def v457 : Row := ⟨[692375,0,4756775,0,768250,0,6306025,0,8598750,0,6086250,0,421875,0,5468750,0,0,0],rfl⟩
private theorem s457 : row 914 = v457 := pair_step 912 v456 v457 s456 (by decide)
private def v458 : Row := ⟨[5449150,0,2714350,0,5493525,0,1729875,0,3460000,0,7926875,0,5691875,0,1953125,0,5468750,0],rfl⟩
private theorem s458 : row 916 = v458 := pair_step 914 v457 v458 s457 (by decide)
private def v459 : Row := ⟨[8163500,0,339400,0,7763750,0,1459150,0,6270000,0,7401250,0,2806250,0,6640625,0,1953125,0],rfl⟩
private theorem s459 : row 918 = v459 := pair_step 916 v458 v459 s458 (by decide)
private def v460 : Row := ⟨[8502900,0,4884225,0,730400,0,8265375,0,3422500,0,3313750,0,2217500,0,1953125,0,6640625,0],rfl⟩
private theorem s460 : row 920 = v460 := pair_step 918 v459 v460 s459 (by decide)
private def v461 : Row := ⟨[3621500,0,8945150,0,2408625,0,8250400,0,8441250,0,9050625,0,7137500,0,3515625,0,1953125,0],rfl⟩
private theorem s461 : row 922 = v461 := pair_step 920 v460 v461 s460 (by decide)
private def v462 : Row := ⟨[2801025,0,7105975,0,9649150,0,2131500,0,2906875,0,3222500,0,3008750,0,5859375,0,3515625,0],rfl⟩
private theorem s462 : row 924 = v462 := pair_step 922 v461 v462 s461 (by decide)
private def v463 : Row := ⟨[141375,0,3024025,0,402875,0,6814150,0,8581250,0,9206250,0,7618750,0,5859375,0,5859375,0],rfl⟩
private theorem s463 : row 926 = v463 := pair_step 924 v462 v463 s462 (by decide)
private def v464 : Row := ⟨[3165400,0,6835850,0,3852900,0,5528250,0,2631875,0,8012500,0,1081250,0,0,0,5859375,0],rfl⟩
private theorem s464 : row 928 = v464 := pair_step 926 v463 v464 s463 (by decide)
private def v465 : Row := ⟨[235625,0,1088525,0,3368375,0,2862900,0,236875,0,2133750,0,7125000,0,3906250,0,0,0],rfl⟩
private theorem s465 : row 930 = v465 := pair_step 928 v464 v465 s464 (by decide)
private def v466 : Row := ⟨[1324150,0,3436350,0,6616650,0,6030625,0,1285000,0,5543125,0,700625,0,0,0,3906250,0],rfl⟩
private theorem s466 : row 932 = v466 := pair_step 930 v465 v466 s465 (by decide)
private def v467 : Row := ⟨[4760500,0,8416775,0,7364500,0,8156025,0,80000,0,3192500,0,3531250,0,7421875,0,0,0],rfl⟩
private theorem s467 : row 934 = v467 := pair_step 932 v466 v467 s466 (by decide)
private def v468 : Row := ⟨[3411650,0,4348100,0,6559150,0,3776125,0,1381875,0,2033125,0,195000,0,1953125,0,7421875,0],rfl⟩
private theorem s468 : row 936 = v468 := pair_step 934 v467 v468 s467 (by decide)
private def v469 : Row := ⟨[7759750,0,9318150,0,1247500,0,1827900,0,2595000,0,9382500,0,1431250,0,6640625,0,1953125,0],rfl⟩
private theorem s469 : row 938 = v469 := pair_step 936 v468 v469 s468 (by decide)
private def v470 : Row := ⟨[7312275,0,7042975,0,6471025,0,5527250,0,9266250,0,7998125,0,4064375,0,1953125,0,6640625,0],rfl⟩
private theorem s470 : row 940 = v470 := pair_step 938 v469 v470 s469 (by decide)
private def v471 : Row := ⟨[4589625,0,9008275,0,1748625,0,5387900,0,3125625,0,2860000,0,418750,0,1562500,0,1953125,0],rfl⟩
private theorem s471 : row 942 = v471 := pair_step 940 v470 v471 s470 (by decide)
private def v472 : Row := ⟨[3832275,0,7539725,0,8080400,0,2718375,0,9719375,0,8563125,0,5793125,0,5859375,0,1562500,0],rfl⟩
private theorem s472 : row 944 = v472 := pair_step 942 v471 v472 s471 (by decide)
private def v473 : Row := ⟨[1606375,0,5952775,0,6130375,0,3814150,0,1390625,0,7187500,0,8759375,0,1953125,0,5859375,0],rfl⟩
private theorem s473 : row 946 = v473 := pair_step 944 v472 v473 s472 (by decide)
private def v474 : Row := ⟨[7559150,0,8138350,0,6974775,0,9658875,0,3069375,0,6040625,0,9725000,0,0,0,1953125,0],rfl⟩
private theorem s474 : row 948 = v474 := pair_step 946 v473 v474 s473 (by decide)
private def v475 : Row := ⟨[5931875,0,148525,0,6952125,0,1803525,0,4999375,0,1005625,0,4328125,0,7812500,0,0,0],rfl⟩
private theorem s475 : row 950 = v475 := pair_step 948 v474 v475 s474 (by decide)
private def v476 : Row := ⟨[6080400,0,6795100,0,3538525,0,3689375,0,7144375,0,7821250,0,4110000,0,0,0,7812500,0],rfl⟩
private theorem s476 : row 952 = v476 := pair_step 950 v475 v476 s475 (by decide)
private def v477 : Row := ⟨[3109875,0,6092400,0,8398250,0,6193525,0,3670625,0,1626875,0,8828125,0,9375000,0,0,0],rfl⟩
private theorem s477 : row 954 = v477 := pair_step 952 v476 v477 s476 (by decide)
private def v478 : Row := ⟨[9202275,0,9153725,0,6468525,0,9478625,0,4538125,0,8405000,0,2510625,0,1953125,0,9375000,0],rfl⟩
private theorem s478 : row 956 = v478 := pair_step 954 v477 v478 s477 (by decide)
private def v479 : Row := ⟨[8590375,0,125025,0,3153125,0,8774775,0,2045000,0,6051250,0,1853125,0,6640625,0,1953125,0],rfl⟩
private theorem s479 : row 958 = v479 := pair_step 956 v478 v479 s478 (by decide)
private def v480 : Row := ⟨[8715400,0,6592350,0,5430400,0,3242250,0,1203750,0,4635625,0,7083125,0,1953125,0,6640625,0],rfl⟩
private theorem s480 : row 960 = v480 := pair_step 958 v479 v480 s479 (by decide)
private def v481 : Row := ⟨[5542125,0,5274525,0,5526125,0,4650400,0,3669375,0,4247500,0,6825000,0,9375000,0,1953125,0],rfl⟩
private theorem s481 : row 962 = v481 := pair_step 960 v480 v481 s480 (by decide)
private def v482 : Row := ⟨[1051025,0,364100,0,6605400,0,6024000,0,1063125,0,5075625,0,1155625,0,5859375,0,9375000,0],rfl⟩
private theorem s482 : row 964 = v482 := pair_step 962 v481 v482 s481 (by decide)
private def v483 : Row := ⟨[1415125,0,8912775,0,2154750,0,3173525,0,4746875,0,6106250,0,7009375,0,7812500,0,5859375,0],rfl⟩
private theorem s483 : row 966 = v483 := pair_step 964 v482 v483 s482 (by decide)
private def v484 : Row := ⟨[562275,0,5425225,0,268525,0,2758250,0,4053750,0,4225000,0,400000,0,0,0,7812500,0],rfl⟩
private theorem s484 : row 968 = v484 := pair_step 966 v483 v484 s483 (by decide)
private def v485 : Row := ⟨[5987500,0,4239775,0,3879625,0,8025400,0,7418125,0,3940000,0,4109375,0,1953125,0,0,0],rfl⟩
private theorem s485 : row 970 = v485 := pair_step 968 v484 v485 s484 (by decide)
private def v486 : Row := ⟨[461650,0,6606975,0,2976025,0,7426250,0,8081875,0,9474375,0,6347500,0,0,0,1953125,0],rfl⟩
private theorem s486 : row 972 = v486 := pair_step 970 v485 v486 s485 (by decide)
private def v487 : Row := ⟨[7068625,0,7158650,0,1525750,0,1590400,0,3745625,0,7248750,0,4593750,0,1562500,0,0,0],rfl⟩
private theorem s487 : row 974 = v487 := pair_step 972 v486 v487 s486 (by decide)
private def v488 : Row := ⟨[4461650,0,5803100,0,4440400,0,8681125,0,5116250,0,3605000,0,8732500,0,1953125,0,1562500,0],rfl⟩
private theorem s488 : row 976 = v488 := pair_step 974 v487 v488 s487 (by decide)
private def v489 : Row := ⟨[499125,0,7525650,0,9183750,0,7846650,0,8526250,0,3266875,0,2118750,0,6640625,0,1953125,0],rfl⟩
private theorem s489 : row 978 = v489 := pair_step 976 v488 v489 s488 (by decide)
private def v490 : Row := ⟨[8024775,0,5876100,0,733525,0,8832250,0,719375,0,8851250,0,7367500,0,1953125,0,6640625,0],rfl⟩
private theorem s490 : row 980 = v490 := pair_step 978 v489 v490 s489 (by decide)
private def v491 : Row := ⟨[4135250,0,9072025,0,7491125,0,5256650,0,4213125,0,9306875,0,4871875,0,7421875,0,1953125,0],rfl⟩
private theorem s491 : row 982 = v491 := pair_step 980 v490 v491 s490 (by decide)
private def v492 : Row := ⟨[3441650,0,1594725,0,2489775,0,7751500,0,8188125,0,8385000,0,4721250,0,5859375,0,7421875,0],rfl⟩
private theorem s492 : row 984 = v492 := pair_step 982 v491 v492 s491 (by decide)
private def v493 : Row := ⟨[5036375,0,9560275,0,9569750,0,8017275,0,3025000,0,2056250,0,415625,0,3906250,0,5859375,0],rfl⟩
private theorem s493 : row 986 = v493 := pair_step 984 v492 v493 s492 (by decide)
private def v494 : Row := ⟨[4831025,0,8852725,0,4437275,0,7873250,0,7538125,0,8425000,0,8262500,0,0,0,3906250,0],rfl⟩
private theorem s494 : row 988 = v494 := pair_step 986 v493 v494 s493 (by decide)
private def v495 : Row := ⟨[3918125,0,7112275,0,3525875,0,9028525,0,1633750,0,7030625,0,4515625,0,5859375,0,0,0],rfl⟩
private theorem s495 : row 990 = v495 := pair_step 988 v494 v495 s494 (by decide)
private def v496 : Row := ⟨[1264775,0,7168850,0,241650,0,9038125,0,6050625,0,6596250,0,3506875,0,0,0,5859375,0],rfl⟩
private theorem s496 : row 992 = v496 := pair_step 990 v495 v496 s495 (by decide)
private def v497 : Row := ⟨[8433625,0,1459275,0,3934500,0,5284150,0,4211250,0,6386250,0,8406250,0,3515625,0,0,0],rfl⟩
private theorem s497 : row 994 = v497 := pair_step 992 v496 v497 s496 (by decide)
private def v498 : Row := ⟨[127275,0,2499350,0,9459150,0,993000,0,5069375,0,3258125,0,5188750,0,1953125,0,3515625,0],rfl⟩
private theorem s498 : row 996 = v498 := pair_step 994 v497 v498 s497 (by decide)
private def v499 : Row := ⟨[2626625,0,7691900,0,5276875,0,4121650,0,6413750,0,6888750,0,275000,0,6640625,0,1953125,0],rfl⟩
private theorem s499 : row 998 = v499 := pair_step 996 v498 v499 s498 (by decide)
private def v500 : Row := ⟨[552900,0,7237975,0,5271025,0,422250,0,625,0,6973125,0,1011250,0,1953125,0,6640625,0],rfl⟩
private theorem s500 : row 1000 = v500 := pair_step 998 v499 v500 s499 (by decide)
private def v501 : Row := ⟨[7790875,0,2432025,0,1393625,0,6425400,0,8663125,0,4366250,0,2371875,0,5468750,0,1953125,0],rfl⟩
private theorem s501 : row 1002 = v501 := pair_step 1000 v500 v501 s500 (by decide)
private def v502 : Row := ⟨[457275,0,7715975,0,2764775,0,3604000,0,3750625,0,4819375,0,2818125,0,5859375,0,5468750,0],rfl⟩
private theorem s502 : row 1004 = v502 := pair_step 1002 v501 v502 s501 (by decide)
private def v503 : Row := ⟨[8173250,0,5551525,0,641000,0,1939150,0,131250,0,896875,0,6556250,0,0,0,5859375,0],rfl⟩
private theorem s503 : row 1006 = v503 := pair_step 1004 v502 v503 s502 (by decide)
private def v504 : Row := ⟨[3959150,0,9045850,0,1121650,0,8988250,0,5710000,0,4968750,0,109375,0,0,0,0,0],rfl⟩
private theorem s504 : row 1008 = v504 := pair_step 1006 v503 v504 s503 (by decide)
private def v505 : Row := ⟨[3239375,0,2516025,0,5500250,0,2078525,0,1318125,0,6371250,0,3593750,0,0,0,0,0],rfl⟩
private theorem s505 : row 1010 = v505 := pair_step 1008 v504 v505 s504 (by decide)
private def v506 : Row := ⟨[5755400,0,3011975,0,413525,0,321875,0,3003750,0,5046250,0,1447500,0,0,0,0,0],rfl⟩
private theorem s506 : row 1012 = v506 := pair_step 1010 v505 v506 s505 (by decide)
private def v507 : Row := ⟨[8767375,0,8134900,0,3515125,0,8681025,0,8973750,0,4898750,0,8546875,0,5468750,0,0,0],rfl⟩
private theorem s507 : row 1014 = v507 := pair_step 1012 v506 v507 s506 (by decide)
private def v508 : Row := ⟨[7136650,0,7445600,0,1212275,0,5554875,0,6350625,0,3458125,0,7504375,0,1953125,0,5468750,0],rfl⟩
private theorem s508 : row 1016 = v508 := pair_step 1014 v507 v508 s507 (by decide)
private def v509 : Row := ⟨[4816625,0,6092525,0,6666875,0,2677900,0,9379375,0,3245000,0,4134375,0,6640625,0,1953125,0],rfl⟩
private theorem s509 : row 1018 = v509 := pair_step 1016 v508 v509 s508 (by decide)
private def v510 : Row := ⟨[1143525,0,3256100,0,2636650,0,4965375,0,1000625,0,4860625,0,3639375,0,1953125,0,6640625,0],rfl⟩
private theorem s510 : row 1020 = v510 := pair_step 1018 v509 v510 s509 (by decide)
private def v511 : Row := ⟨[4399625,0,6448275,0,514875,0,7375400,0,1394375,0,5050625,0,7137500,0,3515625,0,1953125,0],rfl⟩
private theorem s511 : row 1022 = v511 := pair_step 1020 v510 v511 s510 (by decide)
private def v512 : Row := ⟨[1082275,0,5446600,0,4696025,0,8815875,0,9235000,0,238125,0,1305625,0,5859375,0,3515625,0],rfl⟩
private theorem s512 : row 1024 = v512 := pair_step 1022 v511 v512 s511 (by decide)
private def v513 : Row := ⟨[6528875,0,4308400,0,6227875,0,7595400,0,9737500,0,8487500,0,3946875,0,5859375,0,5859375,0],rfl⟩
private theorem s513 : row 1026 = v513 := pair_step 1024 v512 v513 s512 (by decide)
private def v514 : Row := ⟨[1071650,0,6395225,0,1259150,0,9618875,0,522500,0,9481250,0,1331250,0,0,0,5859375,0],rfl⟩
private theorem s514 : row 1028 = v514 := pair_step 1026 v513 v514 s513 (by decide)
private def v515 : Row := ⟨[7466875,0,3732275,0,9412125,0,3972275,0,611875,0,7821250,0,9156250,0,3906250,0,0,0],rfl⟩
private theorem s515 : row 1030 = v515 := pair_step 1028 v514 v515 s514 (by decide)
private def v516 : Row := ⟨[1433525,0,8198850,0,8569775,0,2371250,0,894375,0,918125,0,6028750,0,0,0,3906250,0],rfl⟩
private theorem s516 : row 1032 = v516 := pair_step 1030 v515 v516 s515 (by decide)
private def v517 : Row := ⟨[9632375,0,7263650,0,7689500,0,3187275,0,2408125,0,8645625,0,3062500,0,7421875,0,0,0],rfl⟩
private theorem s517 : row 1034 = v517 := pair_step 1032 v516 v517 s516 (by decide)
private def v518 : Row := ⟨[7130400,0,9313725,0,8215400,0,2444875,0,1147500,0,298750,0,2007500,0,1953125,0,7421875,0],rfl⟩
private theorem s518 : row 1036 = v518 := pair_step 1034 v517 v518 s517 (by decide)
private def v519 : Row := ⟨[6678500,0,8196275,0,9056875,0,8593525,0,1798125,0,7960625,0,1978125,0,6640625,0,1953125,0],rfl⟩
private theorem s519 : row 1038 = v519 := pair_step 1036 v518 v519 s518 (by decide)
private def v520 : Row := ⟨[5109150,0,6039850,0,5721025,0,586625,0,5672500,0,8373125,0,1580000,0,1953125,0,6640625,0],rfl⟩
private theorem s520 : row 1040 = v520 := pair_step 1038 v519 v520 s519 (by decide)
private def v521 : Row := ⟨[1383375,0,3152025,0,8370500,0,7325400,0,5844375,0,7453750,0,7450000,0,1562500,0,1953125,0],rfl⟩
private theorem s521 : row 1042 = v521 := pair_step 1040 v520 v521 s520 (by decide)
private def v522 : Row := ⟨[4535400,0,1036600,0,5549150,0,9324625,0,7063125,0,500625,0,6043125,0,5859375,0,1562500,0],rfl⟩
private theorem s522 : row 1044 = v522 := pair_step 1042 v521 v522 s521 (by decide)
private def v523 : Row := ⟨[5572000,0,3487150,0,8361625,0,8579775,0,6453125,0,1390625,0,400000,0,1953125,0,5859375,0],rfl⟩
private theorem s523 : row 1046 = v523 := pair_step 1044 v522 v523 s522 (by decide)
private def v524 : Row := ⟨[9059150,0,1291475,0,6021650,0,3515125,0,3694375,0,8290625,0,8021875,0,0,0,1953125,0],rfl⟩
private theorem s524 : row 1048 = v524 := pair_step 1046 v523 v524 s523 (by decide)
private def v525 : Row := ⟨[585000,0,4511025,0,5105250,0,2209775,0,3421250,0,7474375,0,9484375,0,7812500,0,0,0],rfl⟩
private theorem s525 : row 1050 = v525 := pair_step 1048 v524 v525 s524 (by decide)
private def v526 : Row := ⟨[5096025,0,7495100,0,491650,0,6983125,0,1675625,0,71250,0,3578750,0,0,0,7812500,0],rfl⟩
private theorem s526 : row 1052 = v526 := pair_step 1050 v525 v526 s525 (by decide)
private def v527 : Row := ⟨[2825500,0,8220525,0,4348250,0,9506025,0,7951875,0,3955000,0,9531250,0,9375000,0,0,0],rfl⟩
private theorem s527 : row 1054 = v527 := pair_step 1052 v526 v527 s526 (by decide)
private def v528 : Row := ⟨[1280400,0,6541225,0,390400,0,1038000,0,1178750,0,9405000,0,4323125,0,1953125,0,9375000,0],rfl⟩
private theorem s528 : row 1056 = v528 := pair_step 1054 v527 v528 s527 (by decide)
private def v529 : Row := ⟨[7821625,0,9706275,0,8150000,0,7415400,0,7107500,0,7363750,0,1618750,0,6640625,0,1953125,0],rfl⟩
private theorem s529 : row 1058 = v529 := pair_step 1056 v528 v529 s528 (by decide)
private def v530 : Row := ⟨[7762275,0,8167350,0,7883525,0,4473500,0,6203750,0,3838750,0,692500,0,1953125,0,6640625,0],rfl⟩
private theorem s530 : row 1060 = v530 := pair_step 1058 v529 v530 s529 (by decide)
private def v531 : Row := ⟨[6164000,0,3871400,0,8944875,0,5494150,0,6388125,0,7669375,0,1356250,0,9375000,0,1953125,0],rfl⟩
private theorem s531 : row 1062 = v531 := pair_step 1060 v530 v531 s530 (by decide)
private def v532 : Row := ⟨[269775,0,735975,0,2589775,0,833375,0,8953750,0,1700625,0,3358750,0,5859375,0,9375000,0],rfl⟩
private theorem s532 : row 1064 = v532 := pair_step 1062 v531 v532 s531 (by decide)
private def v533 : Row := ⟨[1005750,0,744025,0,8604750,0,8017275,0,3950000,0,4996875,0,3728125,0,7812500,0,5859375,0],rfl⟩
private theorem s533 : row 1066 = v533 := pair_step 1064 v532 v533 s532 (by decide)
private def v534 : Row := ⟨[1749775,0,3890850,0,6815400,0,3958250,0,7413125,0,7256250,0,6509375,0,0,0,7812500,0],rfl⟩
private theorem s534 : row 1068 = v534 := pair_step 1066 v533 v534 s533 (by decide)
private def v535 : Row := ⟨[5640625,0,8367900,0,1954625,0,3822275,0,3886875,0,1424375,0,2625000,0,1953125,0,0,0],rfl⟩
private theorem s535 : row 1070 = v535 := pair_step 1068 v534 v535 s534 (by decide)
private def v536 : Row := ⟨[4242900,0,5197600,0,788525,0,5954375,0,7300625,0,8365000,0,9722500,0,0,0,1953125,0],rfl⟩
private theorem s536 : row 1072 = v536 := pair_step 1070 v535 v536 s535 (by decide)
private def v537 : Row := ⟨[9440500,0,849275,0,913250,0,9277900,0,214375,0,6451875,0,6468750,0,1562500,0,0,0],rfl⟩
private theorem s537 : row 1074 = v537 := pair_step 1072 v536 v537 s536 (by decide)
private def v538 : Row := ⟨[524150,0,7331225,0,6252900,0,943625,0,8397500,0,7339375,0,779375,0,1953125,0,1562500,0],rfl⟩
private theorem s538 : row 1076 = v538 := pair_step 1074 v537 v538 s537 (by decide)
private def v539 : Row := ⟨[7855375,0,6325650,0,9415000,0,4221650,0,9682500,0,7313750,0,1103125,0,6640625,0,1953125,0],rfl⟩
private theorem s539 : row 1078 = v539 := pair_step 1076 v538 v539 s538 (by decide)
private def v540 : Row := ⟨[4415400,0,2216725,0,2483525,0,4516625,0,4547500,0,6882500,0,6836250,0,1953125,0,6640625,0],rfl⟩
private theorem s540 : row 1080 = v540 := pair_step 1078 v539 v540 s539 (by decide)
private def v541 : Row := ⟨[6632125,0,403275,0,5753625,0,1100400,0,6931875,0,1791250,0,6434375,0,7421875,0,1953125,0],rfl⟩
private theorem s541 : row 1082 = v541 := pair_step 1080 v540 v541 s540 (by decide)
private def v542 : Row := ⟨[7035400,0,1029100,0,2849150,0,8342125,0,7094375,0,9697500,0,8877500,0,5859375,0,7421875,0],rfl⟩
private theorem s542 : row 1084 = v542 := pair_step 1082 v541 v542 s541 (by decide)
private def v543 : Row := ⟨[8064500,0,3500900,0,8519750,0,9032900,0,6134375,0,5634375,0,2212500,0,3906250,0,5859375,0],rfl⟩
private theorem s543 : row 1086 = v543 := pair_step 1084 v542 v543 s542 (by decide)
private def v544 : Row := ⟨[1799775,0,4818350,0,4812275,0,4698250,0,3866250,0,2471875,0,2653125,0,0,0,3906250,0],rfl⟩
private theorem s544 : row 1088 = v544 := pair_step 1086 v543 v544 s543 (by decide)
private def v545 : Row := ⟨[6618125,0,9052900,0,9335250,0,6075400,0,5915000,0,5296250,0,6156250,0,5859375,0,0,0],rfl⟩
private theorem s545 : row 1090 = v545 := pair_step 1088 v544 v545 s544 (by decide)
private def v546 : Row := ⟨[5905400,0,5603225,0,4772900,0,847500,0,191250,0,2361875,0,1022500,0,0,0,5859375,0],rfl⟩
private theorem s546 : row 1092 = v546 := pair_step 1090 v545 v546 s545 (by decide)
private def v547 : Row := ⟨[1743000,0,4290525,0,4806375,0,3674775,0,2633125,0,2464375,0,1687500,0,3515625,0,0,0],rfl⟩
private theorem s547 : row 1094 = v547 := pair_step 1092 v546 v547 s546 (by decide)
private def v548 : Row := ⟨[6033525,0,355600,0,5490400,0,1771125,0,5225625,0,9726875,0,7001250,0,1953125,0,3515625,0],rfl⟩
private theorem s548 : row 1096 = v548 := pair_step 1094 v547 v548 s547 (by decide)
private def v549 : Row := ⟨[6389125,0,3523150,0,8555000,0,4090400,0,3663750,0,3904375,0,8243750,0,6640625,0,1953125,0],rfl⟩
private theorem s549 : row 1098 = v549 := pair_step 1096 v548 v549 s548 (by decide)
private def v550 : Row := ⟨[146650,0,297350,0,2411650,0,8137875,0,2656875,0,3832500,0,6339375,0,1953125,0,6640625,0],rfl⟩
private theorem s550 : row 1100 = v550 := pair_step 1098 v549 v550 s549 (by decide)
private def v551 : Row := ⟨[444000,0,4075775,0,2312375,0,3128525,0,1616250,0,5444375,0,1200000,0,5468750,0,1953125,0],rfl⟩
private theorem s551 : row 1102 = v551 := pair_step 1100 v550 v551 s550 (by decide)
private def v552 : Row := ⟨[4519775,0,8165975,0,3592900,0,8022750,0,3438125,0,1053750,0,8927500,0,5859375,0,5468750,0],rfl⟩
private theorem s552 : row 1104 = v552 := pair_step 1102 v551 v552 s551 (by decide)
private def v553 : Row := ⟨[2920125,0,9414025,0,9669125,0,4986025,0,7146875,0,9162500,0,3665625,0,0,0,5859375,0],rfl⟩
private theorem s553 : row 1106 = v553 := pair_step 1104 v552 v553 s552 (by decide)
private def v554 : Row := ⟨[2568525,0,4464600,0,1184150,0,9250750,0,4772500,0,9562500,0,2312500,0,0,0,0,0],rfl⟩
private theorem s554 : row 1108 = v554 := pair_step 1106 v553 v554 s553 (by decide)
private def v555 : Row := ⟨[7033125,0,316025,0,7325250,0,6234775,0,3646250,0,5418125,0,8359375,0,0,0,0,0],rfl⟩
private theorem s555 : row 1110 = v555 := pair_step 1108 v554 v555 s554 (by decide)
private def v556 : Row := ⟨[7349150,0,3243225,0,7757275,0,2990625,0,1831875,0,7452500,0,2869375,0,0,0,0,0],rfl⟩
private theorem s556 : row 1112 = v556 := pair_step 1110 v555 v556 s555 (by decide)
private def v557 : Row := ⟨[826750,0,8388025,0,3918250,0,3634150,0,9348750,0,7617500,0,3000000,0,5468750,0,0,0],rfl⟩
private theorem s557 : row 1114 = v557 := pair_step 1112 v556 v557 s556 (by decide)
private def v558 : Row := ⟨[9214775,0,3583100,0,7087275,0,3129875,0,3381875,0,2895625,0,9316875,0,1953125,0,5468750,0],rfl⟩
private theorem s558 : row 1116 = v558 := pair_step 1114 v557 v558 s557 (by decide)
private def v559 : Row := ⟨[3032250,0,6767525,0,1273125,0,2334150,0,2723125,0,2995000,0,1556250,0,6640625,0,1953125,0],rfl⟩
private theorem s559 : row 1118 = v559 := pair_step 1116 v558 v559 s558 (by decide)
private def v560 : Row := ⟨[34150,0,4752975,0,1027275,0,3227875,0,2485000,0,548125,0,5061250,0,1953125,0,6640625,0],rfl⟩
private theorem s560 : row 1120 = v560 := pair_step 1118 v559 v560 s559 (by decide)
private def v561 : Row := ⟨[4787125,0,6685775,0,2136750,0,1031650,0,4113125,0,4956875,0,3231250,0,3515625,0,1953125,0],rfl⟩
private theorem s561 : row 1122 = v561 := pair_step 1120 v560 v561 s560 (by decide)
private def v562 : Row := ⟨[1707275,0,8865350,0,2086650,0,5344000,0,9703750,0,1160000,0,9368125,0,5859375,0,3515625,0],rfl⟩
private theorem s562 : row 1124 = v562 := pair_step 1122 v561 v562 s561 (by decide)
private def v563 : Row := ⟨[807000,0,6374025,0,3849750,0,8767275,0,1128125,0,1909375,0,6134375,0,5859375,0,5859375,0],rfl⟩
private theorem s563 : row 1126 = v563 := pair_step 1124 v562 v563 s562 (by decide)
private def v564 : Row := ⟨[7181025,0,3220225,0,6868525,0,1600125,0,2319375,0,5090625,0,1581250,0,0,0,5859375,0],rfl⟩
private theorem s564 : row 1128 = v564 := pair_step 1126 v563 v564 s563 (by decide)
private def v565 : Row := ⟨[635625,0,5204150,0,5299625,0,1566025,0,986875,0,7649375,0,7281250,0,3906250,0,0,0],rfl⟩
private theorem s565 : row 1130 = v565 := pair_step 1128 v564 v565 s564 (by decide)
private def v566 : Row := ⟨[5839775,0,2414475,0,5054150,0,4180625,0,4410000,0,199375,0,1591250,0,0,0,3906250,0],rfl⟩
private theorem s566 : row 1132 = v566 := pair_step 1130 v565 v566 s565 (by decide)
private def v567 : Row := ⟨[8254250,0,2985525,0,5670750,0,562275,0,4736250,0,8239375,0,8453125,0,7421875,0,0,0],rfl⟩
private theorem s567 : row 1134 = v567 := pair_step 1132 v566 v567 s566 (by decide)
private def v568 : Row := ⟨[1474150,0,5685600,0,496650,0,4629250,0,4819375,0,2470625,0,3820000,0,1953125,0,7421875,0],rfl⟩
private theorem s568 : row 1136 = v568 := pair_step 1134 v567 v568 s567 (by decide)
private def v569 : Row := ⟨[7159750,0,1996275,0,2803750,0,4031025,0,1001250,0,679375,0,8384375,0,6640625,0,1953125,0],rfl⟩
private theorem s569 : row 1138 = v569 := pair_step 1136 v568 v569 s568 (by decide)
private def v570 : Row := ⟨[9156025,0,8161725,0,1455400,0,6974125,0,5985000,0,2888750,0,8861250,0,1953125,0,6640625,0],rfl⟩
private theorem s570 : row 1140 = v570 := pair_step 1138 v569 v570 s569 (by decide)
private def v571 : Row := ⟨[7552125,0,30150,0,8742375,0,3794150,0,8563125,0,6188125,0,809375,0,1562500,0,1953125,0],rfl⟩
private theorem s571 : row 1142 = v571 := pair_step 1140 v570 v571 s570 (by decide)
private def v572 : Row := ⟨[7582275,0,9377225,0,5361650,0,5774625,0,8313125,0,6110000,0,6293125,0,5859375,0,1562500,0],rfl⟩
private theorem s572 : row 1144 = v572 := pair_step 1142 v571 v572 s571 (by decide)
private def v573 : Row := ⟨[7193875,0,1802775,0,2389750,0,3970400,0,1750000,0,9265625,0,7665625,0,1953125,0,5859375,0],rfl⟩
private theorem s573 : row 1146 = v573 := pair_step 1144 v572 v573 s572 (by decide)
private def v574 : Row := ⟨[8996650,0,1475850,0,3506025,0,4793250,0,8225625,0,4681250,0,6318750,0,0,0,1953125,0],rfl⟩
private theorem s574 : row 1148 = v574 := pair_step 1146 v573 v574 s573 (by decide)
private def v575 : Row := ⟨[706875,0,7701650,0,2867750,0,8866025,0,1843125,0,8083750,0,968750,0,7812500,0,0,0],rfl⟩
private theorem s575 : row 1150 = v575 := pair_step 1148 v574 v575 s574 (by decide)
private def v576 : Row := ⟨[8408525,0,7413850,0,1741650,0,5980000,0,113125,0,5993125,0,3047500,0,0,0,7812500,0],rfl⟩
private theorem s576 : row 1152 = v576 := pair_step 1150 v575 v576 s575 (by decide)
private def v577 : Row := ⟨[6056750,0,7223650,0,7720125,0,5396650,0,2467500,0,423750,0,6328125,0,9375000,0,0,0],rfl⟩
private theorem s577 : row 1154 = v577 := pair_step 1152 v576 v577 s576 (by decide)
private def v578 : Row := ⟨[3514775,0,5100600,0,4468525,0,5878625,0,1725625,0,4545625,0,6135625,0,1953125,0,9375000,0],rfl⟩
private theorem s578 : row 1156 = v578 := pair_step 1154 v577 v578 s577 (by decide)
private def v579 : Row := ⟨[8615375,0,4443775,0,8850000,0,4493525,0,2404375,0,2816875,0,7243750,0,6640625,0,1953125,0],rfl⟩
private theorem s579 : row 1158 = v579 := pair_step 1156 v578 v579 s578 (by decide)
private def v580 : Row := ⟨[3293525,0,3101725,0,6821025,0,7267250,0,5344375,0,6948125,0,4067500,0,1953125,0,6640625,0],rfl⟩
private theorem s580 : row 1160 = v580 := pair_step 1158 v579 v580 s579 (by decide)
private def v581 : Row := ⟨[6395250,0,5202650,0,6113625,0,869150,0,9106875,0,5231875,0,1746875,0,9375000,0,1953125,0],rfl⟩
private theorem s581 : row 1162 = v581 := pair_step 1160 v580 v581 s580 (by decide)
private def v582 : Row := ⟨[1832275,0,6185975,0,917900,0,5017750,0,1219375,0,2231875,0,5561875,0,5859375,0,9375000,0],rfl⟩
private theorem s582 : row 1164 = v582 := pair_step 1162 v581 v582 s581 (by decide)
private def v583 : Row := ⟨[8018250,0,3122150,0,6851625,0,3486025,0,3153125,0,7793750,0,6306250,0,7812500,0,5859375,0],rfl⟩
private theorem s583 : row 1166 = v583 := pair_step 1164 v582 v583 s582 (by decide)
private def v584 : Row := ⟨[1374775,0,9387725,0,2034150,0,2814500,0,4913125,0,4428125,0,2853125,0,0,0,7812500,0],rfl⟩
private theorem s584 : row 1168 = v584 := pair_step 1166 v583 v584 s583 (by decide)
private def v585 : Row := ⟨[996875,0,1558525,0,9404625,0,5869150,0,355625,0,2815000,0,7000000,0,1953125,0,0,0],rfl⟩
private theorem s585 : row 1170 = v585 := pair_step 1168 v584 v585 s584 (by decide)
private def v586 : Row := ⟨[2555400,0,3006975,0,2897900,0,185625,0,660000,0,1396250,0,3331875,0,0,0,1953125,0],rfl⟩
private theorem s586 : row 1172 = v586 := pair_step 1170 v585 v586 s585 (by decide)
private def v587 : Row := ⟨[5562375,0,1180525,0,7722625,0,9543525,0,6448750,0,9561250,0,4437500,0,1562500,0,0,0],rfl⟩
private theorem s587 : row 1174 = v587 := pair_step 1172 v586 v587 s586 (by decide)
private def v588 : Row := ⟨[6742900,0,265600,0,8456025,0,6487375,0,5819375,0,5214375,0,2591875,0,1953125,0,1562500,0],rfl⟩
private theorem s588 : row 1176 = v588 := pair_step 1174 v587 v588 s587 (by decide)
private def v589 : Row := ⟨[7008500,0,47525,0,5349375,0,8799775,0,1073125,0,5501250,0,5946875,0,6640625,0,1953125,0],rfl⟩
private theorem s589 : row 1178 = v589 := pair_step 1176 v588 v589 s588 (by decide)
private def v590 : Row := ⟨[7056025,0,1682350,0,717900,0,1763500,0,2516250,0,8820000,0,6305000,0,1953125,0,6640625,0],rfl⟩
private theorem s590 : row 1180 = v590 := pair_step 1178 v589 v590 s589 (by decide)
private def v591 : Row := ⟨[8738375,0,4234525,0,7531750,0,1241025,0,9650625,0,7947500,0,4090625,0,7421875,0,1953125,0],rfl⟩
private theorem s591 : row 1182 = v591 := pair_step 1180 v590 v591 s590 (by decide)
private def v592 : Row := ⟨[3207275,0,5541600,0,5552275,0,8542125,0,141250,0,5150625,0,3268125,0,5859375,0,7421875,0],rfl⟩
private theorem s592 : row 1184 = v592 := pair_step 1182 v591 v592 s591 (by decide)
private def v593 : Row := ⟨[8748875,0,7988400,0,9032250,0,673525,0,9243750,0,3353125,0,103125,0,3906250,0,5859375,0],rfl⟩
private theorem s593 : row 1186 = v593 := pair_step 1184 v592 v593 s592 (by decide)
private def v594 : Row := ⟨[6971650,0,7815225,0,3624775,0,8945125,0,4100625,0,425000,0,6809375,0,0,0,3906250,0],rfl⟩
private theorem s594 : row 1188 = v594 := pair_step 1186 v593 v594 s593 (by decide)
private def v595 : Row := ⟨[5021250,0,56025,0,4988375,0,9372275,0,430625,0,7468125,0,3890625,0,5859375,0,0,0],rfl⟩
private theorem s595 : row 1190 = v595 := pair_step 1188 v594 v595 s594 (by decide)
private def v596 : Row := ⟨[5077275,0,3256350,0,3835400,0,7891250,0,8003750,0,2033750,0,8303750,0,0,0,5859375,0],rfl⟩
private theorem s596 : row 1192 = v596 := pair_step 1190 v595 v596 s595 (by decide)
private def v597 : Row := ⟨[8333625,0,3996775,0,3334500,0,4409150,0,1055000,0,2448750,0,828125,0,3515625,0,0,0],rfl⟩
private theorem s597 : row 1194 = v597 := pair_step 1192 v596 v597 s596 (by decide)
private def v598 : Row := ⟨[2564775,0,9149350,0,1912275,0,6064875,0,9288125,0,570625,0,8813750,0,1953125,0,3515625,0],rfl⟩
private theorem s598 : row 1196 = v598 := pair_step 1194 v597 v598 s597 (by decide)
private def v599 : Row := ⟨[1948500,0,4041900,0,7536250,0,2496650,0,913750,0,4826250,0,2540625,0,6640625,0,1953125,0],rfl⟩
private theorem s599 : row 1198 = v599 := pair_step 1196 v598 v599 s598 (by decide)
private def v600 : Row := ⟨[5990400,0,6247350,0,5802275,0,7650375,0,9219375,0,4598125,0,1901875,0,1953125,0,6640625,0],rfl⟩
private theorem s600 : row 1200 = v600 := pair_step 1198 v599 v600 s599 (by decide)
private def v601 : Row := ⟨[2472125,0,8453900,0,6746750,0,4128525,0,4335000,0,663125,0,5887500,0,5468750,0,1953125,0],rfl⟩
private theorem s601 : row 1202 = v601 := pair_step 1200 v600 v601 s600 (by decide)
private def v602 : Row := ⟨[1160400,0,3928475,0,6764775,0,2285250,0,7031875,0,1194375,0,5271250,0,5859375,0,5468750,0],rfl⟩
private theorem s602 : row 1204 = v602 := pair_step 1202 v601 v602 s601 (by decide)
private def v603 : Row := ⟨[5088875,0,4292150,0,728500,0,8423525,0,4396875,0,1803125,0,6634375,0,0,0,5859375,0],rfl⟩
private theorem s603 : row 1206 = v603 := pair_step 1204 v602 v603 s602 (by decide)
private def v604 : Row := ⟨[9381025,0,6914600,0,9449775,0,7169500,0,7741250,0,8296875,0,4515625,0,0,0,0,0],rfl⟩
private theorem s604 : row 1208 = v604 := pair_step 1206 v603 v604 s603 (by decide)
private def v605 : Row := ⟨[6530000,0,6709775,0,8759625,0,6875400,0,5974375,0,8371250,0,9218750,0,0,0,0,0],rfl⟩
private theorem s605 : row 1210 = v605 := pair_step 1208 v604 v605 s604 (by decide)
private def v606 : Row := ⟨[3474150,0,2693225,0,9632275,0,1362500,0,4566250,0,3999375,0,4291250,0,0,0,0,0],rfl⟩
private theorem s606 : row 1212 = v606 := pair_step 1210 v605 v606 s605 (by decide)
private def v607 : Row := ⟨[6167375,0,5516150,0,1977625,0,931025,0,9723750,0,4476875,0,3312500,0,5468750,0,0,0],rfl⟩
private theorem s607 : row 1214 = v607 := pair_step 1212 v606 v607 s606 (by decide)
private def v608 : Row := ⟨[1917900,0,892475,0,3587275,0,4220500,0,4319375,0,6239375,0,1363750,0,1953125,0,5468750,0],rfl⟩
private theorem s608 : row 1216 = v608 := pair_step 1214 v607 v608 s607 (by decide)
private def v609 : Row := ⟨[2810375,0,2364400,0,1348125,0,427900,0,5832500,0,6651250,0,4837500,0,6640625,0,1953125,0],rfl⟩
private theorem s609 : row 1218 = v609 := pair_step 1216 v608 v609 s608 (by decide)
private def v610 : Row := ⟨[5174775,0,9374850,0,5667900,0,3052875,0,7875625,0,141875,0,6483125,0,1953125,0,6640625,0],rfl⟩
private theorem s610 : row 1220 = v610 := pair_step 1218 v609 v610 s609 (by decide)
private def v611 : Row := ⟨[4784000,0,9657650,0,7274250,0,8750400,0,6831875,0,8769375,0,5184375,0,3515625,0,1953125,0],rfl⟩
private theorem s611 : row 1222 = v611 := pair_step 1220 v610 v611 s610 (by decide)
private def v612 : Row := ⟨[4676025,0,7596600,0,1821025,0,1481500,0,4313125,0,5988125,0,7665000,0,5859375,0,3515625,0],rfl⟩
private theorem s612 : row 1224 = v612 := pair_step 1222 v611 v612 s611 (by decide)
private def v613 : Row := ⟨[2507000,0,9220900,0,3034125,0,564150,0,2284375,0,9003125,0,4415625,0,5859375,0,5859375,0],rfl⟩
private theorem s613 : row 1226 = v613 := pair_step 1224 v612 v613 s612 (by decide)
private def v614 : Row := ⟨[1962275,0,7076475,0,1149775,0,1003250,0,8022500,0,4606250,0,1831250,0,0,0,5859375,0],rfl⟩
private theorem s614 : row 1228 = v614 := pair_step 1226 v613 v614 s613 (by decide)
private def v615 : Row := ⟨[9038750,0,5504150,0,796500,0,5409775,0,1361875,0,1618125,0,1500000,0,3906250,0,0,0],rfl⟩
private theorem s615 : row 1230 = v615 := pair_step 1228 v614 v615 s614 (by decide)
private def v616 : Row := ⟨[4777275,0,5614475,0,5835400,0,1693125,0,2066250,0,3386875,0,6919375,0,0,0,3906250,0],rfl⟩
private theorem s616 : row 1232 = v616 := pair_step 1230 v615 v616 s615 (by decide)
private def v617 : Row := ⟨[626125,0,5348025,0,1308250,0,281025,0,7064375,0,1973750,0,171875,0,7421875,0,0,0],rfl⟩
private theorem s617 : row 1234 = v617 := pair_step 1232 v616 v617 s616 (by decide)
private def v618 : Row := ⟨[5974150,0,3229350,0,2934150,0,563625,0,2631875,0,8548750,0,5632500,0,1953125,0,7421875,0],rfl⟩
private theorem s618 : row 1236 = v618 := pair_step 1234 v617 v618 s617 (by decide)
private def v619 : Row := ⟨[9203500,0,483775,0,2019375,0,7671650,0,204375,0,7070000,0,1118750,0,6640625,0,1953125,0],rfl⟩
private theorem s619 : row 1238 = v619 := pair_step 1236 v618 v619 s618 (by decide)
private def v620 : Row := ⟨[9687275,0,3642975,0,3439775,0,5158500,0,438125,0,1310625,0,6376875,0,1953125,0,6640625,0],rfl⟩
private theorem s620 : row 1240 = v620 := pair_step 1238 v619 v620 s619 (by decide)
private def v621 : Row := ⟨[3564625,0,9408275,0,2864250,0,4559775,0,1516250,0,8828750,0,28125,0,1562500,0,1953125,0],rfl⟩
private theorem s621 : row 1242 = v621 := pair_step 1240 v620 v621 s620 (by decide)
private def v622 : Row := ⟨[3207275,0,3264725,0,7517900,0,1834000,0,3703750,0,5860000,0,6543125,0,5859375,0,1562500,0],rfl⟩
private theorem s622 : row 1244 = v622 := pair_step 1242 v621 v622 s621 (by decide)
private def v623 : Row := ⟨[6472000,0,899650,0,7746000,0,9517275,0,6812500,0,1515625,0,1259375,0,1953125,0,5859375,0],rfl⟩
private theorem s623 : row 1246 = v623 := pair_step 1244 v622 v623 s622 (by decide)
private def v624 : Row := ⟨[7371650,0,8691475,0,9193525,0,3727625,0,6897500,0,4978125,0,4615625,0,0,0,1953125,0],rfl⟩
private theorem s624 : row 1248 = v624 := pair_step 1246 v623 v624 s623 (by decide)
private def v625 : Row := ⟨[6297500,0,9720400,0,239625,0,2241025,0,265000,0,2833750,0,8078125,0,7812500,0,0,0],rfl⟩
private theorem s625 : row 1250 = v625 := pair_step 1248 v624 v625 s624 (by decide)
private def v626 : Row := ⟨[6252275,0,6551350,0,7288525,0,680000,0,2456875,0,6055625,0,2516250,0,0,0,7812500,0],rfl⟩
private theorem s626 : row 1252 = v626 := pair_step 1250 v625 v626 s625 (by decide)
private def v627 : Row := ⟨[3038000,0,3101775,0,8748250,0,3631025,0,6748750,0,798750,0,8984375,0,9375000,0,0,0],rfl⟩
private theorem s627 : row 1254 = v627 := pair_step 1252 v626 v627 s626 (by decide)
private def v628 : Row := ⟨[6139775,0,4831850,0,8937275,0,4469250,0,6178750,0,3592500,0,7948125,0,1953125,0,9375000,0],rfl⟩
private theorem s628 : row 1256 = v628 := pair_step 1254 v627 v628 s627 (by decide)
private def v629 : Row := ⟨[1206000,0,3868775,0,5253125,0,9150,0,7466875,0,2176250,0,8962500,0,6640625,0,1953125,0],rfl⟩
private theorem s629 : row 1258 = v629 := pair_step 1256 v628 v629 s628 (by decide)
private def v630 : Row := ⟨[5074775,0,1161100,0,2242900,0,1857875,0,8391250,0,4198125,0,7442500,0,1953125,0,6640625,0],rfl⟩
private theorem s630 : row 1260 = v630 := pair_step 1258 v629 v630 s629 (by decide)
private def v631 : Row := ⟨[6235875,0,9268275,0,6798000,0,541025,0,2060000,0,6700625,0,7996875,0,9375000,0,1953125,0],rfl⟩
private theorem s631 : row 1262 = v631 := pair_step 1260 v630 v631 s630 (by decide)
private def v632 : Row := ⟨[5738525,0,6948475,0,1589775,0,8811500,0,7156875,0,6669375,0,7765000,0,5859375,0,9375000,0],rfl⟩
private theorem s632 : row 1264 = v632 := pair_step 1262 v631 v632 s631 (by decide)
private def v633 : Row := ⟨[2921375,0,6281525,0,6661000,0,9111025,0,2356250,0,4731250,0,4978125,0,7812500,0,5859375,0],rfl⟩
private theorem s633 : row 1266 = v633 := pair_step 1264 v632 v633 s632 (by decide)
private def v634 : Row := ⟨[9202900,0,2384600,0,5456025,0,9092625,0,6319375,0,5506250,0,8962500,0,0,0,7812500,0],rfl⟩
private theorem s634 : row 1268 = v634 := pair_step 1266 v633 v634 s633 (by decide)
private def v635 : Row := ⟨[1821875,0,3342900,0,6698375,0,4400400,0,6590000,0,8111875,0,7468750,0,1953125,0,0,0],rfl⟩
private theorem s635 : row 1270 = v635 := pair_step 1268 v634 v635 s634 (by decide)
private def v636 : Row := ⟨[5164775,0,35100,0,9304150,0,9651250,0,7691250,0,8099375,0,6706875,0,0,0,1953125,0],rfl⟩
private theorem s636 : row 1272 = v636 := pair_step 1270 v635 v636 s635 (by decide)
private def v637 : Row := ⟨[5199875,0,8152400,0,2422625,0,2387275,0,2917500,0,6811250,0,8265625,0,1562500,0,0,0],rfl⟩
private theorem s637 : row 1274 = v637 := pair_step 1272 v636 v637 s636 (by decide)
private def v638 : Row := ⟨[3586650,0,4137475,0,1284150,0,5781125,0,7147500,0,6995625,0,4404375,0,1953125,0,1562500,0],rfl⟩
private theorem s638 : row 1276 = v638 := pair_step 1274 v637 v638 s637 (by decide)
private def v639 : Row := ⟨[7724125,0,8222525,0,6752500,0,2049775,0,2229375,0,7595000,0,6884375,0,6640625,0,1953125,0],rfl⟩
private theorem s639 : row 1278 = v639 := pair_step 1276 v638 v639 s638 (by decide)
private def v640 : Row := ⟨[6181025,0,4272975,0,5202275,0,572875,0,4391250,0,4898125,0,5773750,0,1953125,0,6640625,0],rfl⟩
private theorem s640 : row 1280 = v640 := pair_step 1278 v639 v640 s639 (by decide)
private def v641 : Row := ⟨[688375,0,1034525,0,3059875,0,5678525,0,2603750,0,8244375,0,7606250,0,7421875,0,1953125,0],rfl⟩
private theorem s641 : row 1282 = v641 := pair_step 1280 v640 v641 s640 (by decide)
private def v642 : Row := ⟨[1722900,0,5366600,0,833525,0,8351500,0,6860000,0,4510000,0,7424375,0,5859375,0,7421875,0],rfl⟩
private theorem s642 : row 1284 = v642 := pair_step 1282 v641 v642 s641 (by decide)
private def v643 : Row := ⟨[7089500,0,3491525,0,1341625,0,2470400,0,2587500,0,4978125,0,3853125,0,3906250,0,5859375,0],rfl⟩
private theorem s643 : row 1286 = v643 := pair_step 1284 v642 v643 s642 (by decide)
private def v644 : Row := ⟨[815400,0,8077725,0,874775,0,1082625,0,8241250,0,2284375,0,1200000,0,0,0,3906250,0],rfl⟩
private theorem s644 : row 1288 = v644 := pair_step 1286 v643 v644 s643 (by decide)
private def v645 : Row := ⟨[8893125,0,9418525,0,250875,0,9153525,0,4711875,0,3780625,0,7484375,0,5859375,0,0,0],rfl⟩
private theorem s645 : row 1290 = v645 := pair_step 1288 v644 v645 s644 (by decide)
private def v646 : Row := ⟨[8546025,0,128225,0,7194775,0,872500,0,191250,0,5611875,0,5819375,0,0,0,5859375,0],rfl⟩
private theorem s646 : row 1292 = v646 := pair_step 1290 v645 v646 s645 (by decide)
private def v647 : Row := ⟨[8674250,0,578025,0,9284500,0,7487275,0,9242500,0,6339375,0,5828125,0,3515625,0,0,0],rfl⟩
private theorem s647 : row 1294 = v647 := pair_step 1292 v646 v647 s646 (by decide)
private def v648 : Row := ⟨[9252275,0,9349350,0,8490400,0,4108625,0,7491250,0,5086250,0,860625,0,1953125,0,3515625,0],rfl⟩
private theorem s648 : row 1296 = v648 := pair_step 1294 v647 v648 s647 (by decide)
private def v649 : Row := ⟨[8836000,0,9248150,0,2220625,0,9106025,0,7929375,0,9654375,0,2696875,0,6640625,0,1953125,0],rfl⟩
private theorem s649 : row 1298 = v649 := pair_step 1296 v648 v649 s648 (by decide)
private def v650 : Row := ⟨[8318525,0,5556725,0,5677275,0,8725375,0,156875,0,9270000,0,7230000,0,1953125,0,6640625,0],rfl⟩
private theorem s650 : row 1300 = v650 := pair_step 1298 v649 v650 s649 (by decide)
private def v651 : Row := ⟨[4109625,0,5800775,0,4931125,0,9425400,0,7053750,0,9553750,0,6668750,0,5468750,0,1953125,0],rfl⟩
private theorem s651 : row 1302 = v651 := pair_step 1300 v650 v651 s650 (by decide)
private def v652 : Row := ⟨[144775,0,4769100,0,2514775,0,5922750,0,4766250,0,5241250,0,1615000,0,5859375,0,5468750,0],rfl⟩
private theorem s652 : row 1304 = v652 := pair_step 1302 v651 v652 s651 (by decide)
private def v653 : Row := ⟨[4913875,0,9717150,0,3116000,0,2486025,0,1646875,0,8115625,0,5696875,0,0,0,5859375,0],rfl⟩
private theorem s653 : row 1306 = v653 := pair_step 1304 v652 v653 s652 (by decide)
private def v654 : Row := ⟨[4865400,0,6630225,0,6387275,0,2744500,0,4850625,0,1171875,0,6718750,0,0,0,0,0],rfl⟩
private theorem s654 : row 1308 = v654 := pair_step 1306 v653 v654 s653 (by decide)
private def v655 : Row := ⟨[1730000,0,2166025,0,37750,0,4000400,0,8302500,0,5465000,0,6171875,0,0,0,0,0],rfl⟩
private theorem s655 : row 1310 = v655 := pair_step 1308 v654 v655 s654 (by decide)
private def v656 : Row := ⟨[3896025,0,1361975,0,6038525,0,5203125,0,1441250,0,4452500,0,5713125,0,0,0,0,0],rfl⟩
private theorem s656 : row 1312 = v656 := pair_step 1310 v655 v656 s655 (by decide)
private def v657 : Row := ⟨[5258000,0,9284900,0,7458875,0,571650,0,333125,0,5242500,0,9484375,0,5468750,0,0,0],rfl⟩
private theorem s657 : row 1314 = v657 := pair_step 1312 v656 v657 s656 (by decide)
private def v658 : Row := ⟨[4777275,0,9139350,0,477900,0,8826750,0,9163125,0,3723750,0,3176250,0,1953125,0,5468750,0],rfl⟩
private theorem s658 : row 1316 = v658 := pair_step 1314 v657 v658 s657 (by decide)
private def v659 : Row := ⟨[4151000,0,2648775,0,6891875,0,6724775,0,8941875,0,4448125,0,4212500,0,6640625,0,1953125,0],rfl⟩
private theorem s659 : row 1318 = v659 := pair_step 1316 v658 v659 s658 (by decide)
private def v660 : Row := ⟨[6799775,0,7356100,0,6792900,0,4440375,0,7406875,0,3641875,0,7905000,0,1953125,0,6640625,0],rfl⟩
private theorem s660 : row 1320 = v660 := pair_step 1318 v659 v660 s659 (by decide)
private def v661 : Row := ⟨[4390250,0,5598275,0,6161750,0,1234775,0,9550625,0,6722500,0,3231250,0,3515625,0,1953125,0],rfl⟩
private theorem s661 : row 1322 = v661 := pair_step 1320 v660 v661 s660 (by decide)
private def v662 : Row := ⟨[222900,0,1640350,0,3899150,0,6994000,0,2828750,0,4956875,0,5961875,0,5859375,0,3515625,0],rfl⟩
private theorem s662 : row 1324 = v662 := pair_step 1322 v661 v662 s661 (by decide)
private def v663 : Row := ⟨[1863250,0,3083400,0,3781000,0,2517275,0,3440625,0,471875,0,8556250,0,5859375,0,5859375,0],rfl⟩
private theorem s663 : row 1326 = v663 := pair_step 1324 v662 v663 s662 (by decide)
private def v664 : Row := ⟨[4946650,0,8198350,0,3634150,0,7828250,0,7866250,0,8028125,0,2081250,0,0,0,5859375,0],rfl⟩
private theorem s664 : row 1328 = v664 := pair_step 1326 v663 v664 s663 (by decide)
private def v665 : Row := ⟨[3379375,0,4632275,0,5668375,0,5737900,0,1736875,0,9258750,0,1578125,0,3906250,0,0,0],rfl⟩
private theorem s665 : row 1330 = v665 := pair_step 1328 v664 v665 s664 (by decide)
private def v666 : Row := ⟨[8011650,0,8033225,0,1147900,0,4674375,0,3628750,0,715000,0,2481875,0,0,0,3906250,0],rfl⟩
private theorem s666 : row 1332 = v666 := pair_step 1330 v665 v666 s665 (by decide)
private def v667 : Row := ⟨[6279250,0,4585525,0,4367625,0,2343525,0,9392500,0,9380000,0,7515625,0,7421875,0,0,0],rfl⟩
private theorem s667 : row 1334 = v667 := pair_step 1332 v666 v667 s666 (by decide)
private def v668 : Row := ⟨[1099150,0,1944975,0,5762275,0,13625,0,4350625,0,8767500,0,7445000,0,1953125,0,7421875,0],rfl⟩
private theorem s668 : row 1336 = v668 := pair_step 1334 v667 v668 s667 (by decide)
private def v669 : Row := ⟨[3044125,0,3658775,0,6703750,0,9749775,0,9173125,0,7601250,0,9478125,0,6640625,0,1953125,0],rfl⟩
private theorem s669 : row 1338 = v669 := pair_step 1336 v668 v669 s668 (by decide)
private def v670 : Row := ⟨[6702900,0,2249225,0,1908525,0,4905375,0,8563125,0,3638750,0,3892500,0,1953125,0,6640625,0],rfl⟩
private theorem s670 : row 1340 = v670 := pair_step 1338 v669 v670 s669 (by decide)
private def v671 : Row := ⟨[8952125,0,1989525,0,501750,0,9622275,0,4235000,0,5610000,0,5106250,0,1562500,0,1953125,0],rfl⟩
private theorem s671 : row 1342 = v671 := pair_step 1340 v670 v671 s670 (by decide)
private def v672 : Row := ⟨[1176025,0,2230350,0,2252275,0,7268375,0,3000625,0,9516250,0,6793125,0,5859375,0,1562500,0],rfl⟩
private theorem s672 : row 1344 = v672 := pair_step 1342 v671 v672 s671 (by decide)
private def v673 : Row := ⟨[3406375,0,777775,0,4899125,0,5689150,0,2109375,0,7437500,0,712500,0,1953125,0,5859375,0],rfl⟩
private theorem s673 : row 1346 = v673 := pair_step 1344 v672 v673 s672 (by decide)
private def v674 : Row := ⟨[4184150,0,3407100,0,3552900,0,318250,0,9475625,0,9181250,0,2912500,0,0,0,1953125,0],rfl⟩
private theorem s674 : row 1348 = v674 := pair_step 1346 v673 v674 s673 (by decide)
private def v675 : Row := ⟨[7591250,0,801650,0,6986500,0,1866025,0,8452500,0,1490000,0,1515625,0,7812500,0,0,0],rfl⟩
private theorem s675 : row 1350 = v675 := pair_step 1348 v674 v675 s674 (by decide)
private def v676 : Row := ⟨[8392900,0,4907600,0,7366650,0,848750,0,8706875,0,258750,0,1985000,0,0,0,7812500,0],rfl⟩
private theorem s676 : row 1352 = v676 := pair_step 1350 v675 v676 s675 (by decide)
private def v677 : Row := ⟨[3534875,0,5620525,0,7432625,0,4209150,0,1264375,0,5080000,0,7734375,0,9375000,0,0,0],rfl⟩
private theorem s677 : row 1354 = v677 := pair_step 1352 v676 v677 s676 (by decide)
private def v678 : Row := ⟨[9155400,0,5734975,0,4031025,0,6575500,0,4772500,0,6545625,0,9760625,0,1953125,0,9375000,0],rfl⟩
private theorem s678 : row 1356 = v678 := pair_step 1354 v677 v678 s677 (by decide)
private def v679 : Row := ⟨[5124750,0,7981275,0,7125000,0,3727900,0,2763750,0,5441875,0,6775000,0,6640625,0,1953125,0],rfl⟩
private theorem s679 : row 1358 = v679 := pair_step 1356 v678 v679 s678 (by decide)
private def v680 : Row := ⟨[3340400,0,2345475,0,3914775,0,7776625,0,5578750,0,5354375,0,1051875,0,1953125,0,6640625,0],rfl⟩
private theorem s680 : row 1360 = v680 := pair_step 1358 v679 v680 s679 (by decide)
private def v681 : Row := ⟨[5685875,0,6302650,0,1232375,0,4509775,0,4778750,0,2310000,0,575000,0,9375000,0,1953125,0],rfl⟩
private theorem s681 : row 1362 = v681 := pair_step 1360 v680 v681 s680 (by decide)
private def v682 : Row := ⟨[2222900,0,3023475,0,4605400,0,2449000,0,7235000,0,5247500,0,202500,0,5859375,0,9375000,0],rfl⟩
private theorem s682 : row 1364 = v682 := pair_step 1362 v681 v682 s681 (by decide)
private def v683 : Row := ⟨[5246375,0,456525,0,8032875,0,5361025,0,1559375,0,5575000,0,9509375,0,7812500,0,5859375,0],rfl⟩
private theorem s683 : row 1366 = v683 := pair_step 1364 v682 v683 s682 (by decide)
private def v684 : Row := ⟨[5702900,0,2412725,0,7315400,0,3261375,0,1866250,0,725000,0,5306250,0,0,0,7812500,0],rfl⟩
private theorem s684 : row 1368 = v684 := pair_step 1366 v683 v684 s683 (by decide)
private def v685 : Row := ⟨[8115625,0,3955400,0,3601500,0,9181650,0,3058750,0,7549375,0,4031250,0,1953125,0,0,0],rfl⟩
private theorem s685 : row 1370 = v685 := pair_step 1368 v684 v685 s684 (by decide)
private def v686 : Row := ⟨[2305400,0,6047600,0,476025,0,5054375,0,8863125,0,8943125,0,316250,0,0,0,1953125,0],rfl⟩
private theorem s686 : row 1372 = v686 := pair_step 1370 v685 v686 s685 (by decide)
private def v687 : Row := ⟨[8353000,0,2233650,0,4544500,0,7340400,0,9151875,0,7967500,0,8187500,0,1562500,0,0,0],rfl⟩
private theorem s687 : row 1374 = v687 := pair_step 1372 v686 v687 s686 (by decide)
private def v688 : Row := ⟨[821025,0,9181225,0,4268525,0,8590500,0,2616250,0,2917500,0,6216875,0,1953125,0,1562500,0],rfl⟩
private theorem s688 : row 1376 = v688 := pair_step 1374 v687 v688 s687 (by decide)
private def v689 : Row := ⟨[236625,0,1553775,0,3858750,0,3502900,0,3385625,0,3829375,0,3915625,0,6640625,0,1953125,0],rfl⟩
private theorem s689 : row 1378 = v689 := pair_step 1376 v688 v689 s688 (by decide)
private def v690 : Row := ⟨[1790400,0,222975,0,6171025,0,944750,0,406875,0,4882500,0,5242500,0,1953125,0,6640625,0],rfl⟩
private theorem s690 : row 1380 = v690 := pair_step 1378 v689 v690 s689 (by decide)
private def v691 : Row := ⟨[2013375,0,568900,0,2103625,0,4647275,0,5322500,0,2681875,0,7215625,0,7421875,0,1953125,0],rfl⟩
private theorem s691 : row 1382 = v691 := pair_step 1380 v690 v691 s690 (by decide)
private def v692 : Row := ⟨[2582275,0,504100,0,8224150,0,7770250,0,7719375,0,7775625,0,1815000,0,5859375,0,7421875,0],rfl⟩
private theorem s692 : row 1384 = v692 := pair_step 1382 v691 v692 s691 (by decide)
private def v693 : Row := ⟨[3086375,0,9541525,0,4979125,0,4657900,0,5696875,0,743750,0,3696875,0,3906250,0,5859375,0],rfl⟩
private theorem s693 : row 1386 = v693 := pair_step 1384 v692 v693 s692 (by decide)
private def v694 : Row := ⟨[2862275,0,5605850,0,6327900,0,642000,0,6522500,0,8050000,0,5356250,0,0,0,3906250,0],rfl⟩
private theorem s694 : row 1388 = v694 := pair_step 1386 v693 v694 s693 (by decide)
private def v695 : Row := ⟨[8468125,0,7843525,0,4888375,0,5419150,0,8993125,0,3999375,0,7171875,0,5859375,0,0,0],rfl⟩
private theorem s695 : row 1390 = v695 := pair_step 1388 v694 v695 s694 (by decide)
private def v696 : Row := ⟨[6546025,0,5984475,0,5085400,0,9088125,0,6050625,0,3330625,0,3335000,0,0,0,5859375,0],rfl⟩
private theorem s696 : row 1392 = v696 := pair_step 1390 v695 v696 s695 (by decide)
private def v697 : Row := ⟨[2764875,0,3799900,0,3125125,0,3143525,0,7664375,0,4370625,0,6921875,0,3515625,0,0,0],rfl⟩
private theorem s697 : row 1394 = v697 := pair_step 1392 v696 v697 s696 (by decide)
private def v698 : Row := ⟨[6564775,0,955600,0,5693525,0,5668000,0,9600625,0,3742500,0,2673125,0,1953125,0,3515625,0],rfl⟩
private theorem s698 : row 1396 = v698 := pair_step 1394 v697 v698 s697 (by decide)
private def v699 : Row := ⟨[7520375,0,9376275,0,2373750,0,4387275,0,5179375,0,8623125,0,8712500,0,6640625,0,1953125,0],rfl⟩
private theorem s699 : row 1398 = v699 := pair_step 1396 v698 v699 s698 (by decide)
private def v700 : Row := ⟨[7131025,0,7991100,0,2036650,0,1597250,0,4766250,0,8082500,0,2792500,0,1953125,0,6640625,0],rfl⟩
private theorem s700 : row 1400 = v700 := pair_step 1398 v699 v700 s699 (by decide)
private def v701 : Row := ⟨[5356500,0,5882025,0,6631125,0,9253525,0,6875,0,2819375,0,3543750,0,5468750,0,1953125,0],rfl⟩
private theorem s701 : row 1402 = v701 := pair_step 1400 v700 v701 s700 (by decide)
private def v702 : Row := ⟨[1472900,0,922225,0,608525,0,9169625,0,6406875,0,3428750,0,7724375,0,5859375,0,5468750,0],rfl⟩
private theorem s702 : row 1404 = v702 := pair_step 1402 v701 v702 s701 (by decide)
private def v703 : Row := ⟨[2395125,0,6157775,0,7066000,0,6704775,0,8662500,0,8568750,0,853125,0,0,0,5859375,0],rfl⟩
private theorem s703 : row 1406 = v703 := pair_step 1404 v702 v703 s702 (by decide)
private def v704 : Row := ⟨[8552900,0,3611475,0,1762275,0,5741375,0,5866250,0,7718750,0,8921875,0,0,0,0,0],rfl⟩
private theorem s704 : row 1408 = v704 := pair_step 1406 v703 v704 s703 (by decide)
private def v705 : Row := ⟨[2398750,0,6216025,0,690875,0,7375400,0,865000,0,6465000,0,8984375,0,0,0,0,0],rfl⟩
private theorem s705 : row 1410 = v705 := pair_step 1408 v704 v705 s704 (by decide)
private def v706 : Row := ⟨[8614775,0,9015100,0,6741650,0,4746875,0,2222500,0,8811875,0,7135000,0,0,0,0,0],rfl⟩
private theorem s706 : row 1412 = v706 := pair_step 1410 v705 v706 s705 (by decide)
private def v707 : Row := ⟨[7864250,0,163025,0,830750,0,2556025,0,708125,0,148750,0,1984375,0,5468750,0,0,0],rfl⟩
private theorem s707 : row 1414 = v707 := pair_step 1412 v706 v707 s706 (by decide)
private def v708 : Row := ⟨[8027275,0,8792475,0,7524775,0,7183000,0,8147500,0,5114375,0,4988750,0,1953125,0,5468750,0],rfl⟩
private theorem s708 : row 1416 = v708 := pair_step 1414 v707 v708 s707 (by decide)
private def v709 : Row := ⟨[7054125,0,7620650,0,8138750,0,1693525,0,2285625,0,6151250,0,9446875,0,6640625,0,1953125,0],rfl⟩
private theorem s709 : row 1418 = v709 := pair_step 1416 v708 v709 s708 (by decide)
private def v710 : Row := ⟨[4909150,0,8462350,0,4402275,0,7390375,0,1078750,0,1282500,0,9326875,0,1953125,0,6640625,0],rfl⟩
private theorem s710 : row 1420 = v710 := pair_step 1418 v709 v710 s709 (by decide)
private def v711 : Row := ⟨[3605875,0,4273275,0,8564875,0,7781650,0,2503750,0,8581875,0,7137500,0,3515625,0,1953125,0],rfl⟩
private theorem s711 : row 1422 = v711 := pair_step 1420 v710 v711 s710 (by decide)
private def v712 : Row := ⟨[7879150,0,762225,0,8321025,0,2350250,0,5250625,0,7831875,0,4258750,0,5859375,0,3515625,0],rfl⟩
private theorem s712 : row 1424 = v712 := pair_step 1422 v711 v712 s711 (by decide)
private def v713 : Row := ⟨[8641375,0,7492775,0,6090375,0,4861025,0,4596875,0,5612500,0,8790625,0,5859375,0,5859375,0],rfl⟩
private theorem s713 : row 1426 = v713 := pair_step 1424 v712 v713 s712 (by decide)
private def v714 : Row := ⟨[6368525,0,6585850,0,4556025,0,2543875,0,1850625,0,5590625,0,2331250,0,0,0,5859375,0],rfl⟩
private theorem s714 : row 1428 = v714 := pair_step 1426 v713 v714 s713 (by decide)
private def v715 : Row := ⟨[3188750,0,2588525,0,384000,0,2550400,0,2111875,0,1274375,0,7515625,0,3906250,0,0,0],rfl⟩
private theorem s715 : row 1430 = v715 := pair_step 1428 v714 v715 s714 (by decide)
private def v716 : Row := ⟨[5777275,0,9670725,0,757275,0,3358750,0,9097500,0,1949375,0,7810000,0,0,0,3906250,0],rfl⟩
private theorem s716 : row 1432 = v716 := pair_step 1430 v715 v716 s715 (by decide)
private def v717 : Row := ⟨[5682375,0,698025,0,5083250,0,6749775,0,1955000,0,1161250,0,1187500,0,7421875,0,0,0],rfl⟩
private theorem s717 : row 1434 = v717 := pair_step 1432 v716 v717 s716 (by decide)
private def v718 : Row := ⟨[6380400,0,1832475,0,8981025,0,2979250,0,210000,0,3126875,0,9257500,0,1953125,0,7421875,0],rfl⟩
private theorem s718 : row 1436 = v718 := pair_step 1434 v717 v718 s717 (by decide)
private def v719 : Row := ⟨[8212875,0,1755650,0,7091250,0,499775,0,8376250,0,2273125,0,4165625,0,6640625,0,1953125,0],rfl⟩
private theorem s719 : row 1438 = v719 := pair_step 1436 v718 v719 s718 (by decide)
private def v720 : Row := ⟨[202900,0,3980475,0,6627275,0,6214750,0,1063125,0,107500,0,1408125,0,1953125,0,6640625,0],rfl⟩
private theorem s720 : row 1440 = v720 := pair_step 1438 v719 v720 s719 (by decide)
private def v721 : Row := ⟨[4183375,0,7070775,0,1654875,0,9216025,0,6953750,0,6297500,0,6278125,0,1562500,0,1953125,0],rfl⟩
private theorem s721 : row 1442 = v721 := pair_step 1440 v720 v721 s720 (by decide)
private def v722 : Row := ⟨[1488525,0,6274100,0,9096025,0,2546500,0,6203750,0,7313125,0,7043125,0,5859375,0,1562500,0],rfl⟩
private theorem s722 : row 1444 = v722 := pair_step 1442 v721 v722 s721 (by decide)
private def v723 : Row := ⟨[7762625,0,1437150,0,3614750,0,2251650,0,7171875,0,7500000,0,6025000,0,1953125,0,5859375,0],rfl⟩
private theorem s723 : row 1446 = v723 := pair_step 1444 v722 v723 s722 (by decide)
private def v724 : Row := ⟨[9199775,0,5153975,0,6115400,0,4330750,0,6194375,0,7525000,0,1209375,0,0,0,1953125,0],rfl⟩
private theorem s724 : row 1448 = v724 := pair_step 1446 v723 v724 s723 (by decide)
private def v725 : Row := ⟨[4588125,0,476650,0,3577125,0,7741025,0,6874375,0,4052500,0,812500,0,7812500,0,0,0],rfl⟩
private theorem s725 : row 1450 = v725 := pair_step 1448 v724 v725 s724 (by decide)
private def v726 : Row := ⟨[5064775,0,2482600,0,1976025,0,6486250,0,9097500,0,8133750,0,1453750,0,0,0,7812500,0],rfl⟩
private theorem s726 : row 1452 = v726 := pair_step 1450 v725 v726 s725 (by decide)
private def v727 : Row := ⟨[7547375,0,5014275,0,3773250,0,7131025,0,5545625,0,3501875,0,2578125,0,9375000,0,0,0],rfl⟩
private theorem s727 : row 1454 = v727 := pair_step 1452 v726 v727 s726 (by decide)
private def v728 : Row := ⟨[2796025,0,7809975,0,9281025,0,2431750,0,7272500,0,3639375,0,1807500,0,1953125,0,9375000,0],rfl⟩
private theorem s728 : row 1456 = v728 := pair_step 1454 v727 v728 s727 (by decide)
private def v729 : Row := ⟨[840375,0,7015650,0,4700000,0,5884150,0,7826250,0,2848125,0,681250,0,6640625,0,1953125,0],rfl⟩
private theorem s729 : row 1458 = v729 := pair_step 1456 v728 v729 s728 (by decide)
private def v730 : Row := ⟨[7856025,0,6654850,0,2071025,0,5492250,0,6672500,0,651250,0,4426875,0,1953125,0,6640625,0],rfl⟩
private theorem s730 : row 1460 = v730 := pair_step 1458 v729 v730 s729 (by decide)
private def v731 : Row := ⟨[4745250,0,6071400,0,8948000,0,3009775,0,7497500,0,1825625,0,8778125,0,9375000,0,1953125,0],rfl⟩
private theorem s731 : row 1462 = v731 := pair_step 1460 v730 v731 s730 (by decide)
private def v732 : Row := ⟨[1051025,0,4176600,0,199150,0,5461500,0,1453750,0,7731875,0,2405625,0,5859375,0,9375000,0],rfl⟩
private theorem s732 : row 1464 = v732 := pair_step 1462 v731 v732 s731 (by decide)
private def v733 : Row := ⟨[5227625,0,5178400,0,1201625,0,2001650,0,762500,0,559375,0,368750,0,7812500,0,5859375,0],rfl⟩
private theorem s733 : row 1466 = v733 := pair_step 1464 v732 v733 s732 (by decide)
private def v734 : Row := ⟨[640400,0,9472100,0,7612275,0,4852000,0,1319375,0,9615625,0,1650000,0,0,0,7812500,0],rfl⟩
private theorem s734 : row 1468 = v734 := pair_step 1466 v733 v734 s733 (by decide)
private def v735 : Row := ⟨[346875,0,3396025,0,114000,0,681650,0,9293125,0,1127500,0,6453125,0,1953125,0,0,0],rfl⟩
private theorem s735 : row 1470 = v735 := pair_step 1468 v734 v735 s734 (by decide)
private def v736 : Row := ⟨[3742900,0,1513225,0,5710400,0,5926250,0,4175625,0,3927500,0,3691250,0,0,0,1953125,0],rfl⟩
private theorem s736 : row 1472 = v736 := pair_step 1470 v735 v736 s735 (by decide)
private def v737 : Row := ⟨[5256125,0,2955525,0,4322625,0,4871650,0,5620625,0,3264375,0,4203125,0,1562500,0,0,0],rfl⟩
private theorem s737 : row 1474 = v737 := pair_step 1472 v736 v737 s736 (by decide)
private def v738 : Row := ⟨[8211650,0,5631225,0,7643525,0,5149875,0,1991250,0,2745625,0,8029375,0,1953125,0,1562500,0],rfl⟩
private theorem s738 : row 1476 = v738 := pair_step 1474 v737 v738 s737 (by decide)
private def v739 : Row := ⟨[4077250,0,9338150,0,6433750,0,3393525,0,4541875,0,3970000,0,6806250,0,6640625,0,1953125,0],rfl⟩
private theorem s739 : row 1478 = v739 := pair_step 1476 v738 v739 s738 (by decide)
private def v740 : Row := ⟨[3649775,0,9063600,0,3624150,0,2879125,0,328750,0,8773125,0,4711250,0,1953125,0,6640625,0],rfl⟩
private theorem s740 : row 1480 = v740 := pair_step 1478 v739 v740 s739 (by decide)
private def v741 : Row := ⟨[2947750,0,2837650,0,4663000,0,7912900,0,8041250,0,1025625,0,2918750,0,7421875,0,1953125,0],rfl⟩
private theorem s741 : row 1482 = v741 := pair_step 1480 v740 v741 s740 (by decide)
private def v742 : Row := ⟨[5785400,0,719725,0,8192900,0,6798375,0,2719375,0,5181875,0,5971250,0,5859375,0,7421875,0],rfl⟩
private theorem s742 : row 1484 = v742 := pair_step 1482 v741 v742 s741 (by decide)
private def v743 : Row := ⟨[6505125,0,6607150,0,413500,0,7236025,0,8806250,0,415625,0,9400000,0,3906250,0,5859375,0],rfl⟩
private theorem s743 : row 1486 = v743 := pair_step 1484 v742 v743 s742 (by decide)
private def v744 : Row := ⟨[3346650,0,399600,0,452900,0,7623250,0,8710000,0,7956250,0,9512500,0,0,0,3906250,0],rfl⟩
private theorem s744 : row 1488 = v744 := pair_step 1486 v743 v744 s743 (by decide)
private def v745 : Row := ⟨[3746250,0,5096650,0,9135250,0,7934775,0,3508750,0,8124375,0,2953125,0,5859375,0,0,0],rfl⟩
private theorem s745 : row 1490 = v745 := pair_step 1488 v744 v745 s744 (by decide)
private def v746 : Row := ⟨[8842900,0,1293850,0,7272900,0,3241250,0,6050625,0,4955625,0,850625,0,0,0,5859375,0],rfl⟩
private theorem s746 : row 1492 = v746 := pair_step 1490 v745 v746 s745 (by decide)
private def v747 : Row := ⟨[371125,0,3896775,0,4387625,0,1143525,0,6086250,0,6308125,0,4109375,0,3515625,0,0,0],rfl⟩
private theorem s747 : row 1494 = v747 := pair_step 1492 v746 v747 s746 (by decide)
private def v748 : Row := ⟨[4267900,0,3499350,0,3287275,0,977375,0,5850625,0,6305000,0,4485625,0,1953125,0,3515625,0],rfl⟩
private theorem s748 : row 1496 = v748 := pair_step 1494 v747 v748 s747 (by decide)
private def v749 : Row := ⟨[7767250,0,4426275,0,7995625,0,7871650,0,2429375,0,1732500,0,1056250,0,6640625,0,1953125,0],rfl⟩
private theorem s749 : row 1498 = v749 := pair_step 1496 v748 v749 s748 (by decide)
private def v750 : Row := ⟨[2427900,0,3784850,0,4646025,0,5797250,0,3516250,0,1035625,0,8120625,0,1953125,0,6640625,0],rfl⟩
private theorem s750 : row 1500 = v750 := pair_step 1498 v749 v750 s749 (by decide)
private def v751 : Row := ⟨[6212750,0,8697650,0,2081125,0,3612900,0,2725625,0,9756875,0,6278125,0,5468750,0,1953125,0],rfl⟩
private theorem s751 : row 1502 = v751 := pair_step 1500 v750 v751 s750 (by decide)
private def v752 : Row := ⟨[5144775,0,2153475,0,1046025,0,2260250,0,2188125,0,5522500,0,4068125,0,5859375,0,5468750,0],rfl⟩
private theorem s752 : row 1504 = v752 := pair_step 1502 v751 v752 s751 (by decide)
private def v753 : Row := ⟨[7298250,0,3379650,0,2812875,0,1548525,0,5912500,0,3162500,0,1868750,0,0,0,5859375,0],rfl⟩
private theorem s753 : row 1506 = v753 := pair_step 1504 v752 v753 s752 (by decide)
private def v754 : Row := ⟨[912275,0,7623975,0,5340400,0,6394500,0,1022500,0,8406250,0,1359375,0,0,0,0,0],rfl⟩
private theorem s754 : row 1508 = v754 := pair_step 1506 v753 v754 s753 (by decide)
private def v755 : Row := ⟨[8536250,0,9094150,0,953375,0,7234775,0,3193125,0,1605625,0,7890625,0,0,0,0,0],rfl⟩
private theorem s755 : row 1510 = v755 := pair_step 1508 v754 v755 s754 (by decide)
private def v756 : Row := ⟨[7864775,0,6121350,0,1976025,0,9759375,0,6910000,0,7311875,0,8556875,0,0,0,0,0],rfl⟩
private theorem s756 : row 1512 = v756 := pair_step 1510 v755 v756 s755 (by decide)
private def v757 : Row := ⟨[4220500,0,7447400,0,1624500,0,6884150,0,1083125,0,8726875,0,343750,0,5468750,0,0,0],rfl⟩
private theorem s757 : row 1514 = v757 := pair_step 1512 v756 v757 s756 (by decide)
private def v758 : Row := ⟨[1902275,0,9617475,0,5196650,0,9054875,0,1272500,0,645625,0,6801250,0,1953125,0,5468750,0],rfl⟩
private theorem s758 : row 1516 = v758 := pair_step 1514 v757 v758 s757 (by decide)
private def v759 : Row := ⟨[1754125,0,7514400,0,5088750,0,4865400,0,5395000,0,1995000,0,1009375,0,6640625,0,1953125,0],rfl⟩
private theorem s759 : row 1518 = v759 := pair_step 1516 v758 v759 s758 (by decide)
private def v760 : Row := ⟨[9268525,0,2927975,0,8261650,0,2137250,0,8422500,0,2829375,0,983125,0,1953125,0,6640625,0],rfl⟩
private theorem s760 : row 1520 = v760 := pair_step 1518 v759 v760 s759 (by decide)
private def v761 : Row := ⟨[2430875,0,5682650,0,4718000,0,8859775,0,5222500,0,4581875,0,7137500,0,3515625,0,1953125,0],rfl⟩
private theorem s761 : row 1522 = v761 := pair_step 1520 v760 v761 s760 (by decide)
private def v762 : Row := ⟨[8113525,0,4962225,0,5321025,0,7081500,0,1813125,0,4847500,0,2555625,0,5859375,0,3515625,0],rfl⟩
private theorem s762 : row 1524 = v762 := pair_step 1522 v761 v762 s761 (by decide)
private def v763 : Row := ⟨[3310125,0,2917775,0,196625,0,7595400,0,5753125,0,4893750,0,5118750,0,5859375,0,5859375,0],rfl⟩
private theorem s763 : row 1526 = v763 := pair_step 1524 v762 v763 s762 (by decide)
private def v764 : Row := ⟨[6227900,0,2238975,0,3915400,0,4681375,0,9506875,0,7059375,0,2581250,0,0,0,5859375,0],rfl⟩
private theorem s764 : row 1528 = v764 := pair_step 1526 v763 v764 s763 (by decide)
private def v765 : Row := ⟨[8466875,0,9138525,0,4474625,0,5612900,0,2486875,0,6961875,0,9546875,0,3906250,0,0,0],rfl⟩
private theorem s765 : row 1530 = v765 := pair_step 1528 v764 v765 s764 (by decide)
private def v766 : Row := ⟨[7839775,0,761350,0,4663525,0,7511875,0,8706875,0,7090000,0,3372500,0,0,0,3906250,0],rfl⟩
private theorem s766 : row 1532 = v766 := pair_step 1530 v765 v766 s765 (by decide)
private def v767 : Row := ⟨[8601125,0,3451150,0,3455125,0,3734150,0,4283125,0,6614375,0,718750,0,7421875,0,0,0],rfl⟩
private theorem s767 : row 1534 = v767 := pair_step 1532 v766 v767 s766 (by decide)
private def v768 : Row := ⟨[2286650,0,2891850,0,2824775,0,9460500,0,9741250,0,1392500,0,1304375,0,1953125,0,7421875,0],rfl⟩
private theorem s768 : row 1536 = v768 := pair_step 1534 v767 v768 s767 (by decide)
private def v769 : Row := ⟨[5178500,0,4540025,0,3181875,0,9218525,0,7579375,0,851250,0,4712500,0,6640625,0,1953125,0],rfl⟩
private theorem s769 : row 1538 = v769 := pair_step 1536 v768 v769 s768 (by decide)
private def v770 : Row := ⟨[9718525,0,8836725,0,7830400,0,9086625,0,7235000,0,482500,0,8689375,0,1953125,0,6640625,0],rfl⟩
private theorem s770 : row 1540 = v770 := pair_step 1538 v769 v770 s769 (by decide)
private def v771 : Row := ⟨[8789625,0,5120775,0,6323625,0,3341025,0,9672500,0,1125625,0,3543750,0,1562500,0,1953125,0],rfl⟩
private theorem s771 : row 1542 = v771 := pair_step 1540 v770 v771 s770 (by decide)
private def v772 : Row := ⟨[4144775,0,5630350,0,8517900,0,7199625,0,3547500,0,9016250,0,7293125,0,5859375,0,1562500,0],rfl⟩
private theorem s772 : row 1544 = v772 := pair_step 1542 v771 v772 s771 (by decide)
private def v773 : Row := ⟨[9500,0,2877775,0,3892875,0,8970400,0,2468750,0,1703125,0,7431250,0,1953125,0,5859375,0],rfl⟩
private theorem s773 : row 1546 = v773 := pair_step 1544 v772 v773 s772 (by decide)
private def v774 : Row := ⟨[2887275,0,4166475,0,7115400,0,5999500,0,6819375,0,9375,0,9271875,0,0,0,1953125,0],rfl⟩
private theorem s774 : row 1548 = v774 := pair_step 1546 v773 v774 s773 (by decide)
private def v775 : Row := ⟨[7053750,0,8745400,0,9542750,0,334775,0,5296250,0,755625,0,5968750,0,7812500,0,0,0],rfl⟩
private theorem s775 : row 1550 = v775 := pair_step 1548 v774 v775 s774 (by decide)
private def v776 : Row := ⟨[6033525,0,9041975,0,882275,0,7826875,0,3628750,0,383750,0,922500,0,0,0,7812500,0],rfl⟩
private theorem s776 : row 1552 = v776 := pair_step 1550 v775 v776 s775 (by decide)
private def v777 : Row := ⟨[5309875,0,1283025,0,7535750,0,2631025,0,61250,0,5830000,0,3281250,0,9375000,0,0,0],rfl⟩
private theorem s777 : row 1554 = v777 := pair_step 1552 v776 v777 s776 (by decide)
private def v778 : Row := ⟨[6592900,0,1291225,0,5156025,0,1803625,0,3913125,0,4639375,0,3620000,0,1953125,0,9375000,0],rfl⟩
private theorem s778 : row 1556 = v778 := pair_step 1554 v777 v778 s777 (by decide)
private def v779 : Row := ⟨[7884125,0,971900,0,7743750,0,6477900,0,3123125,0,4160625,0,446875,0,6640625,0,1953125,0],rfl⟩
private theorem s779 : row 1558 = v779 := pair_step 1556 v778 v779 s778 (by decide)
private def v780 : Row := ⟨[8856025,0,4323600,0,6477275,0,4770375,0,1906875,0,9620000,0,7801875,0,1953125,0,6640625,0],rfl⟩
private theorem s780 : row 1560 = v780 := pair_step 1558 v779 v780 s779 (by decide)
private def v781 : Row := ⟨[3414000,0,8574525,0,648000,0,5806650,0,450625,0,5247500,0,3309375,0,9375000,0,1953125,0],rfl⟩
private theorem s781 : row 1562 = v781 := pair_step 1560 v780 v781 s780 (by decide)
private def v782 : Row := ⟨[2222900,0,642225,0,7902275,0,8083375,0,9344375,0,4356875,0,4608750,0,5859375,0,9375000,0],rfl⟩
private theorem s782 : row 1564 = v782 := pair_step 1562 v781 v782 s781 (by decide)
private def v783 : Row := ⟨[2865125,0,915900,0,5698500,0,8798525,0,9731250,0,9215625,0,6853125,0,7812500,0,5859375,0],rfl⟩
private theorem s783 : row 1566 = v783 := pair_step 1564 v782 v783 s782 (by decide)
private def v784 : Row := ⟨[3781025,0,4031475,0,6346650,0,4098875,0,4678750,0,2881250,0,7759375,0,0,0,7812500,0],rfl⟩
private theorem s784 : row 1568 = v784 := pair_step 1566 v783 v784 s783 (by decide)
private def v785 : Row := ⟨[7812500,0,1664775,0,6001500,0,8197275,0,5761875,0,8377500,0,4968750,0,1953125,0,0,0],rfl⟩
private theorem s785 : row 1570 = v785 := pair_step 1568 v784 v785 s784 (by decide)
theorem finite_calculation : lookup (row 1570) 0 = 7812500 :=
  (congrArg (fun v => lookup v 0) s785).trans (by decide : lookup v785 0 = 7812500)
end Morse785
