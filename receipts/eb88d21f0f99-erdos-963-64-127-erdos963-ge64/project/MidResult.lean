import MidBlock0
import MidBlock1
import MidBlock2
import MidBlock3
import MidBlock4
import MidBlock5
import MidBlock6
import MidBlock7
open Finset
namespace H17Proof
set_option maxHeartbeats 0
set_option maxRecDepth 65536

lemma checkTreeMid_split {excs : Array (List Class)} {fixed avail : List Class} {v : Class} {y n : TreeMid}
    (hv : avail.contains v = true)
    (hy : checkTreeMid excs (v :: fixed) (avail.erase v) y = true)
    (hn : checkTreeMid excs fixed (avail.erase v) n = true) :
    checkTreeMid excs fixed avail (.split v y n) = true := by
  unfold checkTreeMid; rw [hv, hy, hn]; rfl

def midRoot : TreeMid := (.split 1 (.split 2 (.split 3 (.split 4 midTree0 (.split 5 midTree1 (.split 6 midTree2 (.split 7 midTree3 (.split 8 midTree4 (.split 9 midTree5 (.split 10 midTree6 (.split 11 midTree7 (.split 12 midTree8 (.split 13 midTree9 (.split 14 midTree10 (.split 15 midTree11 (.split 16 midTree12 (.split 17 midTree13 (.split 18 midTree14 (.split 19 midTree15 (.split 20 midTree16 midTree17))))))))))))))))) (.split 4 midTree18 (.split 5 midTree19 (.split 6 midTree20 (.split 7 midTree21 (.split 8 midTree22 (.split 9 midTree23 (.split 10 midTree24 (.split 11 midTree25 (.split 12 midTree26 (.split 13 midTree27 (.split 14 midTree28 (.split 15 midTree29 (.split 16 midTree30 (.split 17 midTree31 (.split 18 midTree32 (.split 19 midTree33 (.split 20 midTree34 midTree35)))))))))))))))))) (.split 3 (.split 4 (.split 5 midTree36 (.split 6 midTree37 (.split 7 midTree38 (.split 8 midTree39 (.split 9 midTree40 (.split 10 midTree41 (.split 11 midTree42 (.split 12 midTree43 (.split 13 midTree44 (.split 14 midTree45 (.split 15 midTree46 (.split 16 midTree47 (.split 17 midTree48 (.split 18 midTree49 (.split 19 midTree50 midTree51))))))))))))))) (.split 5 midTree52 (.split 6 midTree53 (.split 7 midTree54 (.split 8 midTree55 (.split 9 midTree56 (.split 10 midTree57 (.split 11 midTree58 (.split 12 midTree59 (.split 13 midTree60 (.split 14 midTree61 (.split 15 midTree62 (.split 16 midTree63 (.split 17 midTree64 (.split 18 midTree65 (.split 19 midTree66 (.split 20 midTree67 (.split 21 midTree68 midTree69)))))))))))))))))) (.split 4 (.split 5 (.split 6 midTree70 (.split 7 midTree71 (.split 8 midTree72 (.split 9 midTree73 (.split 10 midTree74 (.split 11 midTree75 (.split 12 midTree76 (.split 13 midTree77 (.split 14 midTree78 (.split 15 midTree79 (.split 16 midTree80 (.split 17 midTree81 (.split 18 midTree82 (.split 19 midTree83 midTree84)))))))))))))) (.split 6 midTree85 (.split 7 midTree86 (.split 8 midTree87 (.split 9 midTree88 (.split 10 midTree89 (.split 11 midTree90 (.split 12 midTree91 (.split 13 midTree92 (.split 14 midTree93 (.split 15 midTree94 (.split 16 midTree95 (.split 17 midTree96 (.split 18 midTree97 (.split 19 midTree98 (.split 20 midTree99 midTree100)))))))))))))))) (.split 5 (.split 6 (.split 7 midTree101 (.split 8 midTree102 (.split 9 midTree103 (.split 10 midTree104 (.split 11 midTree105 (.split 12 midTree106 (.split 13 midTree107 (.split 14 midTree108 (.split 15 midTree109 (.split 16 midTree110 (.split 17 midTree111 (.split 18 midTree112 midTree113)))))))))))) (.split 7 midTree114 (.split 8 midTree115 (.split 9 midTree116 (.split 10 midTree117 (.split 11 midTree118 (.split 12 midTree119 (.split 13 midTree120 (.split 14 midTree121 (.split 15 midTree122 (.split 16 midTree123 (.split 17 midTree124 (.split 18 midTree125 (.split 19 midTree126 (.split 20 midTree127 midTree128))))))))))))))) (.split 6 (.split 7 (.split 8 midTree129 (.split 9 midTree130 (.split 10 midTree131 (.split 11 midTree132 (.split 12 midTree133 (.split 13 midTree134 (.split 14 midTree135 (.split 15 midTree136 (.split 16 midTree137 (.split 17 midTree138 (.split 18 midTree139 midTree140))))))))))) (.split 8 midTree141 (.split 9 midTree142 (.split 10 midTree143 (.split 11 midTree144 (.split 12 midTree145 (.split 13 midTree146 (.split 14 midTree147 (.split 15 midTree148 (.split 16 midTree149 (.split 17 midTree150 (.split 18 midTree151 (.split 19 midTree152 (.split 20 midTree153 midTree154)))))))))))))) (.split 7 (.split 8 (.split 9 midTree155 (.split 10 midTree156 (.split 11 midTree157 (.split 12 midTree158 (.split 13 midTree159 (.split 14 midTree160 (.split 15 midTree161 (.split 16 midTree162 (.split 17 midTree163 (.split 18 midTree164 midTree165)))))))))) (.split 9 midTree166 (.split 10 midTree167 (.split 11 midTree168 (.split 12 midTree169 (.split 13 midTree170 (.split 14 midTree171 (.split 15 midTree172 (.split 16 midTree173 (.split 17 midTree174 (.split 18 midTree175 (.split 19 midTree176 (.split 20 midTree177 midTree178))))))))))))) (.split 8 (.split 9 (.split 10 midTree179 (.split 11 midTree180 (.split 12 midTree181 (.split 13 midTree182 (.split 14 midTree183 (.split 15 midTree184 (.split 16 midTree185 (.split 17 midTree186 (.split 18 midTree187 midTree188))))))))) (.split 10 midTree189 (.split 11 midTree190 (.split 12 midTree191 (.split 13 midTree192 (.split 14 midTree193 (.split 15 midTree194 (.split 16 midTree195 (.split 17 midTree196 (.split 18 midTree197 (.split 19 midTree198 midTree199))))))))))) (.split 9 (.split 10 (.split 11 midTree200 (.split 12 midTree201 (.split 13 midTree202 (.split 14 midTree203 (.split 15 midTree204 (.split 16 midTree205 (.split 17 midTree206 (.split 18 midTree207 midTree208)))))))) (.split 11 midTree209 (.split 12 midTree210 (.split 13 midTree211 (.split 14 midTree212 (.split 15 midTree213 (.split 16 midTree214 (.split 17 midTree215 (.split 18 midTree216 (.split 19 midTree217 midTree218)))))))))) (.split 10 (.split 11 (.split 12 midTree219 (.split 13 midTree220 (.split 14 midTree221 (.split 15 midTree222 (.split 16 midTree223 (.split 17 midTree224 (.split 18 midTree225 midTree226))))))) (.split 12 midTree227 (.split 13 midTree228 (.split 14 midTree229 (.split 15 midTree230 (.split 16 midTree231 (.split 17 midTree232 (.split 18 midTree233 (.split 19 midTree234 midTree235))))))))) (.split 11 (.split 12 (.split 13 midTree236 (.split 14 midTree237 (.split 15 midTree238 (.split 16 midTree239 (.split 17 midTree240 midTree241))))) (.split 13 midTree242 (.split 14 midTree243 (.split 15 midTree244 (.split 16 midTree245 (.split 17 midTree246 (.split 18 midTree247 (.split 19 midTree248 midTree249)))))))) (.split 12 (.split 13 (.split 14 midTree250 (.split 15 midTree251 (.split 16 midTree252 (.split 17 midTree253 midTree254)))) (.split 14 midTree255 (.split 15 midTree256 (.split 16 midTree257 (.split 17 midTree258 (.split 18 midTree259 (.split 19 midTree260 midTree261))))))) (.split 13 (.split 14 (.split 15 midTree262 (.split 16 midTree263 (.split 17 midTree264 midTree265))) (.split 15 midTree266 (.split 16 midTree267 (.split 17 midTree268 (.split 18 midTree269 (.split 19 midTree270 midTree271)))))) (.split 14 (.split 15 (.split 16 midTree272 (.split 17 midTree273 midTree274)) (.split 16 midTree275 (.split 17 midTree276 (.split 18 midTree277 (.split 19 midTree278 midTree279))))) (.split 15 (.split 16 (.split 17 midTree280 midTree281) (.split 17 midTree282 (.split 18 midTree283 midTree284))) (.split 16 (.split 17 midTree285 (.split 18 midTree286 midTree287)) (.split 17 (.split 18 midTree288 midTree289) (.split 18 (.split 19 midTree290 midTree291) (.split 19 midTree292 (.split 20 midTree293 (.split 21 midTree294 (.split 22 midTree295 (.split 23 midTree296 midTree297)))))))))))))))))))))) (.split 2 (.split 3 (.split 4 midTree298 (.split 5 midTree299 (.split 6 midTree300 (.split 7 midTree301 (.split 8 midTree302 (.split 9 midTree303 (.split 10 midTree304 (.split 11 midTree305 (.split 12 midTree306 (.split 13 midTree307 (.split 14 midTree308 (.split 15 midTree309 (.split 16 midTree310 (.split 17 midTree311 (.split 18 midTree312 (.split 19 midTree313 (.split 20 midTree314 midTree315))))))))))))))))) (.split 4 midTree316 (.split 5 midTree317 (.split 6 midTree318 (.split 7 midTree319 (.split 8 midTree320 (.split 9 midTree321 (.split 10 midTree322 (.split 11 midTree323 (.split 12 midTree324 (.split 13 midTree325 (.split 14 midTree326 (.split 15 midTree327 (.split 16 midTree328 (.split 17 midTree329 (.split 18 midTree330 (.split 19 midTree331 midTree332))))))))))))))))) (.split 3 (.split 4 (.split 5 midTree333 (.split 6 midTree334 (.split 7 midTree335 (.split 8 midTree336 (.split 9 midTree337 (.split 10 midTree338 (.split 11 midTree339 (.split 12 midTree340 (.split 13 midTree341 (.split 14 midTree342 (.split 15 midTree343 (.split 16 midTree344 (.split 17 midTree345 (.split 18 midTree346 (.split 19 midTree347 midTree348))))))))))))))) (.split 5 midTree349 (.split 6 midTree350 (.split 7 midTree351 (.split 8 midTree352 (.split 9 midTree353 (.split 10 midTree354 (.split 11 midTree355 (.split 12 midTree356 (.split 13 midTree357 (.split 14 midTree358 (.split 15 midTree359 (.split 16 midTree360 (.split 17 midTree361 (.split 18 midTree362 (.split 19 midTree363 (.split 20 midTree364 (.split 21 midTree365 midTree366)))))))))))))))))) (.split 4 (.split 5 (.split 6 midTree367 (.split 7 midTree368 (.split 8 midTree369 (.split 9 midTree370 (.split 10 midTree371 (.split 11 midTree372 (.split 12 midTree373 (.split 13 midTree374 (.split 14 midTree375 (.split 15 midTree376 (.split 16 midTree377 (.split 17 midTree378 (.split 18 midTree379 (.split 19 midTree380 midTree381)))))))))))))) (.split 6 midTree382 (.split 7 midTree383 (.split 8 midTree384 (.split 9 midTree385 (.split 10 midTree386 (.split 11 midTree387 (.split 12 midTree388 (.split 13 midTree389 (.split 14 midTree390 (.split 15 midTree391 (.split 16 midTree392 (.split 17 midTree393 (.split 18 midTree394 (.split 19 midTree395 (.split 20 midTree396 midTree397)))))))))))))))) (.split 5 (.split 6 (.split 7 midTree398 (.split 8 midTree399 (.split 9 midTree400 (.split 10 midTree401 (.split 11 midTree402 (.split 12 midTree403 (.split 13 midTree404 (.split 14 midTree405 (.split 15 midTree406 (.split 16 midTree407 (.split 17 midTree408 (.split 18 midTree409 midTree410)))))))))))) (.split 7 midTree411 (.split 8 midTree412 (.split 9 midTree413 (.split 10 midTree414 (.split 11 midTree415 (.split 12 midTree416 (.split 13 midTree417 (.split 14 midTree418 (.split 15 midTree419 (.split 16 midTree420 (.split 17 midTree421 (.split 18 midTree422 (.split 19 midTree423 (.split 20 midTree424 midTree425))))))))))))))) (.split 6 (.split 7 (.split 8 midTree426 (.split 9 midTree427 (.split 10 midTree428 (.split 11 midTree429 (.split 12 midTree430 (.split 13 midTree431 (.split 14 midTree432 (.split 15 midTree433 (.split 16 midTree434 (.split 17 midTree435 (.split 18 midTree436 midTree437))))))))))) (.split 8 midTree438 (.split 9 midTree439 (.split 10 midTree440 (.split 11 midTree441 (.split 12 midTree442 (.split 13 midTree443 (.split 14 midTree444 (.split 15 midTree445 (.split 16 midTree446 (.split 17 midTree447 (.split 18 midTree448 (.split 19 midTree449 midTree450))))))))))))) (.split 7 (.split 8 (.split 9 midTree451 (.split 10 midTree452 (.split 11 midTree453 (.split 12 midTree454 (.split 13 midTree455 (.split 14 midTree456 (.split 15 midTree457 (.split 16 midTree458 (.split 17 midTree459 (.split 18 midTree460 midTree461)))))))))) (.split 9 midTree462 (.split 10 midTree463 (.split 11 midTree464 (.split 12 midTree465 (.split 13 midTree466 (.split 14 midTree467 (.split 15 midTree468 (.split 16 midTree469 (.split 17 midTree470 (.split 18 midTree471 (.split 19 midTree472 midTree473)))))))))))) (.split 8 (.split 9 (.split 10 midTree474 (.split 11 midTree475 (.split 12 midTree476 (.split 13 midTree477 (.split 14 midTree478 (.split 15 midTree479 (.split 16 midTree480 (.split 17 midTree481 (.split 18 midTree482 midTree483))))))))) (.split 10 midTree484 (.split 11 midTree485 (.split 12 midTree486 (.split 13 midTree487 (.split 14 midTree488 (.split 15 midTree489 (.split 16 midTree490 (.split 17 midTree491 (.split 18 midTree492 (.split 19 midTree493 midTree494))))))))))) (.split 9 (.split 10 (.split 11 midTree495 (.split 12 midTree496 (.split 13 midTree497 (.split 14 midTree498 (.split 15 midTree499 (.split 16 midTree500 (.split 17 midTree501 (.split 18 midTree502 midTree503)))))))) (.split 11 midTree504 (.split 12 midTree505 (.split 13 midTree506 (.split 14 midTree507 (.split 15 midTree508 (.split 16 midTree509 (.split 17 midTree510 (.split 18 midTree511 (.split 19 midTree512 midTree513)))))))))) (.split 10 (.split 11 (.split 12 midTree514 (.split 13 midTree515 (.split 14 midTree516 (.split 15 midTree517 (.split 16 midTree518 (.split 17 midTree519 (.split 18 midTree520 midTree521))))))) (.split 12 midTree522 (.split 13 midTree523 (.split 14 midTree524 (.split 15 midTree525 (.split 16 midTree526 (.split 17 midTree527 (.split 18 midTree528 midTree529)))))))) (.split 11 (.split 12 (.split 13 midTree530 (.split 14 midTree531 (.split 15 midTree532 (.split 16 midTree533 (.split 17 midTree534 midTree535))))) (.split 13 midTree536 (.split 14 midTree537 (.split 15 midTree538 (.split 16 midTree539 (.split 17 midTree540 (.split 18 midTree541 midTree542))))))) (.split 12 (.split 13 (.split 14 midTree543 (.split 15 midTree544 (.split 16 midTree545 (.split 17 midTree546 midTree547)))) (.split 14 midTree548 (.split 15 midTree549 (.split 16 midTree550 (.split 17 midTree551 (.split 18 midTree552 midTree553)))))) (.split 13 (.split 14 (.split 15 midTree554 (.split 16 midTree555 (.split 17 midTree556 midTree557))) (.split 15 midTree558 (.split 16 midTree559 (.split 17 midTree560 (.split 18 midTree561 midTree562))))) (.split 14 (.split 15 (.split 16 midTree563 (.split 17 midTree564 midTree565)) (.split 16 midTree566 (.split 17 midTree567 (.split 18 midTree568 midTree569)))) (.split 15 (.split 16 (.split 17 midTree570 midTree571) (.split 17 midTree572 (.split 18 midTree573 midTree574))) (.split 16 (.split 17 midTree575 (.split 18 midTree576 midTree577)) (.split 17 (.split 18 midTree578 midTree579) (.split 18 (.split 19 midTree580 midTree581) (.split 19 midTree582 (.split 20 midTree583 (.split 21 midTree584 (.split 22 midTree585 midTree586))))))))))))))))))))))

def initAvailMid : List Class := (List.finRange 32).filter (· != 0)

theorem midRoot_ok : checkTreeMid midExcArray [0] initAvailMid midRoot = true := by
  unfold midRoot initAvailMid
  refine checkTreeMid_split (by decide +kernel) ?_ ?_
  ·
    refine checkTreeMid_split (by decide +kernel) ?_ ?_
    ·
      refine checkTreeMid_split (by decide +kernel) ?_ ?_
      ·
        refine checkTreeMid_split (by decide +kernel) ?_ ?_
        ·
          exact midSub0
        ·
          refine checkTreeMid_split (by decide +kernel) ?_ ?_
          ·
            exact midSub1
          ·
            refine checkTreeMid_split (by decide +kernel) ?_ ?_
            ·
              exact midSub2
            ·
              refine checkTreeMid_split (by decide +kernel) ?_ ?_
              ·
                exact midSub3
              ·
                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                ·
                  exact midSub4
                ·
                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                  ·
                    exact midSub5
                  ·
                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                    ·
                      exact midSub6
                    ·
                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                      ·
                        exact midSub7
                      ·
                        refine checkTreeMid_split (by decide +kernel) ?_ ?_
                        ·
                          exact midSub8
                        ·
                          refine checkTreeMid_split (by decide +kernel) ?_ ?_
                          ·
                            exact midSub9
                          ·
                            refine checkTreeMid_split (by decide +kernel) ?_ ?_
                            ·
                              exact midSub10
                            ·
                              refine checkTreeMid_split (by decide +kernel) ?_ ?_
                              ·
                                exact midSub11
                              ·
                                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                ·
                                  exact midSub12
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact midSub13
                                  ·
                                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact midSub14
                                    ·
                                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                      ·
                                        exact midSub15
                                      ·
                                        refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                        ·
                                          exact midSub16
                                        ·
                                          exact midSub17
      ·
        refine checkTreeMid_split (by decide +kernel) ?_ ?_
        ·
          exact midSub18
        ·
          refine checkTreeMid_split (by decide +kernel) ?_ ?_
          ·
            exact midSub19
          ·
            refine checkTreeMid_split (by decide +kernel) ?_ ?_
            ·
              exact midSub20
            ·
              refine checkTreeMid_split (by decide +kernel) ?_ ?_
              ·
                exact midSub21
              ·
                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                ·
                  exact midSub22
                ·
                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                  ·
                    exact midSub23
                  ·
                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                    ·
                      exact midSub24
                    ·
                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                      ·
                        exact midSub25
                      ·
                        refine checkTreeMid_split (by decide +kernel) ?_ ?_
                        ·
                          exact midSub26
                        ·
                          refine checkTreeMid_split (by decide +kernel) ?_ ?_
                          ·
                            exact midSub27
                          ·
                            refine checkTreeMid_split (by decide +kernel) ?_ ?_
                            ·
                              exact midSub28
                            ·
                              refine checkTreeMid_split (by decide +kernel) ?_ ?_
                              ·
                                exact midSub29
                              ·
                                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                ·
                                  exact midSub30
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact midSub31
                                  ·
                                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact midSub32
                                    ·
                                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                      ·
                                        exact midSub33
                                      ·
                                        refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                        ·
                                          exact midSub34
                                        ·
                                          exact midSub35
    ·
      refine checkTreeMid_split (by decide +kernel) ?_ ?_
      ·
        refine checkTreeMid_split (by decide +kernel) ?_ ?_
        ·
          refine checkTreeMid_split (by decide +kernel) ?_ ?_
          ·
            exact midSub36
          ·
            refine checkTreeMid_split (by decide +kernel) ?_ ?_
            ·
              exact midSub37
            ·
              refine checkTreeMid_split (by decide +kernel) ?_ ?_
              ·
                exact midSub38
              ·
                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                ·
                  exact midSub39
                ·
                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                  ·
                    exact midSub40
                  ·
                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                    ·
                      exact midSub41
                    ·
                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                      ·
                        exact midSub42
                      ·
                        refine checkTreeMid_split (by decide +kernel) ?_ ?_
                        ·
                          exact midSub43
                        ·
                          refine checkTreeMid_split (by decide +kernel) ?_ ?_
                          ·
                            exact midSub44
                          ·
                            refine checkTreeMid_split (by decide +kernel) ?_ ?_
                            ·
                              exact midSub45
                            ·
                              refine checkTreeMid_split (by decide +kernel) ?_ ?_
                              ·
                                exact midSub46
                              ·
                                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                ·
                                  exact midSub47
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact midSub48
                                  ·
                                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact midSub49
                                    ·
                                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                      ·
                                        exact midSub50
                                      ·
                                        exact midSub51
        ·
          refine checkTreeMid_split (by decide +kernel) ?_ ?_
          ·
            exact midSub52
          ·
            refine checkTreeMid_split (by decide +kernel) ?_ ?_
            ·
              exact midSub53
            ·
              refine checkTreeMid_split (by decide +kernel) ?_ ?_
              ·
                exact midSub54
              ·
                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                ·
                  exact midSub55
                ·
                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                  ·
                    exact midSub56
                  ·
                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                    ·
                      exact midSub57
                    ·
                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                      ·
                        exact midSub58
                      ·
                        refine checkTreeMid_split (by decide +kernel) ?_ ?_
                        ·
                          exact midSub59
                        ·
                          refine checkTreeMid_split (by decide +kernel) ?_ ?_
                          ·
                            exact midSub60
                          ·
                            refine checkTreeMid_split (by decide +kernel) ?_ ?_
                            ·
                              exact midSub61
                            ·
                              refine checkTreeMid_split (by decide +kernel) ?_ ?_
                              ·
                                exact midSub62
                              ·
                                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                ·
                                  exact midSub63
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact midSub64
                                  ·
                                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact midSub65
                                    ·
                                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                      ·
                                        exact midSub66
                                      ·
                                        refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                        ·
                                          exact midSub67
                                        ·
                                          refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                          ·
                                            exact midSub68
                                          ·
                                            exact midSub69
      ·
        refine checkTreeMid_split (by decide +kernel) ?_ ?_
        ·
          refine checkTreeMid_split (by decide +kernel) ?_ ?_
          ·
            refine checkTreeMid_split (by decide +kernel) ?_ ?_
            ·
              exact midSub70
            ·
              refine checkTreeMid_split (by decide +kernel) ?_ ?_
              ·
                exact midSub71
              ·
                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                ·
                  exact midSub72
                ·
                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                  ·
                    exact midSub73
                  ·
                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                    ·
                      exact midSub74
                    ·
                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                      ·
                        exact midSub75
                      ·
                        refine checkTreeMid_split (by decide +kernel) ?_ ?_
                        ·
                          exact midSub76
                        ·
                          refine checkTreeMid_split (by decide +kernel) ?_ ?_
                          ·
                            exact midSub77
                          ·
                            refine checkTreeMid_split (by decide +kernel) ?_ ?_
                            ·
                              exact midSub78
                            ·
                              refine checkTreeMid_split (by decide +kernel) ?_ ?_
                              ·
                                exact midSub79
                              ·
                                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                ·
                                  exact midSub80
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact midSub81
                                  ·
                                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact midSub82
                                    ·
                                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                      ·
                                        exact midSub83
                                      ·
                                        exact midSub84
          ·
            refine checkTreeMid_split (by decide +kernel) ?_ ?_
            ·
              exact midSub85
            ·
              refine checkTreeMid_split (by decide +kernel) ?_ ?_
              ·
                exact midSub86
              ·
                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                ·
                  exact midSub87
                ·
                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                  ·
                    exact midSub88
                  ·
                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                    ·
                      exact midSub89
                    ·
                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                      ·
                        exact midSub90
                      ·
                        refine checkTreeMid_split (by decide +kernel) ?_ ?_
                        ·
                          exact midSub91
                        ·
                          refine checkTreeMid_split (by decide +kernel) ?_ ?_
                          ·
                            exact midSub92
                          ·
                            refine checkTreeMid_split (by decide +kernel) ?_ ?_
                            ·
                              exact midSub93
                            ·
                              refine checkTreeMid_split (by decide +kernel) ?_ ?_
                              ·
                                exact midSub94
                              ·
                                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                ·
                                  exact midSub95
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact midSub96
                                  ·
                                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact midSub97
                                    ·
                                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                      ·
                                        exact midSub98
                                      ·
                                        refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                        ·
                                          exact midSub99
                                        ·
                                          exact midSub100
        ·
          refine checkTreeMid_split (by decide +kernel) ?_ ?_
          ·
            refine checkTreeMid_split (by decide +kernel) ?_ ?_
            ·
              refine checkTreeMid_split (by decide +kernel) ?_ ?_
              ·
                exact midSub101
              ·
                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                ·
                  exact midSub102
                ·
                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                  ·
                    exact midSub103
                  ·
                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                    ·
                      exact midSub104
                    ·
                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                      ·
                        exact midSub105
                      ·
                        refine checkTreeMid_split (by decide +kernel) ?_ ?_
                        ·
                          exact midSub106
                        ·
                          refine checkTreeMid_split (by decide +kernel) ?_ ?_
                          ·
                            exact midSub107
                          ·
                            refine checkTreeMid_split (by decide +kernel) ?_ ?_
                            ·
                              exact midSub108
                            ·
                              refine checkTreeMid_split (by decide +kernel) ?_ ?_
                              ·
                                exact midSub109
                              ·
                                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                ·
                                  exact midSub110
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact midSub111
                                  ·
                                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact midSub112
                                    ·
                                      exact midSub113
            ·
              refine checkTreeMid_split (by decide +kernel) ?_ ?_
              ·
                exact midSub114
              ·
                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                ·
                  exact midSub115
                ·
                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                  ·
                    exact midSub116
                  ·
                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                    ·
                      exact midSub117
                    ·
                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                      ·
                        exact midSub118
                      ·
                        refine checkTreeMid_split (by decide +kernel) ?_ ?_
                        ·
                          exact midSub119
                        ·
                          refine checkTreeMid_split (by decide +kernel) ?_ ?_
                          ·
                            exact midSub120
                          ·
                            refine checkTreeMid_split (by decide +kernel) ?_ ?_
                            ·
                              exact midSub121
                            ·
                              refine checkTreeMid_split (by decide +kernel) ?_ ?_
                              ·
                                exact midSub122
                              ·
                                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                ·
                                  exact midSub123
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact midSub124
                                  ·
                                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact midSub125
                                    ·
                                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                      ·
                                        exact midSub126
                                      ·
                                        refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                        ·
                                          exact midSub127
                                        ·
                                          exact midSub128
          ·
            refine checkTreeMid_split (by decide +kernel) ?_ ?_
            ·
              refine checkTreeMid_split (by decide +kernel) ?_ ?_
              ·
                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                ·
                  exact midSub129
                ·
                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                  ·
                    exact midSub130
                  ·
                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                    ·
                      exact midSub131
                    ·
                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                      ·
                        exact midSub132
                      ·
                        refine checkTreeMid_split (by decide +kernel) ?_ ?_
                        ·
                          exact midSub133
                        ·
                          refine checkTreeMid_split (by decide +kernel) ?_ ?_
                          ·
                            exact midSub134
                          ·
                            refine checkTreeMid_split (by decide +kernel) ?_ ?_
                            ·
                              exact midSub135
                            ·
                              refine checkTreeMid_split (by decide +kernel) ?_ ?_
                              ·
                                exact midSub136
                              ·
                                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                ·
                                  exact midSub137
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact midSub138
                                  ·
                                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact midSub139
                                    ·
                                      exact midSub140
              ·
                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                ·
                  exact midSub141
                ·
                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                  ·
                    exact midSub142
                  ·
                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                    ·
                      exact midSub143
                    ·
                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                      ·
                        exact midSub144
                      ·
                        refine checkTreeMid_split (by decide +kernel) ?_ ?_
                        ·
                          exact midSub145
                        ·
                          refine checkTreeMid_split (by decide +kernel) ?_ ?_
                          ·
                            exact midSub146
                          ·
                            refine checkTreeMid_split (by decide +kernel) ?_ ?_
                            ·
                              exact midSub147
                            ·
                              refine checkTreeMid_split (by decide +kernel) ?_ ?_
                              ·
                                exact midSub148
                              ·
                                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                ·
                                  exact midSub149
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact midSub150
                                  ·
                                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact midSub151
                                    ·
                                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                      ·
                                        exact midSub152
                                      ·
                                        refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                        ·
                                          exact midSub153
                                        ·
                                          exact midSub154
            ·
              refine checkTreeMid_split (by decide +kernel) ?_ ?_
              ·
                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                ·
                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                  ·
                    exact midSub155
                  ·
                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                    ·
                      exact midSub156
                    ·
                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                      ·
                        exact midSub157
                      ·
                        refine checkTreeMid_split (by decide +kernel) ?_ ?_
                        ·
                          exact midSub158
                        ·
                          refine checkTreeMid_split (by decide +kernel) ?_ ?_
                          ·
                            exact midSub159
                          ·
                            refine checkTreeMid_split (by decide +kernel) ?_ ?_
                            ·
                              exact midSub160
                            ·
                              refine checkTreeMid_split (by decide +kernel) ?_ ?_
                              ·
                                exact midSub161
                              ·
                                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                ·
                                  exact midSub162
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact midSub163
                                  ·
                                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact midSub164
                                    ·
                                      exact midSub165
                ·
                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                  ·
                    exact midSub166
                  ·
                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                    ·
                      exact midSub167
                    ·
                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                      ·
                        exact midSub168
                      ·
                        refine checkTreeMid_split (by decide +kernel) ?_ ?_
                        ·
                          exact midSub169
                        ·
                          refine checkTreeMid_split (by decide +kernel) ?_ ?_
                          ·
                            exact midSub170
                          ·
                            refine checkTreeMid_split (by decide +kernel) ?_ ?_
                            ·
                              exact midSub171
                            ·
                              refine checkTreeMid_split (by decide +kernel) ?_ ?_
                              ·
                                exact midSub172
                              ·
                                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                ·
                                  exact midSub173
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact midSub174
                                  ·
                                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact midSub175
                                    ·
                                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                      ·
                                        exact midSub176
                                      ·
                                        refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                        ·
                                          exact midSub177
                                        ·
                                          exact midSub178
              ·
                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                ·
                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                  ·
                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                    ·
                      exact midSub179
                    ·
                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                      ·
                        exact midSub180
                      ·
                        refine checkTreeMid_split (by decide +kernel) ?_ ?_
                        ·
                          exact midSub181
                        ·
                          refine checkTreeMid_split (by decide +kernel) ?_ ?_
                          ·
                            exact midSub182
                          ·
                            refine checkTreeMid_split (by decide +kernel) ?_ ?_
                            ·
                              exact midSub183
                            ·
                              refine checkTreeMid_split (by decide +kernel) ?_ ?_
                              ·
                                exact midSub184
                              ·
                                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                ·
                                  exact midSub185
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact midSub186
                                  ·
                                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact midSub187
                                    ·
                                      exact midSub188
                  ·
                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                    ·
                      exact midSub189
                    ·
                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                      ·
                        exact midSub190
                      ·
                        refine checkTreeMid_split (by decide +kernel) ?_ ?_
                        ·
                          exact midSub191
                        ·
                          refine checkTreeMid_split (by decide +kernel) ?_ ?_
                          ·
                            exact midSub192
                          ·
                            refine checkTreeMid_split (by decide +kernel) ?_ ?_
                            ·
                              exact midSub193
                            ·
                              refine checkTreeMid_split (by decide +kernel) ?_ ?_
                              ·
                                exact midSub194
                              ·
                                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                ·
                                  exact midSub195
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact midSub196
                                  ·
                                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact midSub197
                                    ·
                                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                      ·
                                        exact midSub198
                                      ·
                                        exact midSub199
                ·
                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                  ·
                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                    ·
                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                      ·
                        exact midSub200
                      ·
                        refine checkTreeMid_split (by decide +kernel) ?_ ?_
                        ·
                          exact midSub201
                        ·
                          refine checkTreeMid_split (by decide +kernel) ?_ ?_
                          ·
                            exact midSub202
                          ·
                            refine checkTreeMid_split (by decide +kernel) ?_ ?_
                            ·
                              exact midSub203
                            ·
                              refine checkTreeMid_split (by decide +kernel) ?_ ?_
                              ·
                                exact midSub204
                              ·
                                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                ·
                                  exact midSub205
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact midSub206
                                  ·
                                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact midSub207
                                    ·
                                      exact midSub208
                    ·
                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                      ·
                        exact midSub209
                      ·
                        refine checkTreeMid_split (by decide +kernel) ?_ ?_
                        ·
                          exact midSub210
                        ·
                          refine checkTreeMid_split (by decide +kernel) ?_ ?_
                          ·
                            exact midSub211
                          ·
                            refine checkTreeMid_split (by decide +kernel) ?_ ?_
                            ·
                              exact midSub212
                            ·
                              refine checkTreeMid_split (by decide +kernel) ?_ ?_
                              ·
                                exact midSub213
                              ·
                                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                ·
                                  exact midSub214
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact midSub215
                                  ·
                                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact midSub216
                                    ·
                                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                      ·
                                        exact midSub217
                                      ·
                                        exact midSub218
                  ·
                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                    ·
                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                      ·
                        refine checkTreeMid_split (by decide +kernel) ?_ ?_
                        ·
                          exact midSub219
                        ·
                          refine checkTreeMid_split (by decide +kernel) ?_ ?_
                          ·
                            exact midSub220
                          ·
                            refine checkTreeMid_split (by decide +kernel) ?_ ?_
                            ·
                              exact midSub221
                            ·
                              refine checkTreeMid_split (by decide +kernel) ?_ ?_
                              ·
                                exact midSub222
                              ·
                                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                ·
                                  exact midSub223
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact midSub224
                                  ·
                                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact midSub225
                                    ·
                                      exact midSub226
                      ·
                        refine checkTreeMid_split (by decide +kernel) ?_ ?_
                        ·
                          exact midSub227
                        ·
                          refine checkTreeMid_split (by decide +kernel) ?_ ?_
                          ·
                            exact midSub228
                          ·
                            refine checkTreeMid_split (by decide +kernel) ?_ ?_
                            ·
                              exact midSub229
                            ·
                              refine checkTreeMid_split (by decide +kernel) ?_ ?_
                              ·
                                exact midSub230
                              ·
                                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                ·
                                  exact midSub231
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact midSub232
                                  ·
                                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact midSub233
                                    ·
                                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                      ·
                                        exact midSub234
                                      ·
                                        exact midSub235
                    ·
                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                      ·
                        refine checkTreeMid_split (by decide +kernel) ?_ ?_
                        ·
                          refine checkTreeMid_split (by decide +kernel) ?_ ?_
                          ·
                            exact midSub236
                          ·
                            refine checkTreeMid_split (by decide +kernel) ?_ ?_
                            ·
                              exact midSub237
                            ·
                              refine checkTreeMid_split (by decide +kernel) ?_ ?_
                              ·
                                exact midSub238
                              ·
                                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                ·
                                  exact midSub239
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact midSub240
                                  ·
                                    exact midSub241
                        ·
                          refine checkTreeMid_split (by decide +kernel) ?_ ?_
                          ·
                            exact midSub242
                          ·
                            refine checkTreeMid_split (by decide +kernel) ?_ ?_
                            ·
                              exact midSub243
                            ·
                              refine checkTreeMid_split (by decide +kernel) ?_ ?_
                              ·
                                exact midSub244
                              ·
                                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                ·
                                  exact midSub245
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact midSub246
                                  ·
                                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact midSub247
                                    ·
                                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                      ·
                                        exact midSub248
                                      ·
                                        exact midSub249
                      ·
                        refine checkTreeMid_split (by decide +kernel) ?_ ?_
                        ·
                          refine checkTreeMid_split (by decide +kernel) ?_ ?_
                          ·
                            refine checkTreeMid_split (by decide +kernel) ?_ ?_
                            ·
                              exact midSub250
                            ·
                              refine checkTreeMid_split (by decide +kernel) ?_ ?_
                              ·
                                exact midSub251
                              ·
                                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                ·
                                  exact midSub252
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact midSub253
                                  ·
                                    exact midSub254
                          ·
                            refine checkTreeMid_split (by decide +kernel) ?_ ?_
                            ·
                              exact midSub255
                            ·
                              refine checkTreeMid_split (by decide +kernel) ?_ ?_
                              ·
                                exact midSub256
                              ·
                                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                ·
                                  exact midSub257
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact midSub258
                                  ·
                                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact midSub259
                                    ·
                                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                      ·
                                        exact midSub260
                                      ·
                                        exact midSub261
                        ·
                          refine checkTreeMid_split (by decide +kernel) ?_ ?_
                          ·
                            refine checkTreeMid_split (by decide +kernel) ?_ ?_
                            ·
                              refine checkTreeMid_split (by decide +kernel) ?_ ?_
                              ·
                                exact midSub262
                              ·
                                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                ·
                                  exact midSub263
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact midSub264
                                  ·
                                    exact midSub265
                            ·
                              refine checkTreeMid_split (by decide +kernel) ?_ ?_
                              ·
                                exact midSub266
                              ·
                                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                ·
                                  exact midSub267
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact midSub268
                                  ·
                                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact midSub269
                                    ·
                                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                      ·
                                        exact midSub270
                                      ·
                                        exact midSub271
                          ·
                            refine checkTreeMid_split (by decide +kernel) ?_ ?_
                            ·
                              refine checkTreeMid_split (by decide +kernel) ?_ ?_
                              ·
                                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                ·
                                  exact midSub272
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact midSub273
                                  ·
                                    exact midSub274
                              ·
                                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                ·
                                  exact midSub275
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact midSub276
                                  ·
                                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact midSub277
                                    ·
                                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                      ·
                                        exact midSub278
                                      ·
                                        exact midSub279
                            ·
                              refine checkTreeMid_split (by decide +kernel) ?_ ?_
                              ·
                                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact midSub280
                                  ·
                                    exact midSub281
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact midSub282
                                  ·
                                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact midSub283
                                    ·
                                      exact midSub284
                              ·
                                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact midSub285
                                  ·
                                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact midSub286
                                    ·
                                      exact midSub287
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact midSub288
                                    ·
                                      exact midSub289
                                  ·
                                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                    ·
                                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                      ·
                                        exact midSub290
                                      ·
                                        exact midSub291
                                    ·
                                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                      ·
                                        exact midSub292
                                      ·
                                        refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                        ·
                                          exact midSub293
                                        ·
                                          refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                          ·
                                            exact midSub294
                                          ·
                                            refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                            ·
                                              exact midSub295
                                            ·
                                              refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                              ·
                                                exact midSub296
                                              ·
                                                exact midSub297
  ·
    refine checkTreeMid_split (by decide +kernel) ?_ ?_
    ·
      refine checkTreeMid_split (by decide +kernel) ?_ ?_
      ·
        refine checkTreeMid_split (by decide +kernel) ?_ ?_
        ·
          exact midSub298
        ·
          refine checkTreeMid_split (by decide +kernel) ?_ ?_
          ·
            exact midSub299
          ·
            refine checkTreeMid_split (by decide +kernel) ?_ ?_
            ·
              exact midSub300
            ·
              refine checkTreeMid_split (by decide +kernel) ?_ ?_
              ·
                exact midSub301
              ·
                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                ·
                  exact midSub302
                ·
                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                  ·
                    exact midSub303
                  ·
                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                    ·
                      exact midSub304
                    ·
                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                      ·
                        exact midSub305
                      ·
                        refine checkTreeMid_split (by decide +kernel) ?_ ?_
                        ·
                          exact midSub306
                        ·
                          refine checkTreeMid_split (by decide +kernel) ?_ ?_
                          ·
                            exact midSub307
                          ·
                            refine checkTreeMid_split (by decide +kernel) ?_ ?_
                            ·
                              exact midSub308
                            ·
                              refine checkTreeMid_split (by decide +kernel) ?_ ?_
                              ·
                                exact midSub309
                              ·
                                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                ·
                                  exact midSub310
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact midSub311
                                  ·
                                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact midSub312
                                    ·
                                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                      ·
                                        exact midSub313
                                      ·
                                        refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                        ·
                                          exact midSub314
                                        ·
                                          exact midSub315
      ·
        refine checkTreeMid_split (by decide +kernel) ?_ ?_
        ·
          exact midSub316
        ·
          refine checkTreeMid_split (by decide +kernel) ?_ ?_
          ·
            exact midSub317
          ·
            refine checkTreeMid_split (by decide +kernel) ?_ ?_
            ·
              exact midSub318
            ·
              refine checkTreeMid_split (by decide +kernel) ?_ ?_
              ·
                exact midSub319
              ·
                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                ·
                  exact midSub320
                ·
                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                  ·
                    exact midSub321
                  ·
                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                    ·
                      exact midSub322
                    ·
                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                      ·
                        exact midSub323
                      ·
                        refine checkTreeMid_split (by decide +kernel) ?_ ?_
                        ·
                          exact midSub324
                        ·
                          refine checkTreeMid_split (by decide +kernel) ?_ ?_
                          ·
                            exact midSub325
                          ·
                            refine checkTreeMid_split (by decide +kernel) ?_ ?_
                            ·
                              exact midSub326
                            ·
                              refine checkTreeMid_split (by decide +kernel) ?_ ?_
                              ·
                                exact midSub327
                              ·
                                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                ·
                                  exact midSub328
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact midSub329
                                  ·
                                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact midSub330
                                    ·
                                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                      ·
                                        exact midSub331
                                      ·
                                        exact midSub332
    ·
      refine checkTreeMid_split (by decide +kernel) ?_ ?_
      ·
        refine checkTreeMid_split (by decide +kernel) ?_ ?_
        ·
          refine checkTreeMid_split (by decide +kernel) ?_ ?_
          ·
            exact midSub333
          ·
            refine checkTreeMid_split (by decide +kernel) ?_ ?_
            ·
              exact midSub334
            ·
              refine checkTreeMid_split (by decide +kernel) ?_ ?_
              ·
                exact midSub335
              ·
                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                ·
                  exact midSub336
                ·
                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                  ·
                    exact midSub337
                  ·
                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                    ·
                      exact midSub338
                    ·
                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                      ·
                        exact midSub339
                      ·
                        refine checkTreeMid_split (by decide +kernel) ?_ ?_
                        ·
                          exact midSub340
                        ·
                          refine checkTreeMid_split (by decide +kernel) ?_ ?_
                          ·
                            exact midSub341
                          ·
                            refine checkTreeMid_split (by decide +kernel) ?_ ?_
                            ·
                              exact midSub342
                            ·
                              refine checkTreeMid_split (by decide +kernel) ?_ ?_
                              ·
                                exact midSub343
                              ·
                                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                ·
                                  exact midSub344
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact midSub345
                                  ·
                                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact midSub346
                                    ·
                                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                      ·
                                        exact midSub347
                                      ·
                                        exact midSub348
        ·
          refine checkTreeMid_split (by decide +kernel) ?_ ?_
          ·
            exact midSub349
          ·
            refine checkTreeMid_split (by decide +kernel) ?_ ?_
            ·
              exact midSub350
            ·
              refine checkTreeMid_split (by decide +kernel) ?_ ?_
              ·
                exact midSub351
              ·
                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                ·
                  exact midSub352
                ·
                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                  ·
                    exact midSub353
                  ·
                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                    ·
                      exact midSub354
                    ·
                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                      ·
                        exact midSub355
                      ·
                        refine checkTreeMid_split (by decide +kernel) ?_ ?_
                        ·
                          exact midSub356
                        ·
                          refine checkTreeMid_split (by decide +kernel) ?_ ?_
                          ·
                            exact midSub357
                          ·
                            refine checkTreeMid_split (by decide +kernel) ?_ ?_
                            ·
                              exact midSub358
                            ·
                              refine checkTreeMid_split (by decide +kernel) ?_ ?_
                              ·
                                exact midSub359
                              ·
                                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                ·
                                  exact midSub360
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact midSub361
                                  ·
                                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact midSub362
                                    ·
                                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                      ·
                                        exact midSub363
                                      ·
                                        refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                        ·
                                          exact midSub364
                                        ·
                                          refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                          ·
                                            exact midSub365
                                          ·
                                            exact midSub366
      ·
        refine checkTreeMid_split (by decide +kernel) ?_ ?_
        ·
          refine checkTreeMid_split (by decide +kernel) ?_ ?_
          ·
            refine checkTreeMid_split (by decide +kernel) ?_ ?_
            ·
              exact midSub367
            ·
              refine checkTreeMid_split (by decide +kernel) ?_ ?_
              ·
                exact midSub368
              ·
                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                ·
                  exact midSub369
                ·
                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                  ·
                    exact midSub370
                  ·
                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                    ·
                      exact midSub371
                    ·
                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                      ·
                        exact midSub372
                      ·
                        refine checkTreeMid_split (by decide +kernel) ?_ ?_
                        ·
                          exact midSub373
                        ·
                          refine checkTreeMid_split (by decide +kernel) ?_ ?_
                          ·
                            exact midSub374
                          ·
                            refine checkTreeMid_split (by decide +kernel) ?_ ?_
                            ·
                              exact midSub375
                            ·
                              refine checkTreeMid_split (by decide +kernel) ?_ ?_
                              ·
                                exact midSub376
                              ·
                                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                ·
                                  exact midSub377
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact midSub378
                                  ·
                                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact midSub379
                                    ·
                                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                      ·
                                        exact midSub380
                                      ·
                                        exact midSub381
          ·
            refine checkTreeMid_split (by decide +kernel) ?_ ?_
            ·
              exact midSub382
            ·
              refine checkTreeMid_split (by decide +kernel) ?_ ?_
              ·
                exact midSub383
              ·
                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                ·
                  exact midSub384
                ·
                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                  ·
                    exact midSub385
                  ·
                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                    ·
                      exact midSub386
                    ·
                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                      ·
                        exact midSub387
                      ·
                        refine checkTreeMid_split (by decide +kernel) ?_ ?_
                        ·
                          exact midSub388
                        ·
                          refine checkTreeMid_split (by decide +kernel) ?_ ?_
                          ·
                            exact midSub389
                          ·
                            refine checkTreeMid_split (by decide +kernel) ?_ ?_
                            ·
                              exact midSub390
                            ·
                              refine checkTreeMid_split (by decide +kernel) ?_ ?_
                              ·
                                exact midSub391
                              ·
                                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                ·
                                  exact midSub392
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact midSub393
                                  ·
                                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact midSub394
                                    ·
                                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                      ·
                                        exact midSub395
                                      ·
                                        refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                        ·
                                          exact midSub396
                                        ·
                                          exact midSub397
        ·
          refine checkTreeMid_split (by decide +kernel) ?_ ?_
          ·
            refine checkTreeMid_split (by decide +kernel) ?_ ?_
            ·
              refine checkTreeMid_split (by decide +kernel) ?_ ?_
              ·
                exact midSub398
              ·
                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                ·
                  exact midSub399
                ·
                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                  ·
                    exact midSub400
                  ·
                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                    ·
                      exact midSub401
                    ·
                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                      ·
                        exact midSub402
                      ·
                        refine checkTreeMid_split (by decide +kernel) ?_ ?_
                        ·
                          exact midSub403
                        ·
                          refine checkTreeMid_split (by decide +kernel) ?_ ?_
                          ·
                            exact midSub404
                          ·
                            refine checkTreeMid_split (by decide +kernel) ?_ ?_
                            ·
                              exact midSub405
                            ·
                              refine checkTreeMid_split (by decide +kernel) ?_ ?_
                              ·
                                exact midSub406
                              ·
                                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                ·
                                  exact midSub407
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact midSub408
                                  ·
                                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact midSub409
                                    ·
                                      exact midSub410
            ·
              refine checkTreeMid_split (by decide +kernel) ?_ ?_
              ·
                exact midSub411
              ·
                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                ·
                  exact midSub412
                ·
                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                  ·
                    exact midSub413
                  ·
                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                    ·
                      exact midSub414
                    ·
                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                      ·
                        exact midSub415
                      ·
                        refine checkTreeMid_split (by decide +kernel) ?_ ?_
                        ·
                          exact midSub416
                        ·
                          refine checkTreeMid_split (by decide +kernel) ?_ ?_
                          ·
                            exact midSub417
                          ·
                            refine checkTreeMid_split (by decide +kernel) ?_ ?_
                            ·
                              exact midSub418
                            ·
                              refine checkTreeMid_split (by decide +kernel) ?_ ?_
                              ·
                                exact midSub419
                              ·
                                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                ·
                                  exact midSub420
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact midSub421
                                  ·
                                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact midSub422
                                    ·
                                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                      ·
                                        exact midSub423
                                      ·
                                        refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                        ·
                                          exact midSub424
                                        ·
                                          exact midSub425
          ·
            refine checkTreeMid_split (by decide +kernel) ?_ ?_
            ·
              refine checkTreeMid_split (by decide +kernel) ?_ ?_
              ·
                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                ·
                  exact midSub426
                ·
                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                  ·
                    exact midSub427
                  ·
                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                    ·
                      exact midSub428
                    ·
                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                      ·
                        exact midSub429
                      ·
                        refine checkTreeMid_split (by decide +kernel) ?_ ?_
                        ·
                          exact midSub430
                        ·
                          refine checkTreeMid_split (by decide +kernel) ?_ ?_
                          ·
                            exact midSub431
                          ·
                            refine checkTreeMid_split (by decide +kernel) ?_ ?_
                            ·
                              exact midSub432
                            ·
                              refine checkTreeMid_split (by decide +kernel) ?_ ?_
                              ·
                                exact midSub433
                              ·
                                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                ·
                                  exact midSub434
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact midSub435
                                  ·
                                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact midSub436
                                    ·
                                      exact midSub437
              ·
                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                ·
                  exact midSub438
                ·
                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                  ·
                    exact midSub439
                  ·
                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                    ·
                      exact midSub440
                    ·
                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                      ·
                        exact midSub441
                      ·
                        refine checkTreeMid_split (by decide +kernel) ?_ ?_
                        ·
                          exact midSub442
                        ·
                          refine checkTreeMid_split (by decide +kernel) ?_ ?_
                          ·
                            exact midSub443
                          ·
                            refine checkTreeMid_split (by decide +kernel) ?_ ?_
                            ·
                              exact midSub444
                            ·
                              refine checkTreeMid_split (by decide +kernel) ?_ ?_
                              ·
                                exact midSub445
                              ·
                                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                ·
                                  exact midSub446
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact midSub447
                                  ·
                                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact midSub448
                                    ·
                                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                      ·
                                        exact midSub449
                                      ·
                                        exact midSub450
            ·
              refine checkTreeMid_split (by decide +kernel) ?_ ?_
              ·
                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                ·
                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                  ·
                    exact midSub451
                  ·
                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                    ·
                      exact midSub452
                    ·
                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                      ·
                        exact midSub453
                      ·
                        refine checkTreeMid_split (by decide +kernel) ?_ ?_
                        ·
                          exact midSub454
                        ·
                          refine checkTreeMid_split (by decide +kernel) ?_ ?_
                          ·
                            exact midSub455
                          ·
                            refine checkTreeMid_split (by decide +kernel) ?_ ?_
                            ·
                              exact midSub456
                            ·
                              refine checkTreeMid_split (by decide +kernel) ?_ ?_
                              ·
                                exact midSub457
                              ·
                                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                ·
                                  exact midSub458
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact midSub459
                                  ·
                                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact midSub460
                                    ·
                                      exact midSub461
                ·
                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                  ·
                    exact midSub462
                  ·
                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                    ·
                      exact midSub463
                    ·
                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                      ·
                        exact midSub464
                      ·
                        refine checkTreeMid_split (by decide +kernel) ?_ ?_
                        ·
                          exact midSub465
                        ·
                          refine checkTreeMid_split (by decide +kernel) ?_ ?_
                          ·
                            exact midSub466
                          ·
                            refine checkTreeMid_split (by decide +kernel) ?_ ?_
                            ·
                              exact midSub467
                            ·
                              refine checkTreeMid_split (by decide +kernel) ?_ ?_
                              ·
                                exact midSub468
                              ·
                                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                ·
                                  exact midSub469
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact midSub470
                                  ·
                                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact midSub471
                                    ·
                                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                      ·
                                        exact midSub472
                                      ·
                                        exact midSub473
              ·
                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                ·
                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                  ·
                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                    ·
                      exact midSub474
                    ·
                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                      ·
                        exact midSub475
                      ·
                        refine checkTreeMid_split (by decide +kernel) ?_ ?_
                        ·
                          exact midSub476
                        ·
                          refine checkTreeMid_split (by decide +kernel) ?_ ?_
                          ·
                            exact midSub477
                          ·
                            refine checkTreeMid_split (by decide +kernel) ?_ ?_
                            ·
                              exact midSub478
                            ·
                              refine checkTreeMid_split (by decide +kernel) ?_ ?_
                              ·
                                exact midSub479
                              ·
                                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                ·
                                  exact midSub480
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact midSub481
                                  ·
                                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact midSub482
                                    ·
                                      exact midSub483
                  ·
                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                    ·
                      exact midSub484
                    ·
                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                      ·
                        exact midSub485
                      ·
                        refine checkTreeMid_split (by decide +kernel) ?_ ?_
                        ·
                          exact midSub486
                        ·
                          refine checkTreeMid_split (by decide +kernel) ?_ ?_
                          ·
                            exact midSub487
                          ·
                            refine checkTreeMid_split (by decide +kernel) ?_ ?_
                            ·
                              exact midSub488
                            ·
                              refine checkTreeMid_split (by decide +kernel) ?_ ?_
                              ·
                                exact midSub489
                              ·
                                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                ·
                                  exact midSub490
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact midSub491
                                  ·
                                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact midSub492
                                    ·
                                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                      ·
                                        exact midSub493
                                      ·
                                        exact midSub494
                ·
                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                  ·
                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                    ·
                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                      ·
                        exact midSub495
                      ·
                        refine checkTreeMid_split (by decide +kernel) ?_ ?_
                        ·
                          exact midSub496
                        ·
                          refine checkTreeMid_split (by decide +kernel) ?_ ?_
                          ·
                            exact midSub497
                          ·
                            refine checkTreeMid_split (by decide +kernel) ?_ ?_
                            ·
                              exact midSub498
                            ·
                              refine checkTreeMid_split (by decide +kernel) ?_ ?_
                              ·
                                exact midSub499
                              ·
                                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                ·
                                  exact midSub500
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact midSub501
                                  ·
                                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact midSub502
                                    ·
                                      exact midSub503
                    ·
                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                      ·
                        exact midSub504
                      ·
                        refine checkTreeMid_split (by decide +kernel) ?_ ?_
                        ·
                          exact midSub505
                        ·
                          refine checkTreeMid_split (by decide +kernel) ?_ ?_
                          ·
                            exact midSub506
                          ·
                            refine checkTreeMid_split (by decide +kernel) ?_ ?_
                            ·
                              exact midSub507
                            ·
                              refine checkTreeMid_split (by decide +kernel) ?_ ?_
                              ·
                                exact midSub508
                              ·
                                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                ·
                                  exact midSub509
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact midSub510
                                  ·
                                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact midSub511
                                    ·
                                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                      ·
                                        exact midSub512
                                      ·
                                        exact midSub513
                  ·
                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                    ·
                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                      ·
                        refine checkTreeMid_split (by decide +kernel) ?_ ?_
                        ·
                          exact midSub514
                        ·
                          refine checkTreeMid_split (by decide +kernel) ?_ ?_
                          ·
                            exact midSub515
                          ·
                            refine checkTreeMid_split (by decide +kernel) ?_ ?_
                            ·
                              exact midSub516
                            ·
                              refine checkTreeMid_split (by decide +kernel) ?_ ?_
                              ·
                                exact midSub517
                              ·
                                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                ·
                                  exact midSub518
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact midSub519
                                  ·
                                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact midSub520
                                    ·
                                      exact midSub521
                      ·
                        refine checkTreeMid_split (by decide +kernel) ?_ ?_
                        ·
                          exact midSub522
                        ·
                          refine checkTreeMid_split (by decide +kernel) ?_ ?_
                          ·
                            exact midSub523
                          ·
                            refine checkTreeMid_split (by decide +kernel) ?_ ?_
                            ·
                              exact midSub524
                            ·
                              refine checkTreeMid_split (by decide +kernel) ?_ ?_
                              ·
                                exact midSub525
                              ·
                                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                ·
                                  exact midSub526
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact midSub527
                                  ·
                                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact midSub528
                                    ·
                                      exact midSub529
                    ·
                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                      ·
                        refine checkTreeMid_split (by decide +kernel) ?_ ?_
                        ·
                          refine checkTreeMid_split (by decide +kernel) ?_ ?_
                          ·
                            exact midSub530
                          ·
                            refine checkTreeMid_split (by decide +kernel) ?_ ?_
                            ·
                              exact midSub531
                            ·
                              refine checkTreeMid_split (by decide +kernel) ?_ ?_
                              ·
                                exact midSub532
                              ·
                                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                ·
                                  exact midSub533
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact midSub534
                                  ·
                                    exact midSub535
                        ·
                          refine checkTreeMid_split (by decide +kernel) ?_ ?_
                          ·
                            exact midSub536
                          ·
                            refine checkTreeMid_split (by decide +kernel) ?_ ?_
                            ·
                              exact midSub537
                            ·
                              refine checkTreeMid_split (by decide +kernel) ?_ ?_
                              ·
                                exact midSub538
                              ·
                                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                ·
                                  exact midSub539
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact midSub540
                                  ·
                                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact midSub541
                                    ·
                                      exact midSub542
                      ·
                        refine checkTreeMid_split (by decide +kernel) ?_ ?_
                        ·
                          refine checkTreeMid_split (by decide +kernel) ?_ ?_
                          ·
                            refine checkTreeMid_split (by decide +kernel) ?_ ?_
                            ·
                              exact midSub543
                            ·
                              refine checkTreeMid_split (by decide +kernel) ?_ ?_
                              ·
                                exact midSub544
                              ·
                                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                ·
                                  exact midSub545
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact midSub546
                                  ·
                                    exact midSub547
                          ·
                            refine checkTreeMid_split (by decide +kernel) ?_ ?_
                            ·
                              exact midSub548
                            ·
                              refine checkTreeMid_split (by decide +kernel) ?_ ?_
                              ·
                                exact midSub549
                              ·
                                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                ·
                                  exact midSub550
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact midSub551
                                  ·
                                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact midSub552
                                    ·
                                      exact midSub553
                        ·
                          refine checkTreeMid_split (by decide +kernel) ?_ ?_
                          ·
                            refine checkTreeMid_split (by decide +kernel) ?_ ?_
                            ·
                              refine checkTreeMid_split (by decide +kernel) ?_ ?_
                              ·
                                exact midSub554
                              ·
                                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                ·
                                  exact midSub555
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact midSub556
                                  ·
                                    exact midSub557
                            ·
                              refine checkTreeMid_split (by decide +kernel) ?_ ?_
                              ·
                                exact midSub558
                              ·
                                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                ·
                                  exact midSub559
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact midSub560
                                  ·
                                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact midSub561
                                    ·
                                      exact midSub562
                          ·
                            refine checkTreeMid_split (by decide +kernel) ?_ ?_
                            ·
                              refine checkTreeMid_split (by decide +kernel) ?_ ?_
                              ·
                                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                ·
                                  exact midSub563
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact midSub564
                                  ·
                                    exact midSub565
                              ·
                                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                ·
                                  exact midSub566
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact midSub567
                                  ·
                                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact midSub568
                                    ·
                                      exact midSub569
                            ·
                              refine checkTreeMid_split (by decide +kernel) ?_ ?_
                              ·
                                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact midSub570
                                  ·
                                    exact midSub571
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact midSub572
                                  ·
                                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact midSub573
                                    ·
                                      exact midSub574
                              ·
                                refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact midSub575
                                  ·
                                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact midSub576
                                    ·
                                      exact midSub577
                                ·
                                  refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                  ·
                                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact midSub578
                                    ·
                                      exact midSub579
                                  ·
                                    refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                    ·
                                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                      ·
                                        exact midSub580
                                      ·
                                        exact midSub581
                                    ·
                                      refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                      ·
                                        exact midSub582
                                      ·
                                        refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                        ·
                                          exact midSub583
                                        ·
                                          refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                          ·
                                            exact midSub584
                                          ·
                                            refine checkTreeMid_split (by decide +kernel) ?_ ?_
                                            ·
                                              exact midSub585
                                            ·
                                              exact midSub586

theorem H17_mid (A : Finset ℕ) (hc : A.card = 17)
    (odd : ∀ a ∈ A, 0 < a ∧ a % 2 = 1)
    (hlo : 5 ≤ (support A 1).card) (hhi : (support A 1).card ≤ 8) : Goal A := by
  by_contra no
  obtain ⟨u, h⟩ := necessary A hc odd no
  have hsz : (support A u).card = (support A 1).card := support_card A u h.unit
  have adm := toAdmissible h
  have hocc_card : (occupied (multiplicity A u)).card = (support A u).card := by
    rw [← occupied_image h, card_image_of_injective _ rep_injective]
  exact no (checkTreeMid_sound midExcArray midExcArray_sound midRoot [0] initAvailMid
    midRoot_ok (by decide +kernel) (by decide +kernel)
    (by intro i hi; simp only [List.mem_singleton] at hi; subst hi; simp [initAvailMid])
    A u h (by omega) (by omega)
    (by intro i hi; simp only [List.mem_singleton] at hi; subst hi; exact mem_filter.mpr ⟨mem_univ _, adm.anchor⟩)
    (by
      intro i _
      by_cases e : i = 0
      · exact Or.inl (by simp [e])
      · exact Or.inr (by simp [initAvailMid, e])))

#print axioms H17_mid
end H17Proof
