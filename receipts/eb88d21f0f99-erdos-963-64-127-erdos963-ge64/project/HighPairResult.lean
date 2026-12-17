import HighPairBlock0
import HighPairBlock1
import HighPairBlock2
import HighPairBlock3
import HighPairBlock4
import HighPairBlock5
import HighPairBlock6
import HighPairBlock7
import HighPairBlock8
import HighPairBlock9
import HighPairBlock10
import HighPairBlock11
import HighPairBlock12
import HighPairBlock13
import HighPairBlock14
import HighPairBlock15
import NineResult
open Finset
namespace H17Proof
set_option maxHeartbeats 0
set_option maxRecDepth 65536

lemma checkTreePair_split {excs : Array (List Class)} {fixed avail : List Class} {v : Class} {y n : TreePair}
    (hv : avail.contains v = true)
    (hy : checkTreePair excs (v :: fixed) (avail.erase v) y = true)
    (hn : checkTreePair excs fixed (avail.erase v) n = true) :
    checkTreePair excs fixed avail (.split v y n) = true := by
  unfold checkTreePair; rw [hv, hy, hn]; rfl

def highPairRoot : TreePair := (.split 1 (.split 31 (.split 15 highPairTree0 (.split 16 highPairTree1 (.split 17 highPairTree2 (.split 14 highPairTree3 (.split 13 highPairTree4 (.split 18 highPairTree5 (.split 12 highPairTree6 (.split 19 highPairTree7 (.split 11 highPairTree8 (.split 20 highPairTree9 (.split 10 highPairTree10 (.split 21 highPairTree11 (.split 9 highPairTree12 (.split 22 highPairTree13 (.split 8 highPairTree14 (.split 23 highPairTree15 highPairTree16)))))))))))))))) (.split 3 (.split 30 highPairTree17 (.split 29 highPairTree18 (.split 28 highPairTree19 (.split 27 highPairTree20 (.split 26 highPairTree21 (.split 25 highPairTree22 (.split 24 highPairTree23 (.split 23 highPairTree24 (.split 22 highPairTree25 (.split 21 highPairTree26 (.split 20 highPairTree27 (.split 19 highPairTree28 (.split 18 highPairTree29 (.split 17 highPairTree30 (.split 16 highPairTree31 (.split 15 highPairTree32 (.split 14 highPairTree33 (.split 13 highPairTree34 highPairTree35)))))))))))))))))) (.split 30 (.split 4 highPairTree36 (.split 16 highPairTree37 (.split 15 highPairTree38 (.split 14 highPairTree39 (.split 17 highPairTree40 (.split 13 highPairTree41 (.split 18 highPairTree42 (.split 12 highPairTree43 (.split 19 highPairTree44 (.split 11 highPairTree45 (.split 20 highPairTree46 highPairTree47))))))))))) (.split 4 (.split 29 highPairTree48 (.split 28 highPairTree49 (.split 27 highPairTree50 (.split 26 highPairTree51 (.split 25 highPairTree52 (.split 24 highPairTree53 (.split 23 highPairTree54 (.split 22 highPairTree55 (.split 21 highPairTree56 (.split 20 highPairTree57 (.split 19 highPairTree58 (.split 18 highPairTree59 (.split 17 highPairTree60 (.split 16 highPairTree61 highPairTree62)))))))))))))) (.split 29 (.split 5 highPairTree63 (.split 6 highPairTree64 (.split 26 highPairTree65 (.split 25 highPairTree66 (.split 24 highPairTree67 (.split 7 highPairTree68 (.split 23 highPairTree69 (.split 8 highPairTree70 (.split 22 highPairTree71 (.split 9 highPairTree72 highPairTree73)))))))))) (.split 10 (.split 21 highPairTree74 (.split 20 highPairTree75 (.split 22 highPairTree76 (.split 19 highPairTree77 (.split 7 highPairTree78 (.split 6 highPairTree79 (.split 5 highPairTree80 (.split 18 highPairTree81 (.split 17 highPairTree82 (.split 13 highPairTree83 highPairTree84)))))))))) (.split 11 (.split 22 highPairTree85 (.split 23 highPairTree86 (.split 24 highPairTree87 (.split 21 highPairTree88 (.split 25 highPairTree89 (.split 26 highPairTree90 highPairTree91)))))) (.split 12 (.split 25 highPairTree92 (.split 24 highPairTree93 (.split 26 highPairTree94 highPairTree95))) (.split 13 (.split 25 highPairTree96 (.split 17 highPairTree97 (.split 16 highPairTree98 (.split 18 highPairTree99 highPairTree100)))) (.split 9 (.split 5 highPairTree101 (.split 22 highPairTree102 highPairTree103)) (.split 28 highPairTree104 (.split 8 highPairTree105 (.split 14 highPairTree106 (.split 27 highPairTree107 (.split 15 highPairTree108 (.split 7 highPairTree109 (.split 26 highPairTree110 (.split 6 highPairTree111 highPairTree112)))))))))))))))))) (.split 4 (.split 2 (.split 31 highPairTree113 (.split 30 highPairTree114 (.split 29 highPairTree115 (.split 28 highPairTree116 (.split 27 highPairTree117 (.split 26 highPairTree118 (.split 25 highPairTree119 (.split 24 highPairTree120 (.split 23 highPairTree121 (.split 22 highPairTree122 (.split 21 highPairTree123 (.split 20 highPairTree124 (.split 19 highPairTree125 (.split 18 highPairTree126 (.split 17 highPairTree127 (.split 16 highPairTree128 (.split 15 highPairTree129 highPairTree130))))))))))))))))) (.split 31 (.split 29 highPairTree131 (.split 6 highPairTree132 (.split 25 highPairTree133 (.split 24 highPairTree134 (.split 7 highPairTree135 (.split 8 highPairTree136 (.split 23 highPairTree137 (.split 9 highPairTree138 (.split 22 highPairTree139 (.split 18 highPairTree140 (.split 13 highPairTree141 (.split 19 highPairTree142 (.split 12 highPairTree143 (.split 28 highPairTree144 highPairTree145)))))))))))))) (.split 9 (.split 7 highPairTree146 (.split 6 highPairTree147 (.split 27 highPairTree148 (.split 22 highPairTree149 (.split 18 highPairTree150 (.split 17 highPairTree151 (.split 12 highPairTree152 (.split 23 highPairTree153 (.split 11 highPairTree154 (.split 26 highPairTree155 (.split 16 highPairTree156 (.split 21 highPairTree157 (.split 8 highPairTree158 (.split 13 highPairTree159 (.split 3 highPairTree160 highPairTree161))))))))))))))) (.split 8 (.split 6 highPairTree162 (.split 10 highPairTree163 (.split 11 highPairTree164 (.split 27 highPairTree165 (.split 14 highPairTree166 (.split 23 highPairTree167 (.split 15 highPairTree168 (.split 19 highPairTree169 (.split 18 highPairTree170 (.split 22 highPairTree171 (.split 17 highPairTree172 (.split 26 highPairTree173 highPairTree174)))))))))))) (.split 10 (.split 7 highPairTree175 (.split 21 highPairTree176 (.split 26 highPairTree177 (.split 20 highPairTree178 (.split 16 highPairTree179 (.split 12 highPairTree180 (.split 27 highPairTree181 (.split 17 highPairTree182 (.split 22 highPairTree183 (.split 13 highPairTree184 (.split 6 highPairTree185 highPairTree186))))))))))) (.split 27 (.split 13 highPairTree187 (.split 18 highPairTree188 (.split 30 highPairTree189 (.split 29 highPairTree190 (.split 14 highPairTree191 (.split 17 highPairTree192 (.split 12 highPairTree193 (.split 19 highPairTree194 (.split 21 highPairTree195 highPairTree196))))))))) (.split 26 (.split 28 highPairTree197 (.split 29 highPairTree198 (.split 11 highPairTree199 (.split 15 highPairTree200 (.split 6 highPairTree201 (.split 16 highPairTree202 (.split 20 highPairTree203 (.split 7 highPairTree204 highPairTree205)))))))) (.split 14 (.split 22 highPairTree206 (.split 7 highPairTree207 (.split 17 highPairTree208 (.split 12 highPairTree209 (.split 6 highPairTree210 (.split 11 highPairTree211 (.split 16 highPairTree212 (.split 21 highPairTree213 highPairTree214)))))))) (.split 19 (.split 29 highPairTree215 (.split 25 highPairTree216 (.split 22 highPairTree217 (.split 21 highPairTree218 (.split 28 highPairTree219 (.split 30 highPairTree220 highPairTree221)))))) (.split 20 (.split 22 highPairTree222 (.split 23 highPairTree223 (.split 6 highPairTree224 (.split 11 highPairTree225 (.split 7 highPairTree226 highPairTree227))))) (.split 15 (.split 24 highPairTree228 highPairTree229) (.split 13 (.split 6 highPairTree230 (.split 23 highPairTree231 highPairTree232)) (.split 25 highPairTree233 (.split 30 highPairTree234 (.split 21 highPairTree235 (.split 7 highPairTree236 (.split 12 highPairTree237 highPairTree238))))))))))))))))) (.split 31 (.split 16 (.split 18 highPairTree239 (.split 29 highPairTree240 (.split 2 highPairTree241 (.split 13 highPairTree242 (.split 12 highPairTree243 (.split 19 highPairTree244 (.split 3 highPairTree245 (.split 28 highPairTree246 (.split 11 highPairTree247 (.split 20 highPairTree248 (.split 27 highPairTree249 (.split 10 highPairTree250 (.split 5 highPairTree251 (.split 21 highPairTree252 (.split 26 highPairTree253 (.split 30 highPairTree254 (.split 6 highPairTree255 highPairTree256))))))))))))))))) (.split 15 (.split 13 highPairTree257 (.split 29 highPairTree258 (.split 2 highPairTree259 (.split 18 highPairTree260 (.split 19 highPairTree261 (.split 12 highPairTree262 (.split 3 highPairTree263 (.split 28 highPairTree264 (.split 11 highPairTree265 (.split 20 highPairTree266 (.split 27 highPairTree267 (.split 10 highPairTree268 (.split 5 highPairTree269 (.split 26 highPairTree270 highPairTree271)))))))))))))) (.split 5 (.split 29 highPairTree272 (.split 2 highPairTree273 (.split 3 highPairTree274 (.split 28 highPairTree275 (.split 10 highPairTree276 (.split 9 highPairTree277 (.split 22 highPairTree278 (.split 21 highPairTree279 (.split 11 highPairTree280 (.split 20 highPairTree281 (.split 14 highPairTree282 (.split 8 highPairTree283 highPairTree284)))))))))))) (.split 26 (.split 10 highPairTree285 (.split 11 highPairTree286 (.split 21 highPairTree287 (.split 20 highPairTree288 (.split 19 highPairTree289 (.split 12 highPairTree290 (.split 18 highPairTree291 (.split 17 highPairTree292 highPairTree293)))))))) (.split 6 (.split 12 highPairTree294 (.split 19 highPairTree295 (.split 13 highPairTree296 (.split 18 highPairTree297 (.split 11 highPairTree298 (.split 20 highPairTree299 (.split 14 highPairTree300 (.split 17 highPairTree301 highPairTree302)))))))) (.split 25 (.split 12 highPairTree303 (.split 19 highPairTree304 (.split 13 highPairTree305 (.split 18 highPairTree306 (.split 20 highPairTree307 highPairTree308))))) (.split 27 (.split 29 highPairTree309 (.split 2 highPairTree310 (.split 7 highPairTree311 (.split 10 highPairTree312 (.split 20 highPairTree313 highPairTree314))))) (.split 14 (.split 8 highPairTree315 (.split 23 highPairTree316 (.split 7 highPairTree317 (.split 24 highPairTree318 highPairTree319)))) (.split 17 (.split 23 highPairTree320 highPairTree321) (.split 7 (.split 9 highPairTree322 (.split 22 highPairTree323 highPairTree324)) (.split 24 highPairTree325 (.split 18 (.split 23 highPairTree326 highPairTree327) (.split 13 highPairTree328 (.split 3 highPairTree329 (.split 28 highPairTree330 (.split 23 highPairTree331 (.split 8 highPairTree332 highPairTree333))))))))))))))))) (.split 10 (.split 21 (.split 5 highPairTree334 (.split 26 highPairTree335 (.split 15 highPairTree336 (.split 16 highPairTree337 (.split 27 highPairTree338 (.split 25 highPairTree339 (.split 6 highPairTree340 (.split 17 highPairTree341 (.split 14 highPairTree342 (.split 3 highPairTree343 (.split 28 highPairTree344 (.split 30 highPairTree345 (.split 24 highPairTree346 highPairTree347))))))))))))) (.split 20 (.split 22 highPairTree348 (.split 12 highPairTree349 (.split 23 highPairTree350 (.split 8 highPairTree351 (.split 29 highPairTree352 (.split 13 highPairTree353 (.split 2 highPairTree354 (.split 18 highPairTree355 (.split 24 highPairTree356 (.split 7 highPairTree357 (.split 3 highPairTree358 highPairTree359))))))))))) (.split 5 (.split 26 highPairTree360 (.split 27 highPairTree361 (.split 3 highPairTree362 (.split 2 highPairTree363 (.split 14 highPairTree364 (.split 25 highPairTree365 (.split 8 highPairTree366 (.split 19 highPairTree367 (.split 7 highPairTree368 (.split 24 highPairTree369 highPairTree370)))))))))) (.split 8 (.split 12 highPairTree371 (.split 22 highPairTree372 (.split 3 highPairTree373 (.split 13 highPairTree374 (.split 23 highPairTree375 (.split 14 highPairTree376 (.split 6 highPairTree377 (.split 30 highPairTree378 (.split 17 highPairTree379 (.split 15 highPairTree380 highPairTree381)))))))))) (.split 19 (.split 24 highPairTree382 (.split 14 highPairTree383 (.split 22 highPairTree384 (.split 23 highPairTree385 (.split 13 highPairTree386 (.split 12 highPairTree387 (.split 3 highPairTree388 (.split 15 highPairTree389 (.split 25 highPairTree390 highPairTree391))))))))) (.split 6 (.split 2 highPairTree392 (.split 14 highPairTree393 (.split 13 highPairTree394 (.split 12 highPairTree395 (.split 15 highPairTree396 (.split 26 highPairTree397 (.split 25 highPairTree398 highPairTree399))))))) (.split 18 (.split 27 highPairTree400 (.split 26 highPairTree401 (.split 25 highPairTree402 (.split 16 highPairTree403 (.split 2 highPairTree404 highPairTree405))))) (.split 7 (.split 28 highPairTree406 (.split 13 highPairTree407 (.split 12 highPairTree408 (.split 14 highPairTree409 highPairTree410)))) (.split 17 (.split 26 highPairTree411 (.split 25 highPairTree412 highPairTree413)) (.split 30 (.split 12 highPairTree414 (.split 15 highPairTree415 highPairTree416)) (.split 29 highPairTree417 (.split 28 highPairTree418 (.split 15 highPairTree419 (.split 16 highPairTree420 (.split 3 highPairTree421 highPairTree422))))))))))))))) (.split 13 (.split 18 (.split 6 highPairTree423 (.split 25 highPairTree424 (.split 9 highPairTree425 (.split 22 highPairTree426 (.split 27 highPairTree427 (.split 23 highPairTree428 (.split 26 highPairTree429 (.split 8 highPairTree430 (.split 7 highPairTree431 (.split 24 highPairTree432 highPairTree433)))))))))) (.split 25 (.split 19 highPairTree434 (.split 6 highPairTree435 (.split 27 highPairTree436 (.split 5 highPairTree437 (.split 7 highPairTree438 (.split 20 highPairTree439 (.split 30 highPairTree440 (.split 17 highPairTree441 (.split 23 highPairTree442 (.split 8 highPairTree443 (.split 21 highPairTree444 highPairTree445))))))))))) (.split 11 (.split 26 highPairTree446 (.split 27 highPairTree447 (.split 23 highPairTree448 (.split 15 highPairTree449 (.split 28 highPairTree450 (.split 6 highPairTree451 (.split 5 highPairTree452 (.split 19 highPairTree453 highPairTree454)))))))) (.split 17 (.split 15 highPairTree455 (.split 29 highPairTree456 (.split 28 highPairTree457 (.split 2 highPairTree458 (.split 21 highPairTree459 (.split 8 highPairTree460 (.split 20 highPairTree461 highPairTree462))))))) (.split 3 (.split 7 highPairTree463 (.split 8 highPairTree464 (.split 5 highPairTree465 (.split 6 highPairTree466 (.split 15 highPairTree467 (.split 28 highPairTree468 highPairTree469)))))) (.split 24 (.split 6 highPairTree470 (.split 19 highPairTree471 (.split 27 highPairTree472 (.split 28 highPairTree473 highPairTree474)))) (.split 26 (.split 19 highPairTree475 (.split 6 highPairTree476 (.split 5 highPairTree477 (.split 30 highPairTree478 (.split 7 highPairTree479 highPairTree480))))) (.split 9 (.split 27 highPairTree481 (.split 28 highPairTree482 (.split 30 highPairTree483 highPairTree484))) (.split 2 (.split 5 highPairTree485 (.split 8 highPairTree486 highPairTree487)) (.split 30 (.split 15 highPairTree488 (.split 6 highPairTree489 highPairTree490)) (.split 16 highPairTree491 (.split 19 highPairTree492 (.split 23 highPairTree493 (.split 27 highPairTree494 highPairTree495)))))))))))))) (.split 23 (.split 11 (.split 17 highPairTree496 (.split 5 highPairTree497 (.split 16 highPairTree498 (.split 6 highPairTree499 (.split 18 highPairTree500 (.split 30 highPairTree501 (.split 19 highPairTree502 (.split 7 highPairTree503 (.split 21 highPairTree504 (.split 20 highPairTree505 highPairTree506)))))))))) (.split 12 (.split 25 highPairTree507 (.split 26 highPairTree508 (.split 14 highPairTree509 (.split 8 highPairTree510 (.split 9 highPairTree511 (.split 2 highPairTree512 (.split 3 highPairTree513 (.split 15 highPairTree514 highPairTree515)))))))) (.split 16 (.split 8 highPairTree516 (.split 30 highPairTree517 (.split 9 highPairTree518 (.split 14 highPairTree519 (.split 29 highPairTree520 (.split 5 highPairTree521 (.split 28 highPairTree522 (.split 25 highPairTree523 highPairTree524)))))))) (.split 17 (.split 28 highPairTree525 (.split 29 highPairTree526 (.split 30 highPairTree527 (.split 7 highPairTree528 (.split 9 highPairTree529 (.split 8 highPairTree530 (.split 27 highPairTree531 (.split 15 highPairTree532 (.split 6 highPairTree533 highPairTree534))))))))) (.split 9 (.split 18 highPairTree535 (.split 19 highPairTree536 (.split 27 highPairTree537 (.split 21 highPairTree538 highPairTree539)))) (.split 30 (.split 3 highPairTree540 (.split 20 highPairTree541 (.split 2 highPairTree542 highPairTree543))) (.split 18 (.split 28 highPairTree544 (.split 29 highPairTree545 (.split 27 highPairTree546 (.split 6 highPairTree547 highPairTree548)))) (.split 27 (.split 25 highPairTree549 (.split 14 highPairTree550 highPairTree551)) (.split 7 highPairTree552 (.split 8 highPairTree553 (.split 28 highPairTree554 (.split 15 highPairTree555 highPairTree556)))))))))))) (.split 22 (.split 20 (.split 11 highPairTree557 (.split 18 highPairTree558 (.split 24 highPairTree559 (.split 9 highPairTree560 (.split 3 highPairTree561 (.split 17 highPairTree562 (.split 25 highPairTree563 (.split 16 highPairTree564 highPairTree565)))))))) (.split 9 (.split 11 highPairTree566 (.split 19 highPairTree567 (.split 18 highPairTree568 (.split 30 highPairTree569 (.split 27 highPairTree570 (.split 17 highPairTree571 highPairTree572)))))) (.split 24 (.split 19 highPairTree573 (.split 18 highPairTree574 (.split 15 highPairTree575 (.split 7 highPairTree576 (.split 14 highPairTree577 highPairTree578))))) (.split 17 (.split 28 highPairTree579 (.split 29 highPairTree580 (.split 6 highPairTree581 highPairTree582))) (.split 18 (.split 5 highPairTree583 (.split 27 highPairTree584 highPairTree585)) (.split 11 (.split 5 highPairTree586 (.split 28 highPairTree587 highPairTree588)) (.split 12 highPairTree589 (.split 16 highPairTree590 (.split 25 highPairTree591 (.split 3 highPairTree592 (.split 5 highPairTree593 highPairTree594))))))))))) (.split 3 (.split 7 (.split 5 highPairTree595 (.split 12 highPairTree596 (.split 9 highPairTree597 (.split 14 highPairTree598 (.split 15 highPairTree599 highPairTree600))))) (.split 6 (.split 30 highPairTree601 (.split 29 highPairTree602 (.split 28 highPairTree603 (.split 12 highPairTree604 highPairTree605)))) (.split 5 (.split 11 highPairTree606 (.split 12 highPairTree607 (.split 14 highPairTree608 (.split 30 highPairTree609 highPairTree610)))) (.split 19 (.split 21 highPairTree611 (.split 24 highPairTree612 (.split 25 highPairTree613 highPairTree614))) (.split 30 (.split 28 highPairTree615 (.split 25 highPairTree616 (.split 24 highPairTree617 highPairTree618))) (.split 27 highPairTree619 (.split 18 highPairTree620 (.split 14 highPairTree621 (.split 15 highPairTree622 (.split 11 highPairTree623 highPairTree624)))))))))) (.split 7 (.split 14 (.split 28 highPairTree625 (.split 24 highPairTree626 (.split 9 highPairTree627 (.split 16 highPairTree628 (.split 17 highPairTree629 highPairTree630))))) (.split 15 (.split 24 highPairTree631 (.split 25 highPairTree632 highPairTree633)) (.split 5 (.split 9 highPairTree634 (.split 11 highPairTree635 (.split 16 highPairTree636 (.split 28 highPairTree637 highPairTree638)))) (.split 30 (.split 16 highPairTree639 highPairTree640) (.split 12 (.split 2 highPairTree641 highPairTree642) (.split 11 highPairTree643 (.split 21 highPairTree644 (.split 24 highPairTree645 (.split 25 highPairTree646 (.split 29 highPairTree647 highPairTree648)))))))))) (.split 2 (.split 30 (.split 5 highPairTree649 (.split 25 highPairTree650 (.split 26 highPairTree651 (.split 6 highPairTree652 (.split 24 highPairTree653 (.split 8 highPairTree654 (.split 9 highPairTree655 highPairTree656))))))) (.split 5 (.split 29 highPairTree657 (.split 28 highPairTree658 highPairTree659)) (.split 24 (.split 19 highPairTree660 highPairTree661) (.split 25 (.split 12 highPairTree662 highPairTree663) (.split 6 highPairTree664 (.split 8 highPairTree665 (.split 9 highPairTree666 (.split 11 highPairTree667 highPairTree668)))))))) (.split 6 (.split 28 (.split 14 highPairTree669 (.split 20 highPairTree670 highPairTree671)) (.split 29 highPairTree672 (.split 16 highPairTree673 (.split 25 highPairTree674 (.split 24 highPairTree675 (.split 17 highPairTree676 (.split 9 highPairTree677 highPairTree678))))))) (.split 19 (.split 12 highPairTree679 (.split 21 highPairTree680 (.split 9 highPairTree681 (.split 24 highPairTree682 (.split 5 highPairTree683 (.split 14 highPairTree684 highPairTree685)))))) (.split 5 (.split 29 highPairTree686 (.split 28 highPairTree687 (.split 18 highPairTree688 (.split 24 highPairTree689 highPairTree690)))) (.split 14 (.split 24 highPairTree691 (.split 25 highPairTree692 (.split 8 highPairTree693 highPairTree694))) (.split 16 (.split 30 highPairTree695 (.split 11 highPairTree696 (.split 27 highPairTree697 highPairTree698))) (.split 15 (.split 29 highPairTree699 highPairTree700) (.split 28 highPairTree701 (.split 27 highPairTree702 highPairTree703))))))))))))))))))

def initAvailPair : List Class := (List.finRange 32).filter (· != 0)

theorem highPairRoot_ok : checkTreePair highExcArray [0] initAvailPair highPairRoot = true := by
  unfold highPairRoot initAvailPair
  refine checkTreePair_split (by decide +kernel) ?_ ?_
  ·
    refine checkTreePair_split (by decide +kernel) ?_ ?_
    ·
      refine checkTreePair_split (by decide +kernel) ?_ ?_
      ·
        exact highPairSub0
      ·
        refine checkTreePair_split (by decide +kernel) ?_ ?_
        ·
          exact highPairSub1
        ·
          refine checkTreePair_split (by decide +kernel) ?_ ?_
          ·
            exact highPairSub2
          ·
            refine checkTreePair_split (by decide +kernel) ?_ ?_
            ·
              exact highPairSub3
            ·
              refine checkTreePair_split (by decide +kernel) ?_ ?_
              ·
                exact highPairSub4
              ·
                refine checkTreePair_split (by decide +kernel) ?_ ?_
                ·
                  exact highPairSub5
                ·
                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                  ·
                    exact highPairSub6
                  ·
                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                    ·
                      exact highPairSub7
                    ·
                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                      ·
                        exact highPairSub8
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          exact highPairSub9
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub10
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub11
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub12
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub13
                                ·
                                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact highPairSub14
                                  ·
                                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact highPairSub15
                                    ·
                                      exact highPairSub16
    ·
      refine checkTreePair_split (by decide +kernel) ?_ ?_
      ·
        refine checkTreePair_split (by decide +kernel) ?_ ?_
        ·
          exact highPairSub17
        ·
          refine checkTreePair_split (by decide +kernel) ?_ ?_
          ·
            exact highPairSub18
          ·
            refine checkTreePair_split (by decide +kernel) ?_ ?_
            ·
              exact highPairSub19
            ·
              refine checkTreePair_split (by decide +kernel) ?_ ?_
              ·
                exact highPairSub20
              ·
                refine checkTreePair_split (by decide +kernel) ?_ ?_
                ·
                  exact highPairSub21
                ·
                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                  ·
                    exact highPairSub22
                  ·
                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                    ·
                      exact highPairSub23
                    ·
                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                      ·
                        exact highPairSub24
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          exact highPairSub25
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub26
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub27
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub28
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub29
                                ·
                                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact highPairSub30
                                  ·
                                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact highPairSub31
                                    ·
                                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                                      ·
                                        exact highPairSub32
                                      ·
                                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                                        ·
                                          exact highPairSub33
                                        ·
                                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                                          ·
                                            exact highPairSub34
                                          ·
                                            exact highPairSub35
      ·
        refine checkTreePair_split (by decide +kernel) ?_ ?_
        ·
          refine checkTreePair_split (by decide +kernel) ?_ ?_
          ·
            exact highPairSub36
          ·
            refine checkTreePair_split (by decide +kernel) ?_ ?_
            ·
              exact highPairSub37
            ·
              refine checkTreePair_split (by decide +kernel) ?_ ?_
              ·
                exact highPairSub38
              ·
                refine checkTreePair_split (by decide +kernel) ?_ ?_
                ·
                  exact highPairSub39
                ·
                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                  ·
                    exact highPairSub40
                  ·
                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                    ·
                      exact highPairSub41
                    ·
                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                      ·
                        exact highPairSub42
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          exact highPairSub43
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub44
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub45
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub46
                              ·
                                exact highPairSub47
        ·
          refine checkTreePair_split (by decide +kernel) ?_ ?_
          ·
            refine checkTreePair_split (by decide +kernel) ?_ ?_
            ·
              exact highPairSub48
            ·
              refine checkTreePair_split (by decide +kernel) ?_ ?_
              ·
                exact highPairSub49
              ·
                refine checkTreePair_split (by decide +kernel) ?_ ?_
                ·
                  exact highPairSub50
                ·
                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                  ·
                    exact highPairSub51
                  ·
                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                    ·
                      exact highPairSub52
                    ·
                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                      ·
                        exact highPairSub53
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          exact highPairSub54
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub55
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub56
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub57
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub58
                                ·
                                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact highPairSub59
                                  ·
                                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact highPairSub60
                                    ·
                                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                                      ·
                                        exact highPairSub61
                                      ·
                                        exact highPairSub62
          ·
            refine checkTreePair_split (by decide +kernel) ?_ ?_
            ·
              refine checkTreePair_split (by decide +kernel) ?_ ?_
              ·
                exact highPairSub63
              ·
                refine checkTreePair_split (by decide +kernel) ?_ ?_
                ·
                  exact highPairSub64
                ·
                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                  ·
                    exact highPairSub65
                  ·
                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                    ·
                      exact highPairSub66
                    ·
                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                      ·
                        exact highPairSub67
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          exact highPairSub68
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub69
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub70
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub71
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub72
                                ·
                                  exact highPairSub73
            ·
              refine checkTreePair_split (by decide +kernel) ?_ ?_
              ·
                refine checkTreePair_split (by decide +kernel) ?_ ?_
                ·
                  exact highPairSub74
                ·
                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                  ·
                    exact highPairSub75
                  ·
                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                    ·
                      exact highPairSub76
                    ·
                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                      ·
                        exact highPairSub77
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          exact highPairSub78
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub79
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub80
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub81
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub82
                                ·
                                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact highPairSub83
                                  ·
                                    exact highPairSub84
              ·
                refine checkTreePair_split (by decide +kernel) ?_ ?_
                ·
                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                  ·
                    exact highPairSub85
                  ·
                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                    ·
                      exact highPairSub86
                    ·
                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                      ·
                        exact highPairSub87
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          exact highPairSub88
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub89
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub90
                            ·
                              exact highPairSub91
                ·
                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                  ·
                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                    ·
                      exact highPairSub92
                    ·
                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                      ·
                        exact highPairSub93
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          exact highPairSub94
                        ·
                          exact highPairSub95
                  ·
                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                    ·
                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                      ·
                        exact highPairSub96
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          exact highPairSub97
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub98
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub99
                            ·
                              exact highPairSub100
                    ·
                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          exact highPairSub101
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub102
                          ·
                            exact highPairSub103
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          exact highPairSub104
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub105
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub106
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub107
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub108
                                ·
                                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact highPairSub109
                                  ·
                                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact highPairSub110
                                    ·
                                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                                      ·
                                        exact highPairSub111
                                      ·
                                        exact highPairSub112
  ·
    refine checkTreePair_split (by decide +kernel) ?_ ?_
    ·
      refine checkTreePair_split (by decide +kernel) ?_ ?_
      ·
        refine checkTreePair_split (by decide +kernel) ?_ ?_
        ·
          exact highPairSub113
        ·
          refine checkTreePair_split (by decide +kernel) ?_ ?_
          ·
            exact highPairSub114
          ·
            refine checkTreePair_split (by decide +kernel) ?_ ?_
            ·
              exact highPairSub115
            ·
              refine checkTreePair_split (by decide +kernel) ?_ ?_
              ·
                exact highPairSub116
              ·
                refine checkTreePair_split (by decide +kernel) ?_ ?_
                ·
                  exact highPairSub117
                ·
                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                  ·
                    exact highPairSub118
                  ·
                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                    ·
                      exact highPairSub119
                    ·
                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                      ·
                        exact highPairSub120
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          exact highPairSub121
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub122
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub123
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub124
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub125
                                ·
                                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact highPairSub126
                                  ·
                                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact highPairSub127
                                    ·
                                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                                      ·
                                        exact highPairSub128
                                      ·
                                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                                        ·
                                          exact highPairSub129
                                        ·
                                          exact highPairSub130
      ·
        refine checkTreePair_split (by decide +kernel) ?_ ?_
        ·
          refine checkTreePair_split (by decide +kernel) ?_ ?_
          ·
            exact highPairSub131
          ·
            refine checkTreePair_split (by decide +kernel) ?_ ?_
            ·
              exact highPairSub132
            ·
              refine checkTreePair_split (by decide +kernel) ?_ ?_
              ·
                exact highPairSub133
              ·
                refine checkTreePair_split (by decide +kernel) ?_ ?_
                ·
                  exact highPairSub134
                ·
                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                  ·
                    exact highPairSub135
                  ·
                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                    ·
                      exact highPairSub136
                    ·
                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                      ·
                        exact highPairSub137
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          exact highPairSub138
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub139
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub140
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub141
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub142
                                ·
                                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact highPairSub143
                                  ·
                                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact highPairSub144
                                    ·
                                      exact highPairSub145
        ·
          refine checkTreePair_split (by decide +kernel) ?_ ?_
          ·
            refine checkTreePair_split (by decide +kernel) ?_ ?_
            ·
              exact highPairSub146
            ·
              refine checkTreePair_split (by decide +kernel) ?_ ?_
              ·
                exact highPairSub147
              ·
                refine checkTreePair_split (by decide +kernel) ?_ ?_
                ·
                  exact highPairSub148
                ·
                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                  ·
                    exact highPairSub149
                  ·
                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                    ·
                      exact highPairSub150
                    ·
                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                      ·
                        exact highPairSub151
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          exact highPairSub152
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub153
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub154
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub155
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub156
                                ·
                                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact highPairSub157
                                  ·
                                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact highPairSub158
                                    ·
                                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                                      ·
                                        exact highPairSub159
                                      ·
                                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                                        ·
                                          exact highPairSub160
                                        ·
                                          exact highPairSub161
          ·
            refine checkTreePair_split (by decide +kernel) ?_ ?_
            ·
              refine checkTreePair_split (by decide +kernel) ?_ ?_
              ·
                exact highPairSub162
              ·
                refine checkTreePair_split (by decide +kernel) ?_ ?_
                ·
                  exact highPairSub163
                ·
                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                  ·
                    exact highPairSub164
                  ·
                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                    ·
                      exact highPairSub165
                    ·
                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                      ·
                        exact highPairSub166
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          exact highPairSub167
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub168
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub169
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub170
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub171
                                ·
                                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact highPairSub172
                                  ·
                                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact highPairSub173
                                    ·
                                      exact highPairSub174
            ·
              refine checkTreePair_split (by decide +kernel) ?_ ?_
              ·
                refine checkTreePair_split (by decide +kernel) ?_ ?_
                ·
                  exact highPairSub175
                ·
                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                  ·
                    exact highPairSub176
                  ·
                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                    ·
                      exact highPairSub177
                    ·
                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                      ·
                        exact highPairSub178
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          exact highPairSub179
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub180
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub181
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub182
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub183
                                ·
                                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact highPairSub184
                                  ·
                                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact highPairSub185
                                    ·
                                      exact highPairSub186
              ·
                refine checkTreePair_split (by decide +kernel) ?_ ?_
                ·
                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                  ·
                    exact highPairSub187
                  ·
                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                    ·
                      exact highPairSub188
                    ·
                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                      ·
                        exact highPairSub189
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          exact highPairSub190
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub191
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub192
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub193
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub194
                                ·
                                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact highPairSub195
                                  ·
                                    exact highPairSub196
                ·
                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                  ·
                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                    ·
                      exact highPairSub197
                    ·
                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                      ·
                        exact highPairSub198
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          exact highPairSub199
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub200
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub201
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub202
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub203
                                ·
                                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact highPairSub204
                                  ·
                                    exact highPairSub205
                  ·
                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                    ·
                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                      ·
                        exact highPairSub206
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          exact highPairSub207
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub208
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub209
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub210
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub211
                                ·
                                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact highPairSub212
                                  ·
                                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact highPairSub213
                                    ·
                                      exact highPairSub214
                    ·
                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          exact highPairSub215
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub216
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub217
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub218
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub219
                                ·
                                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact highPairSub220
                                  ·
                                    exact highPairSub221
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub222
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub223
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub224
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub225
                                ·
                                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact highPairSub226
                                  ·
                                    exact highPairSub227
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub228
                            ·
                              exact highPairSub229
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub230
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub231
                                ·
                                  exact highPairSub232
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub233
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub234
                                ·
                                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact highPairSub235
                                  ·
                                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact highPairSub236
                                    ·
                                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                                      ·
                                        exact highPairSub237
                                      ·
                                        exact highPairSub238
    ·
      refine checkTreePair_split (by decide +kernel) ?_ ?_
      ·
        refine checkTreePair_split (by decide +kernel) ?_ ?_
        ·
          refine checkTreePair_split (by decide +kernel) ?_ ?_
          ·
            exact highPairSub239
          ·
            refine checkTreePair_split (by decide +kernel) ?_ ?_
            ·
              exact highPairSub240
            ·
              refine checkTreePair_split (by decide +kernel) ?_ ?_
              ·
                exact highPairSub241
              ·
                refine checkTreePair_split (by decide +kernel) ?_ ?_
                ·
                  exact highPairSub242
                ·
                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                  ·
                    exact highPairSub243
                  ·
                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                    ·
                      exact highPairSub244
                    ·
                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                      ·
                        exact highPairSub245
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          exact highPairSub246
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub247
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub248
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub249
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub250
                                ·
                                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact highPairSub251
                                  ·
                                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact highPairSub252
                                    ·
                                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                                      ·
                                        exact highPairSub253
                                      ·
                                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                                        ·
                                          exact highPairSub254
                                        ·
                                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                                          ·
                                            exact highPairSub255
                                          ·
                                            exact highPairSub256
        ·
          refine checkTreePair_split (by decide +kernel) ?_ ?_
          ·
            refine checkTreePair_split (by decide +kernel) ?_ ?_
            ·
              exact highPairSub257
            ·
              refine checkTreePair_split (by decide +kernel) ?_ ?_
              ·
                exact highPairSub258
              ·
                refine checkTreePair_split (by decide +kernel) ?_ ?_
                ·
                  exact highPairSub259
                ·
                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                  ·
                    exact highPairSub260
                  ·
                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                    ·
                      exact highPairSub261
                    ·
                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                      ·
                        exact highPairSub262
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          exact highPairSub263
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub264
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub265
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub266
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub267
                                ·
                                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact highPairSub268
                                  ·
                                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact highPairSub269
                                    ·
                                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                                      ·
                                        exact highPairSub270
                                      ·
                                        exact highPairSub271
          ·
            refine checkTreePair_split (by decide +kernel) ?_ ?_
            ·
              refine checkTreePair_split (by decide +kernel) ?_ ?_
              ·
                exact highPairSub272
              ·
                refine checkTreePair_split (by decide +kernel) ?_ ?_
                ·
                  exact highPairSub273
                ·
                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                  ·
                    exact highPairSub274
                  ·
                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                    ·
                      exact highPairSub275
                    ·
                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                      ·
                        exact highPairSub276
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          exact highPairSub277
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub278
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub279
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub280
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub281
                                ·
                                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact highPairSub282
                                  ·
                                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact highPairSub283
                                    ·
                                      exact highPairSub284
            ·
              refine checkTreePair_split (by decide +kernel) ?_ ?_
              ·
                refine checkTreePair_split (by decide +kernel) ?_ ?_
                ·
                  exact highPairSub285
                ·
                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                  ·
                    exact highPairSub286
                  ·
                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                    ·
                      exact highPairSub287
                    ·
                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                      ·
                        exact highPairSub288
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          exact highPairSub289
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub290
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub291
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub292
                              ·
                                exact highPairSub293
              ·
                refine checkTreePair_split (by decide +kernel) ?_ ?_
                ·
                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                  ·
                    exact highPairSub294
                  ·
                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                    ·
                      exact highPairSub295
                    ·
                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                      ·
                        exact highPairSub296
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          exact highPairSub297
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub298
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub299
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub300
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub301
                                ·
                                  exact highPairSub302
                ·
                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                  ·
                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                    ·
                      exact highPairSub303
                    ·
                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                      ·
                        exact highPairSub304
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          exact highPairSub305
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub306
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub307
                            ·
                              exact highPairSub308
                  ·
                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                    ·
                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                      ·
                        exact highPairSub309
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          exact highPairSub310
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub311
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub312
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub313
                              ·
                                exact highPairSub314
                    ·
                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          exact highPairSub315
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub316
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub317
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub318
                              ·
                                exact highPairSub319
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub320
                          ·
                            exact highPairSub321
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub322
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub323
                              ·
                                exact highPairSub324
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub325
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub326
                                ·
                                  exact highPairSub327
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub328
                                ·
                                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact highPairSub329
                                  ·
                                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact highPairSub330
                                    ·
                                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                                      ·
                                        exact highPairSub331
                                      ·
                                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                                        ·
                                          exact highPairSub332
                                        ·
                                          exact highPairSub333
      ·
        refine checkTreePair_split (by decide +kernel) ?_ ?_
        ·
          refine checkTreePair_split (by decide +kernel) ?_ ?_
          ·
            refine checkTreePair_split (by decide +kernel) ?_ ?_
            ·
              exact highPairSub334
            ·
              refine checkTreePair_split (by decide +kernel) ?_ ?_
              ·
                exact highPairSub335
              ·
                refine checkTreePair_split (by decide +kernel) ?_ ?_
                ·
                  exact highPairSub336
                ·
                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                  ·
                    exact highPairSub337
                  ·
                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                    ·
                      exact highPairSub338
                    ·
                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                      ·
                        exact highPairSub339
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          exact highPairSub340
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub341
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub342
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub343
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub344
                                ·
                                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact highPairSub345
                                  ·
                                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact highPairSub346
                                    ·
                                      exact highPairSub347
          ·
            refine checkTreePair_split (by decide +kernel) ?_ ?_
            ·
              refine checkTreePair_split (by decide +kernel) ?_ ?_
              ·
                exact highPairSub348
              ·
                refine checkTreePair_split (by decide +kernel) ?_ ?_
                ·
                  exact highPairSub349
                ·
                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                  ·
                    exact highPairSub350
                  ·
                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                    ·
                      exact highPairSub351
                    ·
                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                      ·
                        exact highPairSub352
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          exact highPairSub353
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub354
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub355
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub356
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub357
                                ·
                                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact highPairSub358
                                  ·
                                    exact highPairSub359
            ·
              refine checkTreePair_split (by decide +kernel) ?_ ?_
              ·
                refine checkTreePair_split (by decide +kernel) ?_ ?_
                ·
                  exact highPairSub360
                ·
                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                  ·
                    exact highPairSub361
                  ·
                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                    ·
                      exact highPairSub362
                    ·
                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                      ·
                        exact highPairSub363
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          exact highPairSub364
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub365
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub366
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub367
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub368
                                ·
                                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact highPairSub369
                                  ·
                                    exact highPairSub370
              ·
                refine checkTreePair_split (by decide +kernel) ?_ ?_
                ·
                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                  ·
                    exact highPairSub371
                  ·
                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                    ·
                      exact highPairSub372
                    ·
                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                      ·
                        exact highPairSub373
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          exact highPairSub374
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub375
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub376
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub377
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub378
                                ·
                                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact highPairSub379
                                  ·
                                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact highPairSub380
                                    ·
                                      exact highPairSub381
                ·
                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                  ·
                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                    ·
                      exact highPairSub382
                    ·
                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                      ·
                        exact highPairSub383
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          exact highPairSub384
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub385
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub386
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub387
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub388
                                ·
                                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact highPairSub389
                                  ·
                                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact highPairSub390
                                    ·
                                      exact highPairSub391
                  ·
                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                    ·
                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                      ·
                        exact highPairSub392
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          exact highPairSub393
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub394
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub395
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub396
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub397
                                ·
                                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact highPairSub398
                                  ·
                                    exact highPairSub399
                    ·
                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          exact highPairSub400
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub401
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub402
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub403
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub404
                                ·
                                  exact highPairSub405
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub406
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub407
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub408
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub409
                                ·
                                  exact highPairSub410
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub411
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub412
                              ·
                                exact highPairSub413
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub414
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub415
                                ·
                                  exact highPairSub416
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub417
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub418
                                ·
                                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact highPairSub419
                                  ·
                                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact highPairSub420
                                    ·
                                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                                      ·
                                        exact highPairSub421
                                      ·
                                        exact highPairSub422
        ·
          refine checkTreePair_split (by decide +kernel) ?_ ?_
          ·
            refine checkTreePair_split (by decide +kernel) ?_ ?_
            ·
              refine checkTreePair_split (by decide +kernel) ?_ ?_
              ·
                exact highPairSub423
              ·
                refine checkTreePair_split (by decide +kernel) ?_ ?_
                ·
                  exact highPairSub424
                ·
                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                  ·
                    exact highPairSub425
                  ·
                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                    ·
                      exact highPairSub426
                    ·
                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                      ·
                        exact highPairSub427
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          exact highPairSub428
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub429
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub430
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub431
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub432
                                ·
                                  exact highPairSub433
            ·
              refine checkTreePair_split (by decide +kernel) ?_ ?_
              ·
                refine checkTreePair_split (by decide +kernel) ?_ ?_
                ·
                  exact highPairSub434
                ·
                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                  ·
                    exact highPairSub435
                  ·
                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                    ·
                      exact highPairSub436
                    ·
                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                      ·
                        exact highPairSub437
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          exact highPairSub438
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub439
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub440
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub441
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub442
                                ·
                                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact highPairSub443
                                  ·
                                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact highPairSub444
                                    ·
                                      exact highPairSub445
              ·
                refine checkTreePair_split (by decide +kernel) ?_ ?_
                ·
                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                  ·
                    exact highPairSub446
                  ·
                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                    ·
                      exact highPairSub447
                    ·
                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                      ·
                        exact highPairSub448
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          exact highPairSub449
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub450
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub451
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub452
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub453
                                ·
                                  exact highPairSub454
                ·
                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                  ·
                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                    ·
                      exact highPairSub455
                    ·
                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                      ·
                        exact highPairSub456
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          exact highPairSub457
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub458
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub459
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub460
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub461
                                ·
                                  exact highPairSub462
                  ·
                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                    ·
                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                      ·
                        exact highPairSub463
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          exact highPairSub464
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub465
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub466
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub467
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub468
                                ·
                                  exact highPairSub469
                    ·
                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          exact highPairSub470
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub471
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub472
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub473
                              ·
                                exact highPairSub474
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub475
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub476
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub477
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub478
                                ·
                                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact highPairSub479
                                  ·
                                    exact highPairSub480
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub481
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub482
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub483
                                ·
                                  exact highPairSub484
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub485
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub486
                                ·
                                  exact highPairSub487
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub488
                                ·
                                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact highPairSub489
                                  ·
                                    exact highPairSub490
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub491
                                ·
                                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact highPairSub492
                                  ·
                                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact highPairSub493
                                    ·
                                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                                      ·
                                        exact highPairSub494
                                      ·
                                        exact highPairSub495
          ·
            refine checkTreePair_split (by decide +kernel) ?_ ?_
            ·
              refine checkTreePair_split (by decide +kernel) ?_ ?_
              ·
                refine checkTreePair_split (by decide +kernel) ?_ ?_
                ·
                  exact highPairSub496
                ·
                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                  ·
                    exact highPairSub497
                  ·
                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                    ·
                      exact highPairSub498
                    ·
                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                      ·
                        exact highPairSub499
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          exact highPairSub500
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub501
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub502
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub503
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub504
                                ·
                                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact highPairSub505
                                  ·
                                    exact highPairSub506
              ·
                refine checkTreePair_split (by decide +kernel) ?_ ?_
                ·
                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                  ·
                    exact highPairSub507
                  ·
                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                    ·
                      exact highPairSub508
                    ·
                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                      ·
                        exact highPairSub509
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          exact highPairSub510
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub511
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub512
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub513
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub514
                                ·
                                  exact highPairSub515
                ·
                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                  ·
                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                    ·
                      exact highPairSub516
                    ·
                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                      ·
                        exact highPairSub517
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          exact highPairSub518
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub519
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub520
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub521
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub522
                                ·
                                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact highPairSub523
                                  ·
                                    exact highPairSub524
                  ·
                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                    ·
                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                      ·
                        exact highPairSub525
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          exact highPairSub526
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub527
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub528
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub529
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub530
                                ·
                                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact highPairSub531
                                  ·
                                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact highPairSub532
                                    ·
                                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                                      ·
                                        exact highPairSub533
                                      ·
                                        exact highPairSub534
                    ·
                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          exact highPairSub535
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub536
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub537
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub538
                              ·
                                exact highPairSub539
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub540
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub541
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub542
                              ·
                                exact highPairSub543
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub544
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub545
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub546
                                ·
                                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact highPairSub547
                                  ·
                                    exact highPairSub548
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub549
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub550
                                ·
                                  exact highPairSub551
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub552
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub553
                                ·
                                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact highPairSub554
                                  ·
                                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact highPairSub555
                                    ·
                                      exact highPairSub556
            ·
              refine checkTreePair_split (by decide +kernel) ?_ ?_
              ·
                refine checkTreePair_split (by decide +kernel) ?_ ?_
                ·
                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                  ·
                    exact highPairSub557
                  ·
                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                    ·
                      exact highPairSub558
                    ·
                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                      ·
                        exact highPairSub559
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          exact highPairSub560
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub561
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub562
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub563
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub564
                                ·
                                  exact highPairSub565
                ·
                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                  ·
                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                    ·
                      exact highPairSub566
                    ·
                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                      ·
                        exact highPairSub567
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          exact highPairSub568
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub569
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub570
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub571
                              ·
                                exact highPairSub572
                  ·
                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                    ·
                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                      ·
                        exact highPairSub573
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          exact highPairSub574
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub575
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub576
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub577
                              ·
                                exact highPairSub578
                    ·
                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          exact highPairSub579
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub580
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub581
                            ·
                              exact highPairSub582
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub583
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub584
                            ·
                              exact highPairSub585
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub586
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub587
                              ·
                                exact highPairSub588
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub589
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub590
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub591
                                ·
                                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact highPairSub592
                                  ·
                                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact highPairSub593
                                    ·
                                      exact highPairSub594
              ·
                refine checkTreePair_split (by decide +kernel) ?_ ?_
                ·
                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                  ·
                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                    ·
                      exact highPairSub595
                    ·
                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                      ·
                        exact highPairSub596
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          exact highPairSub597
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub598
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub599
                            ·
                              exact highPairSub600
                  ·
                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                    ·
                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                      ·
                        exact highPairSub601
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          exact highPairSub602
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub603
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub604
                            ·
                              exact highPairSub605
                    ·
                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          exact highPairSub606
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub607
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub608
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub609
                              ·
                                exact highPairSub610
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub611
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub612
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub613
                              ·
                                exact highPairSub614
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub615
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub616
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub617
                                ·
                                  exact highPairSub618
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub619
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub620
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub621
                                ·
                                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact highPairSub622
                                  ·
                                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact highPairSub623
                                    ·
                                      exact highPairSub624
                ·
                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                  ·
                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                    ·
                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                      ·
                        exact highPairSub625
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          exact highPairSub626
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub627
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub628
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub629
                              ·
                                exact highPairSub630
                    ·
                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          exact highPairSub631
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub632
                          ·
                            exact highPairSub633
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub634
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub635
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub636
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub637
                                ·
                                  exact highPairSub638
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub639
                            ·
                              exact highPairSub640
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub641
                              ·
                                exact highPairSub642
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub643
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub644
                                ·
                                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact highPairSub645
                                  ·
                                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact highPairSub646
                                    ·
                                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                                      ·
                                        exact highPairSub647
                                      ·
                                        exact highPairSub648
                  ·
                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                    ·
                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          exact highPairSub649
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub650
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub651
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub652
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub653
                                ·
                                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact highPairSub654
                                  ·
                                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact highPairSub655
                                    ·
                                      exact highPairSub656
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub657
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub658
                            ·
                              exact highPairSub659
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub660
                            ·
                              exact highPairSub661
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub662
                              ·
                                exact highPairSub663
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub664
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub665
                                ·
                                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact highPairSub666
                                  ·
                                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact highPairSub667
                                    ·
                                      exact highPairSub668
                    ·
                      refine checkTreePair_split (by decide +kernel) ?_ ?_
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub669
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub670
                            ·
                              exact highPairSub671
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub672
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub673
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub674
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub675
                                ·
                                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact highPairSub676
                                  ·
                                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact highPairSub677
                                    ·
                                      exact highPairSub678
                      ·
                        refine checkTreePair_split (by decide +kernel) ?_ ?_
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            exact highPairSub679
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub680
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub681
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub682
                                ·
                                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact highPairSub683
                                  ·
                                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact highPairSub684
                                    ·
                                      exact highPairSub685
                        ·
                          refine checkTreePair_split (by decide +kernel) ?_ ?_
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              exact highPairSub686
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub687
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub688
                                ·
                                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact highPairSub689
                                  ·
                                    exact highPairSub690
                          ·
                            refine checkTreePair_split (by decide +kernel) ?_ ?_
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                exact highPairSub691
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub692
                                ·
                                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact highPairSub693
                                  ·
                                    exact highPairSub694
                            ·
                              refine checkTreePair_split (by decide +kernel) ?_ ?_
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  exact highPairSub695
                                ·
                                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact highPairSub696
                                  ·
                                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact highPairSub697
                                    ·
                                      exact highPairSub698
                              ·
                                refine checkTreePair_split (by decide +kernel) ?_ ?_
                                ·
                                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact highPairSub699
                                  ·
                                    exact highPairSub700
                                ·
                                  refine checkTreePair_split (by decide +kernel) ?_ ?_
                                  ·
                                    exact highPairSub701
                                  ·
                                    refine checkTreePair_split (by decide +kernel) ?_ ?_
                                    ·
                                      exact highPairSub702
                                    ·
                                      exact highPairSub703

theorem H17_high_pair (A : Finset ℕ) (hc : A.card = 17)
    (odd : ∀ a ∈ A, 0 < a ∧ a % 2 = 1)
    (hlo : 9 ≤ (support A 1).card) (hhi : (support A 1).card ≤ 16) : Goal A := by
  by_contra no
  obtain ⟨u, h, hle2, _⟩ := remainingFromNine A hc odd no
  have hsz : (support A u).card = (support A 1).card := support_card A u h.unit
  have hle2_1 : (bucket A u 1).card ≤ 2 := hle2 (by omega)
  have adm := toAdmissible h
  have hocc_card : (occupied (multiplicity A u)).card = (support A u).card := by
    rw [← occupied_image h, card_image_of_injective _ rep_injective]
  have h0_eq : multiplicity A u 0 = 2 := by
    have hsum_occ : ∑ i ∈ occupied (multiplicity A u), multiplicity A u i = 17 := by
      rw [← adm.total]
      exact sum_subset (subset_univ _) (fun i _ hi => by simpa [occupied] using hi)
    have hle_sum : ∑ i ∈ occupied (multiplicity A u), multiplicity A u i ≤
        ∑ _i ∈ occupied (multiplicity A u), multiplicity A u 0 :=
      sum_le_sum (fun i _ => adm.largest i)
    rw [hsum_occ, sum_const, smul_eq_mul] at hle_sum
    have h0_le : multiplicity A u 0 ≤ 2 := hle2_1
    by_contra hne
    have h1 : multiplicity A u 0 ≤ 1 := by omega
    have hmul : (occupied (multiplicity A u)).card * multiplicity A u 0 ≤ 16 * 1 :=
      Nat.mul_le_mul (by omega) h1
    omega
  have hall_le2 : ∀ i, multiplicity A u i ≤ 2 := fun i => (adm.largest i).trans (by omega)
  exact no (checkTreePair_sound highExcArray highExcArray_sound highPairRoot [0] initAvailPair
    highPairRoot_ok A u adm.total h0_eq hall_le2 (by omega)
    (by intro i hi; simp only [List.mem_singleton] at hi; subst hi; exact mem_filter.mpr ⟨mem_univ _, adm.anchor⟩)
    (by
      intro i _
      by_cases e : i = 0
      · exact Or.inl (by simp [e])
      · exact Or.inr (by simp [initAvailPair, e])))

#print axioms H17_high_pair
end H17Proof
