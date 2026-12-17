import High17Block0
import High17Block1
import High17Block2
import High17Block3
import High17Block4
import High17Block5
import High17Block6
import High17Block7
open Finset
namespace H17Proof
set_option maxHeartbeats 0
set_option maxRecDepth 65536

lemma checkTree17_split {fixed avail : List Class} {v : Class} {y n : Tree17}
    (hv : avail.contains v = true)
    (hy : checkTree17 (v :: fixed) (avail.erase v) y = true)
    (hn : checkTree17 fixed (avail.erase v) n = true) :
    checkTree17 fixed avail (.split v y n) = true := by
  unfold checkTree17; rw [hv, hy, hn]; rfl

def high17Root : Tree17 := (.split 1 (.split 31 (.split 5 high17Tree0 (.split 16 high17Tree1 (.split 15 high17Tree2 (.split 17 high17Tree3 (.split 14 high17Tree4 (.split 26 high17Tree5 (.split 6 high17Tree6 high17Tree7))))))) (.split 30 (.split 5 high17Tree8 (.split 25 high17Tree9 (.split 6 high17Tree10 (.split 24 high17Tree11 (.split 7 high17Tree12 (.split 8 high17Tree13 (.split 23 high17Tree14 high17Tree15))))))) (.split 5 (.split 29 high17Tree16 (.split 28 high17Tree17 (.split 10 high17Tree18 (.split 27 high17Tree19 (.split 11 high17Tree20 high17Tree21))))) (.split 6 (.split 29 high17Tree22 (.split 28 high17Tree23 (.split 27 high17Tree24 (.split 11 high17Tree25 (.split 12 high17Tree26 high17Tree27))))) (.split 19 (.split 24 high17Tree28 (.split 25 high17Tree29 (.split 12 high17Tree30 (.split 9 high17Tree31 high17Tree32)))) (.split 18 (.split 23 high17Tree33 (.split 24 high17Tree34 (.split 13 high17Tree35 high17Tree36))) (.split 7 (.split 29 high17Tree37 high17Tree38) (.split 17 high17Tree39 (.split 20 high17Tree40 high17Tree41))))))))) (.split 4 (.split 3 (.split 9 high17Tree42 (.split 11 high17Tree43 (.split 12 high17Tree44 high17Tree45))) (.split 5 (.split 11 high17Tree46 (.split 13 high17Tree47 (.split 14 high17Tree48 (.split 15 high17Tree49 (.split 16 high17Tree50 high17Tree51))))) (.split 9 (.split 8 high17Tree52 (.split 10 high17Tree53 (.split 18 high17Tree54 high17Tree55))) (.split 28 (.split 29 high17Tree56 (.split 27 high17Tree57 (.split 16 high17Tree58 (.split 11 high17Tree59 high17Tree60)))) (.split 11 (.split 20 high17Tree61 (.split 27 high17Tree62 high17Tree63)) (.split 24 (.split 14 high17Tree64 high17Tree65) (.split 22 high17Tree66 (.split 20 high17Tree67 high17Tree68)))))))) (.split 13 (.split 26 (.split 25 high17Tree69 (.split 18 high17Tree70 (.split 5 high17Tree71 (.split 8 high17Tree72 (.split 31 high17Tree73 (.split 19 high17Tree74 high17Tree75)))))) (.split 12 (.split 24 high17Tree76 (.split 27 high17Tree77 (.split 29 high17Tree78 (.split 30 high17Tree79 (.split 11 high17Tree80 high17Tree81))))) (.split 29 (.split 5 high17Tree82 (.split 24 high17Tree83 (.split 8 high17Tree84 (.split 7 high17Tree85 high17Tree86)))) (.split 23 (.split 18 high17Tree87 (.split 14 high17Tree88 (.split 5 high17Tree89 (.split 16 high17Tree90 high17Tree91)))) (.split 9 (.split 27 high17Tree92 (.split 14 high17Tree93 high17Tree94)) (.split 18 high17Tree95 (.split 15 high17Tree96 (.split 6 high17Tree97 high17Tree98)))))))) (.split 23 (.split 10 (.split 6 high17Tree99 (.split 5 high17Tree100 (.split 16 high17Tree101 (.split 24 high17Tree102 (.split 11 high17Tree103 high17Tree104))))) (.split 16 (.split 28 high17Tree105 (.split 30 high17Tree106 (.split 11 high17Tree107 (.split 31 high17Tree108 high17Tree109)))) (.split 24 (.split 19 high17Tree110 high17Tree111) (.split 29 (.split 18 high17Tree112 high17Tree113) (.split 3 high17Tree114 (.split 11 high17Tree115 (.split 31 high17Tree116 high17Tree117))))))) (.split 6 (.split 10 (.split 5 high17Tree118 (.split 15 high17Tree119 (.split 11 high17Tree120 (.split 21 high17Tree121 high17Tree122)))) (.split 12 (.split 25 high17Tree123 (.split 7 high17Tree124 (.split 22 high17Tree125 high17Tree126))) (.split 15 high17Tree127 (.split 26 (.split 27 high17Tree128 high17Tree129) (.split 25 high17Tree130 (.split 17 high17Tree131 high17Tree132)))))) (.split 19 (.split 24 (.split 29 high17Tree133 high17Tree134) (.split 9 (.split 14 high17Tree135 high17Tree136) (.split 20 high17Tree137 (.split 12 high17Tree138 high17Tree139)))) (.split 10 (.split 5 high17Tree140 (.split 15 high17Tree141 (.split 26 high17Tree142 high17Tree143))) (.split 31 (.split 3 high17Tree144 (.split 26 high17Tree145 (.split 20 high17Tree146 high17Tree147))) (.split 7 high17Tree148 (.split 22 high17Tree149 high17Tree150))))))))))

theorem high17Root_ok : checkTree17 [0, 2] initAvail17 high17Root = true := by
  unfold high17Root initAvail17
  refine checkTree17_split (by decide +kernel) ?_ ?_
  ·
    refine checkTree17_split (by decide +kernel) ?_ ?_
    ·
      refine checkTree17_split (by decide +kernel) ?_ ?_
      ·
        exact high17Sub0
      ·
        refine checkTree17_split (by decide +kernel) ?_ ?_
        ·
          exact high17Sub1
        ·
          refine checkTree17_split (by decide +kernel) ?_ ?_
          ·
            exact high17Sub2
          ·
            refine checkTree17_split (by decide +kernel) ?_ ?_
            ·
              exact high17Sub3
            ·
              refine checkTree17_split (by decide +kernel) ?_ ?_
              ·
                exact high17Sub4
              ·
                refine checkTree17_split (by decide +kernel) ?_ ?_
                ·
                  exact high17Sub5
                ·
                  refine checkTree17_split (by decide +kernel) ?_ ?_
                  ·
                    exact high17Sub6
                  ·
                    exact high17Sub7
    ·
      refine checkTree17_split (by decide +kernel) ?_ ?_
      ·
        refine checkTree17_split (by decide +kernel) ?_ ?_
        ·
          exact high17Sub8
        ·
          refine checkTree17_split (by decide +kernel) ?_ ?_
          ·
            exact high17Sub9
          ·
            refine checkTree17_split (by decide +kernel) ?_ ?_
            ·
              exact high17Sub10
            ·
              refine checkTree17_split (by decide +kernel) ?_ ?_
              ·
                exact high17Sub11
              ·
                refine checkTree17_split (by decide +kernel) ?_ ?_
                ·
                  exact high17Sub12
                ·
                  refine checkTree17_split (by decide +kernel) ?_ ?_
                  ·
                    exact high17Sub13
                  ·
                    refine checkTree17_split (by decide +kernel) ?_ ?_
                    ·
                      exact high17Sub14
                    ·
                      exact high17Sub15
      ·
        refine checkTree17_split (by decide +kernel) ?_ ?_
        ·
          refine checkTree17_split (by decide +kernel) ?_ ?_
          ·
            exact high17Sub16
          ·
            refine checkTree17_split (by decide +kernel) ?_ ?_
            ·
              exact high17Sub17
            ·
              refine checkTree17_split (by decide +kernel) ?_ ?_
              ·
                exact high17Sub18
              ·
                refine checkTree17_split (by decide +kernel) ?_ ?_
                ·
                  exact high17Sub19
                ·
                  refine checkTree17_split (by decide +kernel) ?_ ?_
                  ·
                    exact high17Sub20
                  ·
                    exact high17Sub21
        ·
          refine checkTree17_split (by decide +kernel) ?_ ?_
          ·
            refine checkTree17_split (by decide +kernel) ?_ ?_
            ·
              exact high17Sub22
            ·
              refine checkTree17_split (by decide +kernel) ?_ ?_
              ·
                exact high17Sub23
              ·
                refine checkTree17_split (by decide +kernel) ?_ ?_
                ·
                  exact high17Sub24
                ·
                  refine checkTree17_split (by decide +kernel) ?_ ?_
                  ·
                    exact high17Sub25
                  ·
                    refine checkTree17_split (by decide +kernel) ?_ ?_
                    ·
                      exact high17Sub26
                    ·
                      exact high17Sub27
          ·
            refine checkTree17_split (by decide +kernel) ?_ ?_
            ·
              refine checkTree17_split (by decide +kernel) ?_ ?_
              ·
                exact high17Sub28
              ·
                refine checkTree17_split (by decide +kernel) ?_ ?_
                ·
                  exact high17Sub29
                ·
                  refine checkTree17_split (by decide +kernel) ?_ ?_
                  ·
                    exact high17Sub30
                  ·
                    refine checkTree17_split (by decide +kernel) ?_ ?_
                    ·
                      exact high17Sub31
                    ·
                      exact high17Sub32
            ·
              refine checkTree17_split (by decide +kernel) ?_ ?_
              ·
                refine checkTree17_split (by decide +kernel) ?_ ?_
                ·
                  exact high17Sub33
                ·
                  refine checkTree17_split (by decide +kernel) ?_ ?_
                  ·
                    exact high17Sub34
                  ·
                    refine checkTree17_split (by decide +kernel) ?_ ?_
                    ·
                      exact high17Sub35
                    ·
                      exact high17Sub36
              ·
                refine checkTree17_split (by decide +kernel) ?_ ?_
                ·
                  refine checkTree17_split (by decide +kernel) ?_ ?_
                  ·
                    exact high17Sub37
                  ·
                    exact high17Sub38
                ·
                  refine checkTree17_split (by decide +kernel) ?_ ?_
                  ·
                    exact high17Sub39
                  ·
                    refine checkTree17_split (by decide +kernel) ?_ ?_
                    ·
                      exact high17Sub40
                    ·
                      exact high17Sub41
  ·
    refine checkTree17_split (by decide +kernel) ?_ ?_
    ·
      refine checkTree17_split (by decide +kernel) ?_ ?_
      ·
        refine checkTree17_split (by decide +kernel) ?_ ?_
        ·
          exact high17Sub42
        ·
          refine checkTree17_split (by decide +kernel) ?_ ?_
          ·
            exact high17Sub43
          ·
            refine checkTree17_split (by decide +kernel) ?_ ?_
            ·
              exact high17Sub44
            ·
              exact high17Sub45
      ·
        refine checkTree17_split (by decide +kernel) ?_ ?_
        ·
          refine checkTree17_split (by decide +kernel) ?_ ?_
          ·
            exact high17Sub46
          ·
            refine checkTree17_split (by decide +kernel) ?_ ?_
            ·
              exact high17Sub47
            ·
              refine checkTree17_split (by decide +kernel) ?_ ?_
              ·
                exact high17Sub48
              ·
                refine checkTree17_split (by decide +kernel) ?_ ?_
                ·
                  exact high17Sub49
                ·
                  refine checkTree17_split (by decide +kernel) ?_ ?_
                  ·
                    exact high17Sub50
                  ·
                    exact high17Sub51
        ·
          refine checkTree17_split (by decide +kernel) ?_ ?_
          ·
            refine checkTree17_split (by decide +kernel) ?_ ?_
            ·
              exact high17Sub52
            ·
              refine checkTree17_split (by decide +kernel) ?_ ?_
              ·
                exact high17Sub53
              ·
                refine checkTree17_split (by decide +kernel) ?_ ?_
                ·
                  exact high17Sub54
                ·
                  exact high17Sub55
          ·
            refine checkTree17_split (by decide +kernel) ?_ ?_
            ·
              refine checkTree17_split (by decide +kernel) ?_ ?_
              ·
                exact high17Sub56
              ·
                refine checkTree17_split (by decide +kernel) ?_ ?_
                ·
                  exact high17Sub57
                ·
                  refine checkTree17_split (by decide +kernel) ?_ ?_
                  ·
                    exact high17Sub58
                  ·
                    refine checkTree17_split (by decide +kernel) ?_ ?_
                    ·
                      exact high17Sub59
                    ·
                      exact high17Sub60
            ·
              refine checkTree17_split (by decide +kernel) ?_ ?_
              ·
                refine checkTree17_split (by decide +kernel) ?_ ?_
                ·
                  exact high17Sub61
                ·
                  refine checkTree17_split (by decide +kernel) ?_ ?_
                  ·
                    exact high17Sub62
                  ·
                    exact high17Sub63
              ·
                refine checkTree17_split (by decide +kernel) ?_ ?_
                ·
                  refine checkTree17_split (by decide +kernel) ?_ ?_
                  ·
                    exact high17Sub64
                  ·
                    exact high17Sub65
                ·
                  refine checkTree17_split (by decide +kernel) ?_ ?_
                  ·
                    exact high17Sub66
                  ·
                    refine checkTree17_split (by decide +kernel) ?_ ?_
                    ·
                      exact high17Sub67
                    ·
                      exact high17Sub68
    ·
      refine checkTree17_split (by decide +kernel) ?_ ?_
      ·
        refine checkTree17_split (by decide +kernel) ?_ ?_
        ·
          refine checkTree17_split (by decide +kernel) ?_ ?_
          ·
            exact high17Sub69
          ·
            refine checkTree17_split (by decide +kernel) ?_ ?_
            ·
              exact high17Sub70
            ·
              refine checkTree17_split (by decide +kernel) ?_ ?_
              ·
                exact high17Sub71
              ·
                refine checkTree17_split (by decide +kernel) ?_ ?_
                ·
                  exact high17Sub72
                ·
                  refine checkTree17_split (by decide +kernel) ?_ ?_
                  ·
                    exact high17Sub73
                  ·
                    refine checkTree17_split (by decide +kernel) ?_ ?_
                    ·
                      exact high17Sub74
                    ·
                      exact high17Sub75
        ·
          refine checkTree17_split (by decide +kernel) ?_ ?_
          ·
            refine checkTree17_split (by decide +kernel) ?_ ?_
            ·
              exact high17Sub76
            ·
              refine checkTree17_split (by decide +kernel) ?_ ?_
              ·
                exact high17Sub77
              ·
                refine checkTree17_split (by decide +kernel) ?_ ?_
                ·
                  exact high17Sub78
                ·
                  refine checkTree17_split (by decide +kernel) ?_ ?_
                  ·
                    exact high17Sub79
                  ·
                    refine checkTree17_split (by decide +kernel) ?_ ?_
                    ·
                      exact high17Sub80
                    ·
                      exact high17Sub81
          ·
            refine checkTree17_split (by decide +kernel) ?_ ?_
            ·
              refine checkTree17_split (by decide +kernel) ?_ ?_
              ·
                exact high17Sub82
              ·
                refine checkTree17_split (by decide +kernel) ?_ ?_
                ·
                  exact high17Sub83
                ·
                  refine checkTree17_split (by decide +kernel) ?_ ?_
                  ·
                    exact high17Sub84
                  ·
                    refine checkTree17_split (by decide +kernel) ?_ ?_
                    ·
                      exact high17Sub85
                    ·
                      exact high17Sub86
            ·
              refine checkTree17_split (by decide +kernel) ?_ ?_
              ·
                refine checkTree17_split (by decide +kernel) ?_ ?_
                ·
                  exact high17Sub87
                ·
                  refine checkTree17_split (by decide +kernel) ?_ ?_
                  ·
                    exact high17Sub88
                  ·
                    refine checkTree17_split (by decide +kernel) ?_ ?_
                    ·
                      exact high17Sub89
                    ·
                      refine checkTree17_split (by decide +kernel) ?_ ?_
                      ·
                        exact high17Sub90
                      ·
                        exact high17Sub91
              ·
                refine checkTree17_split (by decide +kernel) ?_ ?_
                ·
                  refine checkTree17_split (by decide +kernel) ?_ ?_
                  ·
                    exact high17Sub92
                  ·
                    refine checkTree17_split (by decide +kernel) ?_ ?_
                    ·
                      exact high17Sub93
                    ·
                      exact high17Sub94
                ·
                  refine checkTree17_split (by decide +kernel) ?_ ?_
                  ·
                    exact high17Sub95
                  ·
                    refine checkTree17_split (by decide +kernel) ?_ ?_
                    ·
                      exact high17Sub96
                    ·
                      refine checkTree17_split (by decide +kernel) ?_ ?_
                      ·
                        exact high17Sub97
                      ·
                        exact high17Sub98
      ·
        refine checkTree17_split (by decide +kernel) ?_ ?_
        ·
          refine checkTree17_split (by decide +kernel) ?_ ?_
          ·
            refine checkTree17_split (by decide +kernel) ?_ ?_
            ·
              exact high17Sub99
            ·
              refine checkTree17_split (by decide +kernel) ?_ ?_
              ·
                exact high17Sub100
              ·
                refine checkTree17_split (by decide +kernel) ?_ ?_
                ·
                  exact high17Sub101
                ·
                  refine checkTree17_split (by decide +kernel) ?_ ?_
                  ·
                    exact high17Sub102
                  ·
                    refine checkTree17_split (by decide +kernel) ?_ ?_
                    ·
                      exact high17Sub103
                    ·
                      exact high17Sub104
          ·
            refine checkTree17_split (by decide +kernel) ?_ ?_
            ·
              refine checkTree17_split (by decide +kernel) ?_ ?_
              ·
                exact high17Sub105
              ·
                refine checkTree17_split (by decide +kernel) ?_ ?_
                ·
                  exact high17Sub106
                ·
                  refine checkTree17_split (by decide +kernel) ?_ ?_
                  ·
                    exact high17Sub107
                  ·
                    refine checkTree17_split (by decide +kernel) ?_ ?_
                    ·
                      exact high17Sub108
                    ·
                      exact high17Sub109
            ·
              refine checkTree17_split (by decide +kernel) ?_ ?_
              ·
                refine checkTree17_split (by decide +kernel) ?_ ?_
                ·
                  exact high17Sub110
                ·
                  exact high17Sub111
              ·
                refine checkTree17_split (by decide +kernel) ?_ ?_
                ·
                  refine checkTree17_split (by decide +kernel) ?_ ?_
                  ·
                    exact high17Sub112
                  ·
                    exact high17Sub113
                ·
                  refine checkTree17_split (by decide +kernel) ?_ ?_
                  ·
                    exact high17Sub114
                  ·
                    refine checkTree17_split (by decide +kernel) ?_ ?_
                    ·
                      exact high17Sub115
                    ·
                      refine checkTree17_split (by decide +kernel) ?_ ?_
                      ·
                        exact high17Sub116
                      ·
                        exact high17Sub117
        ·
          refine checkTree17_split (by decide +kernel) ?_ ?_
          ·
            refine checkTree17_split (by decide +kernel) ?_ ?_
            ·
              refine checkTree17_split (by decide +kernel) ?_ ?_
              ·
                exact high17Sub118
              ·
                refine checkTree17_split (by decide +kernel) ?_ ?_
                ·
                  exact high17Sub119
                ·
                  refine checkTree17_split (by decide +kernel) ?_ ?_
                  ·
                    exact high17Sub120
                  ·
                    refine checkTree17_split (by decide +kernel) ?_ ?_
                    ·
                      exact high17Sub121
                    ·
                      exact high17Sub122
            ·
              refine checkTree17_split (by decide +kernel) ?_ ?_
              ·
                refine checkTree17_split (by decide +kernel) ?_ ?_
                ·
                  exact high17Sub123
                ·
                  refine checkTree17_split (by decide +kernel) ?_ ?_
                  ·
                    exact high17Sub124
                  ·
                    refine checkTree17_split (by decide +kernel) ?_ ?_
                    ·
                      exact high17Sub125
                    ·
                      exact high17Sub126
              ·
                refine checkTree17_split (by decide +kernel) ?_ ?_
                ·
                  exact high17Sub127
                ·
                  refine checkTree17_split (by decide +kernel) ?_ ?_
                  ·
                    refine checkTree17_split (by decide +kernel) ?_ ?_
                    ·
                      exact high17Sub128
                    ·
                      exact high17Sub129
                  ·
                    refine checkTree17_split (by decide +kernel) ?_ ?_
                    ·
                      exact high17Sub130
                    ·
                      refine checkTree17_split (by decide +kernel) ?_ ?_
                      ·
                        exact high17Sub131
                      ·
                        exact high17Sub132
          ·
            refine checkTree17_split (by decide +kernel) ?_ ?_
            ·
              refine checkTree17_split (by decide +kernel) ?_ ?_
              ·
                refine checkTree17_split (by decide +kernel) ?_ ?_
                ·
                  exact high17Sub133
                ·
                  exact high17Sub134
              ·
                refine checkTree17_split (by decide +kernel) ?_ ?_
                ·
                  refine checkTree17_split (by decide +kernel) ?_ ?_
                  ·
                    exact high17Sub135
                  ·
                    exact high17Sub136
                ·
                  refine checkTree17_split (by decide +kernel) ?_ ?_
                  ·
                    exact high17Sub137
                  ·
                    refine checkTree17_split (by decide +kernel) ?_ ?_
                    ·
                      exact high17Sub138
                    ·
                      exact high17Sub139
            ·
              refine checkTree17_split (by decide +kernel) ?_ ?_
              ·
                refine checkTree17_split (by decide +kernel) ?_ ?_
                ·
                  exact high17Sub140
                ·
                  refine checkTree17_split (by decide +kernel) ?_ ?_
                  ·
                    exact high17Sub141
                  ·
                    refine checkTree17_split (by decide +kernel) ?_ ?_
                    ·
                      exact high17Sub142
                    ·
                      exact high17Sub143
              ·
                refine checkTree17_split (by decide +kernel) ?_ ?_
                ·
                  refine checkTree17_split (by decide +kernel) ?_ ?_
                  ·
                    exact high17Sub144
                  ·
                    refine checkTree17_split (by decide +kernel) ?_ ?_
                    ·
                      exact high17Sub145
                    ·
                      refine checkTree17_split (by decide +kernel) ?_ ?_
                      ·
                        exact high17Sub146
                      ·
                        exact high17Sub147
                ·
                  refine checkTree17_split (by decide +kernel) ?_ ?_
                  ·
                    exact high17Sub148
                  ·
                    refine checkTree17_split (by decide +kernel) ?_ ?_
                    ·
                      exact high17Sub149
                    ·
                      exact high17Sub150

theorem H17_seventeen (A : Finset ℕ)
    (odd : ∀ a ∈ A, 0 < a ∧ a % 2 = 1)
    (h17 : 17 ≤ (support A 1).card) : Goal A :=
  H17_of_tree17 high17Root high17Root_ok A odd h17

#print axioms H17_seventeen
end H17Proof
