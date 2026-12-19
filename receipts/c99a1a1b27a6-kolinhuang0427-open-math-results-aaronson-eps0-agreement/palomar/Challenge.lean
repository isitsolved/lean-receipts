module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt c99a1a1b27a6; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   OpenMath.Aaronson2005Eps0Agreement.gtFun
--   OpenMath.AaronsonDrucker2011QfaRational.CoinQFA.sharpnessQFA.acceptProb
--   OpenMath.MantheyReischuk2005SmoothedBst.heightPerm
--   OpenMath.MantheyReischuk2005SmoothedBst.zig4
--   OpenMath.MantheyReischuk2005SmoothedBst.sort4
--   OpenMath.MantheyReischuk2005SmoothedBst.heightAlter
--   OpenMath.Kullmann2008MatchingLean.K23.Connected
--   OpenMath.Kullmann2008MatchingLean.F_K23.isBoolean
--   OpenMath.Kullmann2008MatchingLean.F_K23.clauseDistinct
--   OpenMath.Kullmann2008MatchingLean.F_K23.isHitting
--   OpenMath.Kullmann2008MatchingLean.F_K23.noPureVars
--   OpenMath.Kullmann2008MatchingLean.F_K23.conflictMatrix
--   OpenMath.Kullmann2008MatchingLean.K23.dist
--   OpenMath.Kullmann2008MatchingLean.F_K23.deficiency
--   OpenMath.Kullmann2008MatchingLean.F_K23.isExact
--   OpenMath.Kullmann2008MatchingLean.F_K23.isMatchingLean
--   OpenMath.BroughCain2016SemilatticeC2.S1Elem
--   OpenMath.BroughCain2016SemilatticeC2.aut1.AutoSemigroup
--   OpenMath.BroughCain2016SemilatticeC2.Q1
--   OpenMath.BroughCain2016SemilatticeC2.B1
--   OpenMath.BroughCain2016SemilatticeC2.SmElem
--   OpenMath.BroughCain2016SemilatticeC2.autM
--   OpenMath.BroughCain2016SemilatticeC2.Qm
--   OpenMath.BroughCain2016SemilatticeC2.Bm
--   OpenMath.BroughCain2016SemilatticeC2.Qm.q0
--   OpenMath.Wilmott2008BinomialPeriod.wilmottSeq
--   OpenMath.Bauland2009PureGL0.L0Op
--   OpenMath.Bauland2009PureGL0.BTerm.occCount
--   OpenMath.Bauland2009PureGL0.BTerm.eval
--   OpenMath.PitassiSegerlind2007LsPlus.liftPoint
--   OpenMath.PitassiSegerlind2007LsPlus.p_nm
--   OpenMath.PitassiSegerlind2007LsPlus.NPlusIter
--   OpenMath.PitassiSegerlind2007LsPlus.homCone
--   OpenMath.PitassiSegerlind2007LsPlus.I_nm
--   OpenMath.PitassiSegerlind2007LsPlus.homEval
--   OpenMath.PitassiSegerlind2007LsPlus.targetC
--   OpenMath.PitassiSegerlind2007LsPlus.LSPlusDeriv
--   OpenMath.PitassiSegerlind2007LsPlus.AffIneq
--   OpenMath.PitassiSegerlind2007LsPlus.Var
--   OpenMath.PitassiSegerlind2007LsPlus.N0CutWitness

theorem OpenMath.Aaronson2005Eps0Agreement.aaronson_eps0_agreement_upper_bound :
    ∀ {n : ℕ},
      1 ≤ n →
        ∀ (D : Fin (2 ^ n) → Fin (2 ^ n) → ℝ),
          (∀ (x y : Fin (2 ^ n)), 0 < D x y) →
            ∃ P,
              (∀ (x y : Fin (2 ^ n)), (P.tr x y).length = n + 1) ∧
                P.achievesEps0 D OpenMath.Aaronson2005Eps0Agreement.gtFun 0 := by
  sorry

theorem OpenMath.AaronsonDrucker2011QfaRational.CoinQFA.sharpness_three_state_qfa :
    OpenMath.AaronsonDrucker2011QfaRational.CoinQFA.sharpnessQFA.acceptProb
          0 =
        0 ∧
      OpenMath.AaronsonDrucker2011QfaRational.CoinQFA.sharpnessQFA.acceptProb 1 = 0 ∧
        ∀ p ∈ Set.Ioo 0 1, OpenMath.AaronsonDrucker2011QfaRational.CoinQFA.sharpnessQFA.acceptProb p = 1 := by
  sorry

theorem OpenMath.MantheyReischuk2005SmoothedBst.manthey_reischuk_n4_disproof :
    ∀ (p : ℝ),
      OpenMath.MantheyReischuk2005SmoothedBst.heightPerm p OpenMath.MantheyReischuk2005SmoothedBst.zig4 -
            OpenMath.MantheyReischuk2005SmoothedBst.heightPerm p OpenMath.MantheyReischuk2005SmoothedBst.sort4 =
          p ^ 2 * (1 - p) * (3 - p) / 6 ∧
        OpenMath.MantheyReischuk2005SmoothedBst.heightAlter (1 / 2) (9 / 2) p OpenMath.MantheyReischuk2005SmoothedBst.zig4 -
              OpenMath.MantheyReischuk2005SmoothedBst.heightAlter (1 / 2) (9 / 2) p
                OpenMath.MantheyReischuk2005SmoothedBst.sort4 =
            p * (1 - p) * (2 - p) / 8 ∧
          OpenMath.MantheyReischuk2005SmoothedBst.heightAlter 0 5 p OpenMath.MantheyReischuk2005SmoothedBst.zig4 -
                OpenMath.MantheyReischuk2005SmoothedBst.heightAlter 0 5 p OpenMath.MantheyReischuk2005SmoothedBst.sort4 =
              2 * p ^ 2 * (1 - p) * (2 - p) / 25 ∧
            (0 < p →
              p < 1 →
                OpenMath.MantheyReischuk2005SmoothedBst.heightPerm p OpenMath.MantheyReischuk2005SmoothedBst.sort4 <
                    OpenMath.MantheyReischuk2005SmoothedBst.heightPerm p OpenMath.MantheyReischuk2005SmoothedBst.zig4 ∧
                  OpenMath.MantheyReischuk2005SmoothedBst.heightAlter (1 / 2) (9 / 2) p
                        OpenMath.MantheyReischuk2005SmoothedBst.sort4 <
                      OpenMath.MantheyReischuk2005SmoothedBst.heightAlter (1 / 2) (9 / 2) p
                        OpenMath.MantheyReischuk2005SmoothedBst.zig4 ∧
                    OpenMath.MantheyReischuk2005SmoothedBst.heightAlter 0 5 p
                        OpenMath.MantheyReischuk2005SmoothedBst.sort4 <
                      OpenMath.MantheyReischuk2005SmoothedBst.heightAlter 0 5 p
                        OpenMath.MantheyReischuk2005SmoothedBst.zig4) := by
  sorry

theorem OpenMath.Kullmann2008MatchingLean.kullmann_conj83_disproof :
    OpenMath.Kullmann2008MatchingLean.K23.Connected ∧
      OpenMath.Kullmann2008MatchingLean.F_K23.isBoolean ∧
        OpenMath.Kullmann2008MatchingLean.F_K23.clauseDistinct ∧
          OpenMath.Kullmann2008MatchingLean.F_K23.isHitting ∧
            OpenMath.Kullmann2008MatchingLean.F_K23.noPureVars ∧
              (∀ (i j : Fin 5),
                  OpenMath.Kullmann2008MatchingLean.F_K23.conflictMatrix i j =
                    OpenMath.Kullmann2008MatchingLean.K23.dist i j) ∧
                OpenMath.Kullmann2008MatchingLean.F_K23.deficiency = 1 ∧
                  OpenMath.Kullmann2008MatchingLean.F_K23.isExact ∧ ¬OpenMath.Kullmann2008MatchingLean.F_K23.isMatchingLean := by
  sorry

theorem OpenMath.BroughCain2016SemilatticeC2.brough_cain_both_conjectures_disproved :
    (Nonempty
          (OpenMath.BroughCain2016SemilatticeC2.S1Elem ≃* OpenMath.BroughCain2016SemilatticeC2.aut1.AutoSemigroup) ∧
        Fintype.card OpenMath.BroughCain2016SemilatticeC2.Q1 = 4 ∧
          Fintype.card OpenMath.BroughCain2016SemilatticeC2.B1 = 5) ∧
      ∀ (m : ℕ) (hm : 2 ≤ m),
        Nonempty
            (OpenMath.BroughCain2016SemilatticeC2.SmElem m ≃*
              (OpenMath.BroughCain2016SemilatticeC2.autM m hm).AutoSemigroup) ∧
          Fintype.card (OpenMath.BroughCain2016SemilatticeC2.Qm m) = m + 2 ∧
            Fintype.card (OpenMath.BroughCain2016SemilatticeC2.Bm m) = 2 * m + 2 ∧
              ∀ (α : List (OpenMath.BroughCain2016SemilatticeC2.Bm m)),
                (OpenMath.BroughCain2016SemilatticeC2.autM m hm).actState OpenMath.BroughCain2016SemilatticeC2.Qm.q0 α = α := by
  sorry

theorem OpenMath.Wilmott2008BinomialPeriod.wilmott_exact_minimal_period :
    ∀ {p m : ℕ},
      Nat.Prime p →
        1 ≤ m →
          have q := p ^ m;
          have T := p ^ (m - 1) * (p ^ (2 * m) - 1);
          0 < T ∧
            (∀ (j : ℕ),
                ↑(OpenMath.Wilmott2008BinomialPeriod.wilmottSeq q (j + T)) =
                  ↑(OpenMath.Wilmott2008BinomialPeriod.wilmottSeq q j)) ∧
              ∀ (d : ℕ),
                (∀ (j : ℕ),
                    ↑(OpenMath.Wilmott2008BinomialPeriod.wilmottSeq q (j + d)) =
                      ↑(OpenMath.Wilmott2008BinomialPeriod.wilmottSeq q j)) →
                  T ∣ d := by
  sorry

theorem OpenMath.Bauland2009PureGL0.readOnce_xor_of_clone_L0 :
    ∀ (B : Set OpenMath.Bauland2009PureGL0.L0Op),
      (∃ h ∈ B, 2 ≤ h.mask.card) →
        (∃ f ∈ B, Even f.mask.card) →
          ∃ g,
            OpenMath.Bauland2009PureGL0.BTerm.occCount 0 g = 1 ∧
              OpenMath.Bauland2009PureGL0.BTerm.occCount 1 g = 1 ∧
                ∀ (x y v : Bool), OpenMath.Bauland2009PureGL0.BTerm.eval x y v g = (x ^^ y) := by
  sorry

theorem OpenMath.PitassiSegerlind2007LsPlus.pitassi_segerlind_tr07_107_disproof :
    ∀ (m : ℕ),
      1 ≤ m →
        OpenMath.PitassiSegerlind2007LsPlus.liftPoint (OpenMath.PitassiSegerlind2007LsPlus.p_nm (m + 2) m) ∈
            OpenMath.PitassiSegerlind2007LsPlus.NPlusIter (m - 1)
              (OpenMath.PitassiSegerlind2007LsPlus.homCone (OpenMath.PitassiSegerlind2007LsPlus.I_nm (m + 2) m)) ∧
          OpenMath.PitassiSegerlind2007LsPlus.homEval (OpenMath.PitassiSegerlind2007LsPlus.targetC (m + 2) m)
                (OpenMath.PitassiSegerlind2007LsPlus.liftPoint (OpenMath.PitassiSegerlind2007LsPlus.p_nm (m + 2) m)) <
              0 ∧
            ¬OpenMath.PitassiSegerlind2007LsPlus.LSPlusDeriv (OpenMath.PitassiSegerlind2007LsPlus.I_nm (m + 2) m) (m - 1)
                  (OpenMath.PitassiSegerlind2007LsPlus.targetC (m + 2) m) ∧
              (∀ (h : OpenMath.PitassiSegerlind2007LsPlus.AffIneq (OpenMath.PitassiSegerlind2007LsPlus.Var (m + 2) m)),
                  OpenMath.PitassiSegerlind2007LsPlus.homEval h
                        (OpenMath.PitassiSegerlind2007LsPlus.liftPoint
                          (OpenMath.PitassiSegerlind2007LsPlus.p_nm (m + 2) m)) <
                      0 →
                    ¬OpenMath.PitassiSegerlind2007LsPlus.LSPlusDeriv (OpenMath.PitassiSegerlind2007LsPlus.I_nm (m + 2) m)
                        (m - 1) h) ∧
                (∀ (ε : ℝ),
                    0 < ε →
                      Nonempty
                          (OpenMath.PitassiSegerlind2007LsPlus.N0CutWitness
                            (OpenMath.PitassiSegerlind2007LsPlus.I_nm (m + 2) m ∪
                              {OpenMath.PitassiSegerlind2007LsPlus.ineqNegC (m + 2) m ε})
                            (OpenMath.PitassiSegerlind2007LsPlus.botIneq
                              (OpenMath.PitassiSegerlind2007LsPlus.Var (m + 2) m))) ∧
                        OpenMath.PitassiSegerlind2007LsPlus.LSPlusDeriv
                          (OpenMath.PitassiSegerlind2007LsPlus.I_nm (m + 2) m ∪
                            {OpenMath.PitassiSegerlind2007LsPlus.ineqNegC (m + 2) m ε})
                          1
                          (OpenMath.PitassiSegerlind2007LsPlus.botIneq
                            (OpenMath.PitassiSegerlind2007LsPlus.Var (m + 2) m))) ∧
                  ∃ d,
                    d.cutNodes = m + 3 ∧
                      d.rank = m + 3 ∧
                        d.totalLiftedTerms = 2 * (m + 1) + (m + 2) * (m + 5) / 2 ∧
                          OpenMath.PitassiSegerlind2007LsPlus.TreeLS0Deriv.coeffsBoundedBy (max 1 (↑m - 1)) d ∧
                            OpenMath.PitassiSegerlind2007LsPlus.LSPlusDeriv
                              (OpenMath.PitassiSegerlind2007LsPlus.I_nm (m + 2) m) (m + 3)
                              (OpenMath.PitassiSegerlind2007LsPlus.targetC (m + 2) m) := by
  sorry

theorem OpenMath.Spmh2002RomK2Swap.evalSwap_mct_bijective :
    ∀ {k : ℕ}
      (C : OpenMath.Spmh2002RomK2Swap.SwapCircuit (OpenMath.Spmh2002RomK2Swap.mctLibrary k)),
      Function.Bijective (OpenMath.Spmh2002RomK2Swap.evalSwap C) := by
  sorry

theorem OpenMath.Yspw2005PValuedToffoli.yspwExtendedGroup_eq_alternating_of_mod_four_eq_one :
    ∀ (p n : ℕ) (hp : 3 ≤ p)
      (h4 : p % 4 = 1),
      2 ≤ n →
        OpenMath.Yspw2005PValuedToffoli.yspwExtendedGroup p n = alternatingGroup (OpenMath.Yspw2005PValuedToffoli.State p n) := by
  sorry

theorem OpenMath.BussJohannsen2017SLinearOrd.theorem3_ajpu_sLinearRefutation :
    ∀ (n : ℕ),
      4 ≤ n →
        ∀ (ρ : OpenMath.BussJohannsen2017SLinearOrd.AJPUGuard n),
          ∃ d, ↑d.inferences ≤ 8 * ↑n ^ 3 - 34 * ↑n ^ 2 + 60 * ↑n + 4 ∧ d.inferences ≤ 8 * n ^ 3 := by
  sorry

theorem OpenMath.Goldberg150604882PathFollowing.theorem2_ppad_lexScan :
    ∀ {m n₀ k : ℕ} (hn₀ : 1 ≤ n₀) (hk_m : m + 2 ≤ k)
      (hk_n₀ : n₀ ≤ k) (R_X : List Bool → Bool) (I₀ : OpenMath.Goldberg150604882PathFollowing.EoLInstance n₀),
      I₀.valid0 →
        ∀ (g₀ : Fin (2 ^ n₀) → List Bool),
          (∀ (u : Fin (2 ^ n₀)), I₀.isSol u → R_X (g₀ u) = true ∧ (g₀ u).length ≤ m) →
            have F := OpenMath.Goldberg150604882PathFollowing.ppadLexScanEoL m hn₀ hk_n₀ R_X I₀;
            F.valid0 ∧
              (∀ (y : Fin (2 ^ (k + 2))),
                  F.isSol y →
                    R_X (OpenMath.Goldberg150604882PathFollowing.ppadGMap g₀ y) = true ∧
                      (OpenMath.Goldberg150604882PathFollowing.ppadGMap g₀ y).length ≤ m) ∧
                ∃ sStar,
                  ∃ (hsLen : sStar.length ≤ m),
                    R_X sStar = true ∧
                      (∀ (s : List Bool),
                          R_X s = true →
                            s.length ≤ m → sStar = s ∨ OpenMath.Goldberg150604882PathFollowing.ShortlexLt sStar s) ∧
                        have wStar := ⟨OpenMath.Goldberg150604882PathFollowing.shortlexEncode sStar, ⋯⟩;
                        F.follow (2 * ↑wStar) = OpenMath.Goldberg150604882PathFollowing.encodeTri false false wStar ∧
                          F.IsPathSink (OpenMath.Goldberg150604882PathFollowing.encodeTri false false wStar) ∧
                            OpenMath.Goldberg150604882PathFollowing.ppadGMap g₀
                                  (OpenMath.Goldberg150604882PathFollowing.encodeTri false false wStar) =
                                sStar ∧
                              OpenMath.Goldberg150604882PathFollowing.binSearch
                                  (OpenMath.Goldberg150604882PathFollowing.prefixOracle
                                    (OpenMath.Goldberg150604882PathFollowing.ppadIsSolIndex m R_X))
                                  1 (2 ^ (m + 1) - 1) (m + 1) =
                                ↑wStar := by
  sorry

end