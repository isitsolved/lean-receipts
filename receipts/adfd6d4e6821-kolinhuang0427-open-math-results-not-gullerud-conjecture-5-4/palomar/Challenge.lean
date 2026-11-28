module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt adfd6d4e6821; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   OpenMath.Gullerud220108490Conj54.tridiagDet
--   OpenMath.Guo231015207Conj64.RatCongMod
--   OpenMath.Guo231015207Conj64.num4
--   OpenMath.Guo231015207Conj64.den4
--   OpenMath.Guo231015207Conj64.Phi
--   OpenMath.Guo231015207Conj64.num3
--   OpenMath.Guo231015207Conj64.den3
--   OpenMath.Ivanov260708944Conj6.HRep
--   OpenMath.Ivanov260708944Conj6.IsVertex
--   OpenMath.Kallat261040342Ques148.IsTypeII
--   OpenMath.Kallat261040342Ques148.NonConstantMod
--   OpenMath.Kallat261040342Ques148.aPerm
--   OpenMath.Kallat261040342Ques148.IsLeastPeriodMod
--   OpenMath.Kallat261040342Ques148.predictedPeriod
--   OpenMath.Kaul211205316Ques3.IsSimplicial
--   OpenMath.Kaul211205316Ques3.vertexDeg
--   OpenMath.Kaul211205316Ques3.dpColorFun
--   OpenMath.Kaul211205316Ques3.IsCliqueGluing2
--   OpenMath.Lau220814707Conj22.IsShortestOddCycleLen
--   OpenMath.Lau220814707Conj22.localAntimagicChromaticNumber
--   OpenMath.Lau220814707Conj22.lexProd
--   OpenMath.Lau220814707Conj22.chromaticNumber
--   OpenMath.Lau220814707Conj22.natCeilDiv
--   OpenMath.Minac241101768Rem514.IrredFactorsDistinctDegrees
--   OpenMath.Minac241101768Rem514.properMonicDivisors
--   OpenMath.Minac241101768Rem514.gcdGraph
--   OpenMath.Petyuk221014762Conj1.IsWordRepresentable
--   OpenMath.Petyuk221014762Conj1.simplifiedDeBruijn
--   OpenMath.Reyes231016929Conj32.algConnK
--   OpenMath.Bilardi261124099NonlinearMirror.fANF
--   OpenMath.Bilardi261124099NonlinearMirror.fEquiv
--   OpenMath.Bilardi261124099NonlinearMirror.pairXor
--   OpenMath.Bilardi261124099NonlinearMirror.infoExchange
--   OpenMath.Bilardi261124099NonlinearMirror.minLeaves
--   OpenMath.Bilardi261124099NonlinearMirror.fEquiv.symm
--   OpenMath.Bilardi261124099NonlinearMirror.ProtocolTree.Valid
--   OpenMath.Bilardi261124099NonlinearMirror.ProtocolTree
--   OpenMath.Dobson261113347IsingClifford.gateS
--   OpenMath.Dobson261113347IsingClifford.zeta16
--   OpenMath.Dobson261113347IsingClifford.braidGen

theorem OpenMath.Gullerud220108490Conj54.not_gullerud_conjecture_5_4 :
    ¬∀ (n : ℕ),
        1 ≤ n → ∃ E, ∀ (z : ℂ), OpenMath.Gullerud220108490Conj54.tridiagDet n z = ↑(Nat.fib (n + 1)) → E.Mem z := by
  sorry

theorem OpenMath.Guo231015207Conj64.guo_conjecture_6_4 :
    ∀ {n r s : ℕ},
      n % 4 = 1 →
        1 < n →
          1 ≤ s →
            s < r →
              OpenMath.Guo231015207Conj64.RatCongMod (OpenMath.Guo231015207Conj64.num4 n r)
                (OpenMath.Guo231015207Conj64.den4 n r) (OpenMath.Guo231015207Conj64.num4 n s)
                (OpenMath.Guo231015207Conj64.den4 n s) (OpenMath.Guo231015207Conj64.Phi (n ^ s) ^ 2) := by
  sorry

theorem OpenMath.Guo231015207Conj64.guo_conjecture_6_3 :
    ∀ {n r s : ℕ},
      n % 4 = 1 →
        1 < n →
          1 ≤ s →
            s < r →
              OpenMath.Guo231015207Conj64.RatCongMod (OpenMath.Guo231015207Conj64.num3 n r)
                (OpenMath.Guo231015207Conj64.den3 n r) (OpenMath.Guo231015207Conj64.num3 n s)
                (OpenMath.Guo231015207Conj64.den3 n s) (OpenMath.Guo231015207Conj64.Phi (n ^ s) ^ 2) := by
  sorry

theorem OpenMath.Ivanov260708944Conj6.not_ivanov_conjecture_6 :
    ¬∀ (d m : ℕ) (H : OpenMath.Ivanov260708944Conj6.HRep d m),
        4 ≤ d →
          H.IsPrimitive →
            ∀ (V : Finset (Fin d → ℝ)), (∀ v ∈ V, OpenMath.Ivanov260708944Conj6.IsVertex H.poly v) → V.card ≤ 2 ^ d := by
  sorry

theorem OpenMath.Kallat261040342Ques148.not_kallat_question_14_8 :
    ¬∀ (A : Set ℕ) (p e : ℕ),
        OpenMath.Kallat261040342Ques148.IsTypeII A p →
          1 ≤ e →
            OpenMath.Kallat261040342Ques148.NonConstantMod (OpenMath.Kallat261040342Ques148.aPerm A) (p ^ e) →
              OpenMath.Kallat261040342Ques148.IsLeastPeriodMod (OpenMath.Kallat261040342Ques148.aPerm A) (p ^ e)
                (OpenMath.Kallat261040342Ques148.predictedPeriod A p e) := by
  sorry

theorem OpenMath.Kaul211205316Ques3.kaul_question_3_false :
    ∀ (p : ℕ),
      3 ≤ p →
        ∃ V x,
          ∃ (_ : Nonempty V),
            ∃ G v m,
              OpenMath.Kaul211205316Ques3.IsSimplicial G v ∧
                OpenMath.Kaul211205316Ques3.vertexDeg G v = p ∧
                  OpenMath.Kaul211205316Ques3.vertexDeg G v ≤ m ∧
                    (m - OpenMath.Kaul211205316Ques3.vertexDeg G v) *
                        OpenMath.Kaul211205316Ques3.dpColorFun (SimpleGraph.induce {u | u ≠ v} G) m <
                      OpenMath.Kaul211205316Ques3.dpColorFun G m := by
  sorry

theorem OpenMath.Kaul211205316Ques3.kaul_question_2_false :
    ∀ (p : ℕ),
      3 ≤ p →
        ∃ V₁ V₂ V x,
          ∃ (_ : Nonempty V₁),
            ∃ x_2,
              ∃ (_ : Nonempty V₂),
                ∃ x_4 x_5,
                  ∃ (_ : Nonempty V),
                    ∃ G₁ G₂ G m,
                      p ≤ m ∧
                        OpenMath.Kaul211205316Ques3.IsCliqueGluing2 p G₁ G₂ G ∧
                          ↑(OpenMath.Kaul211205316Ques3.dpColorFun G₁ m) * ↑(OpenMath.Kaul211205316Ques3.dpColorFun G₂ m) /
                              ∏ i ∈ Finset.range p, ↑(m - i) <
                            ↑(OpenMath.Kaul211205316Ques3.dpColorFun G m) := by
  sorry

theorem OpenMath.Lau220814707Conj22.not_lau_conjecture_2_2 :
    ¬∀ (p q : ℕ) (G : SimpleGraph (Fin p)) (H : SimpleGraph (Fin q))
        [inst : DecidableRel G.Adj] [inst_1 : DecidableRel H.Adj] (k : ℕ),
        G.Connected →
          H.Connected →
            0 < G.edgeFinset.card →
              0 < H.edgeFinset.card →
                OpenMath.Lau220814707Conj22.IsShortestOddCycleLen G k →
                  (OpenMath.Lau220814707Conj22.localAntimagicChromaticNumber (OpenMath.Lau220814707Conj22.lexProd G H) =
                      OpenMath.Lau220814707Conj22.chromaticNumber G * OpenMath.Lau220814707Conj22.chromaticNumber H ↔
                    OpenMath.Lau220814707Conj22.chromaticNumber G * OpenMath.Lau220814707Conj22.chromaticNumber H =
                      2 * OpenMath.Lau220814707Conj22.chromaticNumber H +
                        OpenMath.Lau220814707Conj22.natCeilDiv (OpenMath.Lau220814707Conj22.chromaticNumber H) k) := by
  sorry

theorem OpenMath.Minac241101768Rem514.not_minac_remark_5_14 :
    ¬∀ (f : Polynomial (ZMod 2)) (hf : f.Monic),
        Squarefree f →
          OpenMath.Minac241101768Rem514.IrredFactorsDistinctDegrees f →
            ∀ (D₁ D₂ : Set (Polynomial (ZMod 2))) (h1 : f ∉ D₁) (h2 : f ∉ D₂),
              D₁ ⊆ OpenMath.Minac241101768Rem514.properMonicDivisors f →
                D₂ ⊆ OpenMath.Minac241101768Rem514.properMonicDivisors f →
                  Nonempty
                      (OpenMath.Minac241101768Rem514.gcdGraph hf D₁ h1 ≃g OpenMath.Minac241101768Rem514.gcdGraph hf D₂ h2) →
                    D₁ = D₂ := by
  sorry

theorem OpenMath.Petyuk221014762Conj1.not_petyuk_conjecture_1 :
    ¬∀ (n k : ℕ),
        4 ≤ n →
          3 ≤ k → ¬OpenMath.Petyuk221014762Conj1.IsWordRepresentable (OpenMath.Petyuk221014762Conj1.simplifiedDeBruijn n k) := by
  sorry

theorem OpenMath.Reyes231016929Conj32.not_reyes_conjecture_3_2 :
    ¬∀ (n : ℕ) (G : SimpleGraph (Fin n))
        [inst : DecidableRel G.Adj],
        G.Connected →
          ∀ (k₁ k₂ : ℕ),
            1 ≤ k₁ →
              k₁ ≤ k₂ →
                k₂ ≤ n / 2 → OpenMath.Reyes231016929Conj32.algConnK G k₁ ≤ OpenMath.Reyes231016929Conj32.algConnK G k₂ := by
  sorry

theorem OpenMath.Bilardi261124099NonlinearMirror.bilardi_interactive_mirror_separation :
    (∀ (p : Fin 4 × Fin 4),
        OpenMath.Bilardi261124099NonlinearMirror.fANF p = OpenMath.Bilardi261124099NonlinearMirror.fEquiv p) ∧
      (¬∀ (p q : Fin 4 × Fin 4),
            OpenMath.Bilardi261124099NonlinearMirror.pairXor
                (OpenMath.Bilardi261124099NonlinearMirror.fEquiv (OpenMath.Bilardi261124099NonlinearMirror.pairXor p q))
                (OpenMath.Bilardi261124099NonlinearMirror.fEquiv (0, 0)) =
              OpenMath.Bilardi261124099NonlinearMirror.pairXor (OpenMath.Bilardi261124099NonlinearMirror.fEquiv p)
                (OpenMath.Bilardi261124099NonlinearMirror.fEquiv q)) ∧
        OpenMath.Bilardi261124099NonlinearMirror.infoExchange ⇑OpenMath.Bilardi261124099NonlinearMirror.fEquiv = 3 ∧
          OpenMath.Bilardi261124099NonlinearMirror.minLeaves ⇑OpenMath.Bilardi261124099NonlinearMirror.fEquiv = 8 ∧
            OpenMath.Bilardi261124099NonlinearMirror.infoExchange ⇑OpenMath.Bilardi261124099NonlinearMirror.fEquiv.symm =
                4 ∧
              OpenMath.Bilardi261124099NonlinearMirror.minLeaves ⇑OpenMath.Bilardi261124099NonlinearMirror.fEquiv.symm = 9 ∧
                (∃ T,
                    OpenMath.Bilardi261124099NonlinearMirror.ProtocolTree.Valid
                        (⇑OpenMath.Bilardi261124099NonlinearMirror.fEquiv) T ∧
                      T.maxBits = 3 ∧ T.depth = 3 ∧ T.activeLeaves = 8 ∧ T.leaves = 8) ∧
                  ∀ (T : OpenMath.Bilardi261124099NonlinearMirror.ProtocolTree (Fin 4) (Fin 4) (Fin 4) (Fin 4)),
                    OpenMath.Bilardi261124099NonlinearMirror.ProtocolTree.Valid
                        (⇑OpenMath.Bilardi261124099NonlinearMirror.fEquiv.symm) T →
                      4 ≤ T.maxBits ∧ 4 ≤ T.depth ∧ 9 ≤ T.activeLeaves ∧ 9 ≤ T.leaves := by
  sorry

theorem OpenMath.Dobson261113347IsingClifford.synthesize_H_CZ_CNOT :
    ∀ {n : ℕ} (j : ℕ) (hj : j + 1 < n),
      have qj := ⟨j, ⋯⟩;
      have qj1 := ⟨j + 1, hj⟩;
      OpenMath.Dobson261113347IsingClifford.gateS qj ∘ₗ
            (OpenMath.Dobson261113347IsingClifford.zeta16 •
                OpenMath.Dobson261113347IsingClifford.braidGen n ⟨2 * j + 1, ⋯⟩) ∘ₗ
              OpenMath.Dobson261113347IsingClifford.gateS qj =
          ((1 + Complex.I) / ↑√2) • OpenMath.Dobson261113347IsingClifford.gateH qj ∧
        (OpenMath.Dobson261113347IsingClifford.opZ qj ∘ₗ OpenMath.Dobson261113347IsingClifford.gateS qj) ∘ₗ
              (OpenMath.Dobson261113347IsingClifford.opZ qj1 ∘ₗ OpenMath.Dobson261113347IsingClifford.gateS qj1) ∘ₗ
                (OpenMath.Dobson261113347IsingClifford.zeta16 •
                  OpenMath.Dobson261113347IsingClifford.braidGen n ⟨2 * j + 2, ⋯⟩) =
            OpenMath.Dobson261113347IsingClifford.gateCZ qj qj1 ∧
          OpenMath.Dobson261113347IsingClifford.gateH qj1 ∘ₗ
              OpenMath.Dobson261113347IsingClifford.gateCZ qj qj1 ∘ₗ OpenMath.Dobson261113347IsingClifford.gateH qj1 =
            OpenMath.Dobson261113347IsingClifford.gateCNOT qj qj1 := by
  sorry

end