module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt ca62cee01813; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   OpenMath.Mundhenk11071963Bpl0K40Impl.ASAGAP
--   OpenMath.Mundhenk11071963Bpl0K40Impl.Gadget
--   OpenMath.Mundhenk11071963Bpl0K40Impl.frameRel
--   OpenMath.Mundhenk11071963Bpl0K40Impl.gtTrans
--   OpenMath.Mundhenk11071963Bpl0K40Impl.psi
--   OpenMath.Mundhenk11071963Bpl0K40Impl.Modal0.eval
--   OpenMath.Hospodar2017ConvexNfaComplement.IsSubwordConvex
--   OpenMath.Hospodar2017ConvexNfaComplement.nfaN2.accepts
--   OpenMath.Hospodar2017ConvexNfaComplement.NFA
--   OpenMath.Kullmann11033693Winkler.counterF
--   OpenMath.Kullmann11033693Winkler.clashCount
--   OpenMath.Kullmann11033693Winkler.distK23
--   OpenMath.Kullmann11033693Winkler.reducedDom
--   OpenMath.Jiraskova2011UnionFreeDifference.MNFA
--   OpenMath.Jiraskova2011UnionFreeDifference.nfaK
--   OpenMath.Jiraskova2011UnionFreeDifference.nfaL
--   OpenMath.Dinesh180807199FormulaEnergy.muxFormula
--   OpenMath.Dinesh180807199FormulaEnergy.MuxVar
--   OpenMath.Dinesh180807199FormulaEnergy.Formula.eval
--   OpenMath.Dinesh180807199FormulaEnergy.muxFn
--   OpenMath.Dinesh180807199FormulaEnergy.Formula
--   OpenMath.Kullmann12022600VarsingSingind.IsMU
--   OpenMath.Kullmann12022600VarsingSingind.witEq
--   OpenMath.Kullmann12022600VarsingSingind.witEq.card
--   OpenMath.Kullmann12022600VarsingSingind.varsOf
--   OpenMath.Kullmann12022600VarsingSingind.varSing
--   OpenMath.Kullmann12022600VarsingSingind.IsSingDPSeq
--   OpenMath.Kullmann12022600VarsingSingind.dpStep
--   OpenMath.Gwynne13024421CollapseWrefc.Clause
--   OpenMath.Gwynne13024421CollapseWrefc.SmallClause
--   OpenMath.Gwynne13024421CollapseWrefc.tk
--   OpenMath.Caron170703174Abintc3letters.DFA
--   OpenMath.Caron170703174Abintc3letters.langAbIntC
--   OpenMath.Caron170703174Abinc3letters.DFA
--   OpenMath.Caron170703174Abinc3letters.langABInC
--   OpenMath.Vandenheuvel2013ListColourMixing.Norm3CNF
--   OpenMath.Vandenheuvel2013ListColourMixing.GadgetVert
--   OpenMath.Vandenheuvel2013ListColourMixing.gadgetEdges
--   OpenMath.Vandenheuvel2013ListColourMixing.gadgetGraph
--   OpenMath.Vandenheuvel2013ListColourMixing.ListBound

theorem OpenMath.Mundhenk11071963Bpl0K40Impl.theorem_k40_imp_reduction :
    ∀ {V : Type u_1} [inst : Fintype V]
      (G : OpenMath.Mundhenk11071963Bpl0K40Impl.ASAGAP V),
      (∀ (x y z : V ⊕ OpenMath.Mundhenk11071963Bpl0K40Impl.Gadget),
          OpenMath.Mundhenk11071963Bpl0K40Impl.frameRel G x y →
            OpenMath.Mundhenk11071963Bpl0K40Impl.frameRel G y z → OpenMath.Mundhenk11071963Bpl0K40Impl.frameRel G x z) ∧
        Fintype.card (V ⊕ OpenMath.Mundhenk11071963Bpl0K40Impl.Gadget) = Fintype.card V + 5 ∧
          (OpenMath.Mundhenk11071963Bpl0K40Impl.gtTrans (OpenMath.Mundhenk11071963Bpl0K40Impl.psi G.m)).size ≤
              2 * G.m * G.m + 12 * G.m + 15 ∧
            (OpenMath.Mundhenk11071963Bpl0K40Impl.Modal0.eval (OpenMath.Mundhenk11071963Bpl0K40Impl.frameRel G)
                (OpenMath.Mundhenk11071963Bpl0K40Impl.gtTrans (OpenMath.Mundhenk11071963Bpl0K40Impl.psi G.m)).toModal
                (Sum.inl G.s) ↔
              ¬G.apath G.s) := by
  sorry

theorem OpenMath.Hospodar2017ConvexNfaComplement.theorem_sharpness_n2 :
    OpenMath.Hospodar2017ConvexNfaComplement.IsSubwordConvex
        OpenMath.Hospodar2017ConvexNfaComplement.nfaN2.accepts ∧
      ∀ {k : ℕ} (M : OpenMath.Hospodar2017ConvexNfaComplement.NFA (Fin k) (Fin 3)),
        (∀ (w : List (Fin 3)), M.accepts w ↔ ¬OpenMath.Hospodar2017ConvexNfaComplement.nfaN2.accepts w) → 4 ≤ k := by
  sorry

theorem OpenMath.Kullmann11033693Winkler.theorem_con_winkler_refuted :
    Function.Injective
        OpenMath.Kullmann11033693Winkler.counterF ∧
      (∀ (v : Fin 4),
          (∃ i, OpenMath.Kullmann11033693Winkler.counterF i v = some true) ∧
            ∃ i, OpenMath.Kullmann11033693Winkler.counterF i v = some false) ∧
        (∀ (i j : Fin 5),
            OpenMath.Kullmann11033693Winkler.clashCount (fun x => Bool) (OpenMath.Kullmann11033693Winkler.counterF i)
                (OpenMath.Kullmann11033693Winkler.counterF j) =
              OpenMath.Kullmann11033693Winkler.distK23 i j) ∧
          (∀ (i j : Fin 5),
              i ≠ j →
                1 ≤
                  OpenMath.Kullmann11033693Winkler.clashCount (fun x => Bool) (OpenMath.Kullmann11033693Winkler.counterF i)
                    (OpenMath.Kullmann11033693Winkler.counterF j)) ∧
            (OpenMath.Kullmann11033693Winkler.reducedDom fun x => Bool) = 4 ∧
              (∀ (V : Type) [inst : Fintype V] [DecidableEq V] (D : V → Type) [inst_2 : (v : V) → Fintype (D v)]
                  [inst_3 : (v : V) → DecidableEq (D v)] (H : Fin 5 → (v : V) → Option (D v)),
                  (∀ (i j : Fin 5),
                      OpenMath.Kullmann11033693Winkler.clashCount D (H i) (H j) =
                        OpenMath.Kullmann11033693Winkler.distK23 i j) →
                    4 ≤ OpenMath.Kullmann11033693Winkler.reducedDom D) ∧
                have F0 := {0, 1, 2};
                have V0 := {0, 1};
                F0.card = 3 ∧
                  V0.card = 2 ∧
                    (∀ i ∈ F0, ∀ (v : Fin 4), OpenMath.Kullmann11033693Winkler.counterF i v ≠ none → v ∈ V0) ∧
                      (∀ (i : Fin 5),
                          OpenMath.Kullmann11033693Winkler.counterF i 2 ≠ none ∨
                              OpenMath.Kullmann11033693Winkler.counterF i 3 ≠ none ↔
                            i = 3 ∨ i = 4) ∧
                        OpenMath.Kullmann11033693Winkler.counterF 3 2 = some true ∧
                          OpenMath.Kullmann11033693Winkler.counterF 4 3 = some false := by
  sorry

theorem OpenMath.Jiraskova2011UnionFreeDifference.theorem1_union_free_difference_lower_bound :
    ∀ {Alph : Type u_1}
      [inst : DecidableEq Alph] (a b c : Alph),
      a ≠ b →
        a ≠ c →
          b ≠ c →
            ∀ {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {P : Type u_2} [inst_1 : Fintype P] [inst_2 : DecidableEq P]
              (M : OpenMath.Jiraskova2011UnionFreeDifference.MNFA P Alph),
              (∀ (w : List Alph),
                  M.accepts w ↔
                    (OpenMath.Jiraskova2011UnionFreeDifference.nfaK a b c m hm).accepts w ∧
                      ¬(OpenMath.Jiraskova2011UnionFreeDifference.nfaL a b c n hn).accepts w) →
                m * 2 ^ n ≤ Fintype.card P := by
  sorry

theorem OpenMath.Dinesh180807199FormulaEnergy.theorem2_mux_tightness :
    ∀ (r : ℕ) (hr : 1 ≤ r),
      have F := OpenMath.Dinesh180807199FormulaEnergy.muxFormula r hr;
      have k := 2 ^ r;
      F.constFree ∧
        (∀ (σ : OpenMath.Dinesh180807199FormulaEnergy.MuxVar r → Bool),
            OpenMath.Dinesh180807199FormulaEnergy.Formula.eval σ F = OpenMath.Dinesh180807199FormulaEnergy.muxFn r σ) ∧
          F.leaves = k * k * r + k * r ∧
            (∀ (G : OpenMath.Dinesh180807199FormulaEnergy.Formula (OpenMath.Dinesh180807199FormulaEnergy.MuxVar r)),
                (∀ (σ : OpenMath.Dinesh180807199FormulaEnergy.MuxVar r → Bool),
                    OpenMath.Dinesh180807199FormulaEnergy.Formula.eval σ G =
                      OpenMath.Dinesh180807199FormulaEnergy.muxFn r σ) →
                  k * k * r + r ≤ G.leaves) ∧
              F.energy = 3 * 2 ^ (r - 1) * r + 2 ^ (r - 1) + r - 1 ∧
                ∀ (L : ℕ),
                  k * k * r + r ≤ L →
                    F.energy ^ 2 ≤ 9 * k * k * r * r ∧ F.energy ^ 2 < 9 * L * Nat.log 2 L ∧ k * F.energy ≤ 3 * L := by
  sorry

theorem OpenMath.Kullmann12022600VarsingSingind.theorem_exact_equality_k2 :
    OpenMath.Kullmann12022600VarsingSingind.IsMU
        OpenMath.Kullmann12022600VarsingSingind.witEq ∧
      OpenMath.Kullmann12022600VarsingSingind.witEq.card = 6 ∧
        (OpenMath.Kullmann12022600VarsingSingind.varsOf OpenMath.Kullmann12022600VarsingSingind.witEq).card = 4 ∧
          (OpenMath.Kullmann12022600VarsingSingind.varSing OpenMath.Kullmann12022600VarsingSingind.witEq).card = 1 ∧
            OpenMath.Kullmann12022600VarsingSingind.IsSingDPSeq OpenMath.Kullmann12022600VarsingSingind.witEq [3, 2] ∧
              OpenMath.Kullmann12022600VarsingSingind.varSing
                  (OpenMath.Kullmann12022600VarsingSingind.dpStep
                    (OpenMath.Kullmann12022600VarsingSingind.dpStep OpenMath.Kullmann12022600VarsingSingind.witEq 3) 2) =
                ∅ := by
  sorry

theorem OpenMath.Gwynne13024421CollapseWrefc.tk_size_le :
    ∀ {W : Type u_1} [inst : Fintype W] [inst_1 : DecidableEq W]
      (F : Finset (OpenMath.Gwynne13024421CollapseWrefc.Clause W)) (k : ℕ),
      have n := Fintype.card W;
      have M := Fintype.card (OpenMath.Gwynne13024421CollapseWrefc.SmallClause W k);
      have L := ∑ D ∈ F, Finset.card D;
      M ≤ (2 * n + 1) ^ k ∧
        (OpenMath.Gwynne13024421CollapseWrefc.tk F k).card ≤ F.card + 1 + k * M + M * M * k + M * L + 9 * n * M + M := by
  sorry

theorem OpenMath.Caron170703174Abintc3letters.theorem1_three_letters_necessary_abintc :
    ∀ {Alph : Type u_1}
      [inst : Fintype Alph] [DecidableEq Alph],
      Fintype.card Alph ≤ 2 →
        ∀ {m n p : ℕ},
          2 ≤ m →
            2 ≤ n →
              2 ≤ p →
                1 < m.gcd n →
                  ∀ (A : OpenMath.Caron170703174Abintc3letters.DFA (Fin m) Alph)
                    (B : OpenMath.Caron170703174Abintc3letters.DFA (Fin n) Alph)
                    (C : OpenMath.Caron170703174Abintc3letters.DFA (Fin p) Alph),
                    ∃ Q x M,
                      Fintype.card Q < (m * n - 1) * 2 ^ p + 2 ^ (p - 1) ∧
                        ∀ (w : List Alph),
                          M.accepts w ↔ OpenMath.Caron170703174Abintc3letters.langAbIntC A.accepts B.accepts C.accepts w := by
  sorry

theorem OpenMath.Caron170703174Abinc3letters.theorem1_three_letters_necessary_abinc :
    ∀ {Alph : Type u_1} [inst : Fintype Alph]
      [DecidableEq Alph],
      Fintype.card Alph ≤ 2 →
        ∀ {m n p : ℕ},
          2 ≤ m →
            2 ≤ n →
              2 ≤ p →
                ∀ (A : OpenMath.Caron170703174Abinc3letters.DFA (Fin m) Alph)
                  (B : OpenMath.Caron170703174Abinc3letters.DFA (Fin n) Alph)
                  (C : OpenMath.Caron170703174Abinc3letters.DFA (Fin p) Alph),
                  ∃ Q x M,
                    Fintype.card Q < (m - 1) * 2 ^ (n * p) + 2 ^ (n * p - 1) ∧
                      ∀ (w : List Alph),
                        M.accepts w ↔ OpenMath.Caron170703174Abinc3letters.langABInC A.accepts B.accepts C.accepts w := by
  sorry

theorem OpenMath.Vandenheuvel2013ListColourMixing.main_reduction_theorem :
    ∀ {n m : ℕ}
      (φ : OpenMath.Vandenheuvel2013ListColourMixing.Norm3CNF n m),
      Fintype.card (OpenMath.Vandenheuvel2013ListColourMixing.GadgetVert φ) ≤ n + 4 * m ∧
        (OpenMath.Vandenheuvel2013ListColourMixing.gadgetEdges φ).card ≤ 6 * m ∧
          (OpenMath.Vandenheuvel2013ListColourMixing.gadgetGraph φ).IsBipartite ∧
            (∀ k ≥ 3,
                OpenMath.Vandenheuvel2013ListColourMixing.ListBound (OpenMath.Vandenheuvel2013ListColourMixing.gadgetList φ)
                  k) ∧
              (Nonempty
                    (OpenMath.Vandenheuvel2013ListColourMixing.ListColouring
                      (OpenMath.Vandenheuvel2013ListColourMixing.gadgetGraph φ)
                      (OpenMath.Vandenheuvel2013ListColourMixing.gadgetList φ)) ↔
                  Nonempty (OpenMath.Vandenheuvel2013ListColourMixing.SatAssignment φ)) ∧
                (OpenMath.Vandenheuvel2013ListColourMixing.IsListMixing
                      (OpenMath.Vandenheuvel2013ListColourMixing.gadgetGraph φ)
                      (OpenMath.Vandenheuvel2013ListColourMixing.gadgetList φ) ↔
                    (OpenMath.Vandenheuvel2013ListColourMixing.solutionGraph φ).Connected) ∧
                  ((OpenMath.Vandenheuvel2013ListColourMixing.reconfigGraph
                        (OpenMath.Vandenheuvel2013ListColourMixing.gadgetGraph φ)
                        (OpenMath.Vandenheuvel2013ListColourMixing.gadgetList φ)).NonemptyConnected ↔
                    (OpenMath.Vandenheuvel2013ListColourMixing.solutionGraph φ).NonemptyConnected) := by
  sorry

theorem OpenMath.Margulies13114066PfaffianSwap.theorem44_dangling_wires_impossible :
    ∀ (m : ℕ) (G : Fin 2 → (Fin m → Fin 2) → ℂ)
      (C : (Fin m → Fin 2) → ℂ),
      (∀ (b : Fin 2) (x : Fin m → Fin 2), Odd (↑b + OpenMath.Margulies13114066PfaffianSwap.hammingWeight x) → G b x = 0) →
        (∀ (x : Fin m → Fin 2), ¬OpenMath.Margulies13114066PfaffianSwap.hammingWeight x % 2 = m % 2 → C x = 0) →
          ∀ {c : ℂ},
            c ≠ 0 →
              OpenMath.Margulies13114066PfaffianSwap.contract1 m G C ≠
                  c •
                    Matrix.mulVec OpenMath.Margulies13114066PfaffianSwap.matE OpenMath.Margulies13114066PfaffianSwap.ket1 ∧
                OpenMath.Margulies13114066PfaffianSwap.contract1 m G C ≠
                  c • Matrix.mulVec OpenMath.Margulies13114066PfaffianSwap.matF OpenMath.Margulies13114066PfaffianSwap.ket0 := by
  sorry

end