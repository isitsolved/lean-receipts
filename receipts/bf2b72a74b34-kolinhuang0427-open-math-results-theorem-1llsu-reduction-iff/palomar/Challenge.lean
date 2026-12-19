module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt bf2b72a74b34; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   OpenMath.Ghr95B32OneLLSU.NandCircuit
--   OpenMath.Ghr95B32OneLLSU.reduceCircuit
--   OpenMath.Ghr95B32OneLLSU.IsSemiUnifiable
--   OpenMath.GajardoMoreira10121332TimeSymmetricCa.IsRadiusCA
--   OpenMath.GajardoMoreira10121332TimeSymmetricCa.P
--   OpenMath.GajardoMoreira10121332TimeSymmetricCa.F
--   OpenMath.GajardoMoreira10121332TimeSymmetricCa.H
--   OpenMath.GajardoMoreira10121332TimeSymmetricCa.G
--   OpenMath.GajardoMoreira10121332TimeSymmetricCa.Config
--   OpenMath.GajardoMoreira10121332TimeSymmetricCa.FEquiv
--   OpenMath.GajardoMoreira10121332TimeSymmetricCa.shift
--   OpenMath.GajardoMoreira10121332TimeSymmetricCa.FInv
--   OpenMath.GajardoMoreira10121332TimeSymmetricCa.FixPos
--   OpenMath.GajardoMoreira10121332TimeSymmetricCa.FixPer
--   OpenMath.GajardoMoreira10121332TimeSymmetricCa.FixNeg
--   OpenMath.Volkov250815655BinaryEulerianLb.dA
--   OpenMath.Volkov250815655BinaryEulerianLb.dB
--   OpenMath.Volkov250815655BinaryEulerianLb.evalWord
--   OpenMath.Volkov250815655BinaryEulerianLb.resetWord
--   OpenMath.Kullmann14080629MaxVdegNs.ClauseSet
--   OpenMath.Kullmann14080629MaxVdegNs.IsMU'
--   OpenMath.Kullmann14080629MaxVdegNs.varsOf
--   OpenMath.Kullmann14080629MaxVdegNs.maxvdeg
--   OpenMath.Kullmann14080629MaxVdegNs.varDeg
--   OpenMath.Kullmann14080629MaxVdegNs.Fk
--   OpenMath.Kullmann14080629MaxVdegNs.IsVMU
--   OpenMath.Kullmann14080629MaxVdegNs.litDeg
--   OpenMath.Kullmann14080629ElimLit.c3
--   OpenMath.Kullmann14080629ElimLit.F0
--   OpenMath.Kullmann14080629ElimLit.IsMU
--   OpenMath.Kullmann14080629ElimLit.IsSMU
--   OpenMath.Kullmann14080629ExtrSed.IsUHIT
--   OpenMath.Kullmann14080629ExtrSed.Fs
--   OpenMath.Kullmann14080629ExtrSed.IsSMU
--   OpenMath.Kullmann14080629ExtrSed.IsMU
--   OpenMath.Kullmann14080629ExtrSed.IsVMU
--   OpenMath.Kullmann14080629ExtrSed.varsOf
--   OpenMath.Kullmann14080629ExtrSed.deficiency
--   OpenMath.Kullmann14080629ExtrSed.minVarDeg
--   OpenMath.Kullmann14080629ExtrSed.subDeficiency

theorem OpenMath.Ghr95B32OneLLSU.theorem_1llsu_reduction_iff :
    ∀ (C : OpenMath.Ghr95B32OneLLSU.NandCircuit),
      (OpenMath.Ghr95B32OneLLSU.reduceCircuit C).1.IsLinear ∧
        (OpenMath.Ghr95B32OneLLSU.reduceCircuit C).1.size ≤ 78 * C.n + 3 ∧
          (OpenMath.Ghr95B32OneLLSU.IsSemiUnifiable (OpenMath.Ghr95B32OneLLSU.reduceCircuit C).1
              (OpenMath.Ghr95B32OneLLSU.reduceCircuit C).2 ↔
            C.output = true) := by
  sorry

theorem OpenMath.GajardoMoreira10121332TimeSymmetricCa.theorem_gajardo_moreira_disproof :
    (OpenMath.GajardoMoreira10121332TimeSymmetricCa.IsRadiusCA
          1 OpenMath.GajardoMoreira10121332TimeSymmetricCa.P₁ ∧
        OpenMath.GajardoMoreira10121332TimeSymmetricCa.IsRadiusCA 1 OpenMath.GajardoMoreira10121332TimeSymmetricCa.P₂ ∧
          OpenMath.GajardoMoreira10121332TimeSymmetricCa.IsRadiusCA 2 OpenMath.GajardoMoreira10121332TimeSymmetricCa.F) ∧
      (OpenMath.GajardoMoreira10121332TimeSymmetricCa.IsRadiusCA 1 OpenMath.GajardoMoreira10121332TimeSymmetricCa.H₁ ∧
          OpenMath.GajardoMoreira10121332TimeSymmetricCa.IsRadiusCA 1 OpenMath.GajardoMoreira10121332TimeSymmetricCa.G₁ ∧
            OpenMath.GajardoMoreira10121332TimeSymmetricCa.IsRadiusCA 1 OpenMath.GajardoMoreira10121332TimeSymmetricCa.H₂ ∧
              OpenMath.GajardoMoreira10121332TimeSymmetricCa.IsRadiusCA 1
                OpenMath.GajardoMoreira10121332TimeSymmetricCa.G₂) ∧
        (∀ (c : OpenMath.GajardoMoreira10121332TimeSymmetricCa.Config),
            OpenMath.GajardoMoreira10121332TimeSymmetricCa.H₁ (OpenMath.GajardoMoreira10121332TimeSymmetricCa.H₁ c) = c ∧
              OpenMath.GajardoMoreira10121332TimeSymmetricCa.G₁ (OpenMath.GajardoMoreira10121332TimeSymmetricCa.G₁ c) = c ∧
                OpenMath.GajardoMoreira10121332TimeSymmetricCa.H₂ (OpenMath.GajardoMoreira10121332TimeSymmetricCa.H₂ c) =
                    c ∧
                  OpenMath.GajardoMoreira10121332TimeSymmetricCa.G₂ (OpenMath.GajardoMoreira10121332TimeSymmetricCa.G₂ c) =
                    c) ∧
          (∀ (c : OpenMath.GajardoMoreira10121332TimeSymmetricCa.Config),
              OpenMath.GajardoMoreira10121332TimeSymmetricCa.P₁ c =
                  OpenMath.GajardoMoreira10121332TimeSymmetricCa.G₁ (OpenMath.GajardoMoreira10121332TimeSymmetricCa.H₁ c) ∧
                OpenMath.GajardoMoreira10121332TimeSymmetricCa.P₂ c =
                    OpenMath.GajardoMoreira10121332TimeSymmetricCa.G₂
                      (OpenMath.GajardoMoreira10121332TimeSymmetricCa.H₂ c) ∧
                  OpenMath.GajardoMoreira10121332TimeSymmetricCa.F c =
                      OpenMath.GajardoMoreira10121332TimeSymmetricCa.P₁
                        (OpenMath.GajardoMoreira10121332TimeSymmetricCa.P₂ c) ∧
                    OpenMath.GajardoMoreira10121332TimeSymmetricCa.H₁
                          (OpenMath.GajardoMoreira10121332TimeSymmetricCa.P₁
                            (OpenMath.GajardoMoreira10121332TimeSymmetricCa.H₁ c)) =
                        OpenMath.GajardoMoreira10121332TimeSymmetricCa.P₁Inv c ∧
                      OpenMath.GajardoMoreira10121332TimeSymmetricCa.H₂
                          (OpenMath.GajardoMoreira10121332TimeSymmetricCa.P₂
                            (OpenMath.GajardoMoreira10121332TimeSymmetricCa.H₂ c)) =
                        OpenMath.GajardoMoreira10121332TimeSymmetricCa.P₂Inv c) ∧
            (∀ (M : Type) [inst : Group M] (h : Equiv.Perm OpenMath.GajardoMoreira10121332TimeSymmetricCa.Config →* M),
                (∀ (x : M), x * x = 1 → x = 1) → h OpenMath.GajardoMoreira10121332TimeSymmetricCa.FEquiv = 1) ∧
              (∀
                  (H :
                    OpenMath.GajardoMoreira10121332TimeSymmetricCa.Config ≃
                      OpenMath.GajardoMoreira10121332TimeSymmetricCa.Config),
                  (∀ (c : OpenMath.GajardoMoreira10121332TimeSymmetricCa.Config),
                      H (OpenMath.GajardoMoreira10121332TimeSymmetricCa.shift c) =
                        OpenMath.GajardoMoreira10121332TimeSymmetricCa.shift (H c)) →
                    ¬∀ (c : OpenMath.GajardoMoreira10121332TimeSymmetricCa.Config),
                        H (OpenMath.GajardoMoreira10121332TimeSymmetricCa.F (H.symm c)) =
                          OpenMath.GajardoMoreira10121332TimeSymmetricCa.FInv c) ∧
                (∀ (m : ℕ),
                    1 ≤ m →
                      Nat.card
                            ↑(OpenMath.GajardoMoreira10121332TimeSymmetricCa.FixPos ∩
                                OpenMath.GajardoMoreira10121332TimeSymmetricCa.FixPer (3 * m)) =
                          2 ^ (3 * m + 6) ∧
                        Nat.card ↑OpenMath.GajardoMoreira10121332TimeSymmetricCa.FixNeg = 64) ∧
                  ∀ (c : OpenMath.GajardoM := by
  sorry

theorem OpenMath.Volkov250815655BinaryEulerianLb.theorem_volkov_binary_eulerian_exact :
    ∀ {k : ℕ} (hk : 2 ≤ k),
      (∀ (q : Fin (2 * k + 1)),
          {i | OpenMath.Volkov250815655BinaryEulerianLb.dA k i = q}.card +
              {i | OpenMath.Volkov250815655BinaryEulerianLb.dB k hk i = q}.card =
            2) ∧
        (∀ (p q : Fin (2 * k + 1)), ∃ w, OpenMath.Volkov250815655BinaryEulerianLb.evalWord k hk p w = q) ∧
          ((OpenMath.Volkov250815655BinaryEulerianLb.resetWord k).length = 2 * k ^ 2 + 2 * k - 2 ∧
              2 * (OpenMath.Volkov250815655BinaryEulerianLb.resetWord k).length = (2 * k + 1) ^ 2 - 5 ∧
                ∀ (p : Fin (2 * k + 1)),
                  OpenMath.Volkov250815655BinaryEulerianLb.evalWord k hk p
                      (OpenMath.Volkov250815655BinaryEulerianLb.resetWord k) =
                    ⟨1, ⋯⟩) ∧
            ∀ (w : List Bool) (q : Fin (2 * k + 1)),
              (∀ (p : Fin (2 * k + 1)), OpenMath.Volkov250815655BinaryEulerianLb.evalWord k hk p w = q) →
                2 * k ^ 2 + 2 * k - 2 ≤ w.length := by
  sorry

theorem OpenMath.Kullmann14080629MaxVdegNs.theorem_kullmann_maxvdegns_exact :
    (∀ {V : Type u_1} [inst : DecidableEq V]
        (F : OpenMath.Kullmann14080629MaxVdegNs.ClauseSet V),
        OpenMath.Kullmann14080629MaxVdegNs.IsMU' F →
          (OpenMath.Kullmann14080629MaxVdegNs.varsOf F).Nonempty →
            4 ≤ OpenMath.Kullmann14080629MaxVdegNs.maxvdeg F ∧
              ∀ v ∈ OpenMath.Kullmann14080629MaxVdegNs.varsOf F, 4 ≤ OpenMath.Kullmann14080629MaxVdegNs.varDeg F v) ∧
      ∀ (k : ℕ),
        2 ≤ k →
          OpenMath.Kullmann14080629MaxVdegNs.IsMU' (OpenMath.Kullmann14080629MaxVdegNs.Fk k) ∧
            OpenMath.Kullmann14080629MaxVdegNs.IsVMU (OpenMath.Kullmann14080629MaxVdegNs.Fk k) ∧
              (OpenMath.Kullmann14080629MaxVdegNs.varsOf (OpenMath.Kullmann14080629MaxVdegNs.Fk k)).card = 2 * k - 2 ∧
                Finset.card (OpenMath.Kullmann14080629MaxVdegNs.Fk k) = 3 * k - 2 ∧
                  Finset.card (OpenMath.Kullmann14080629MaxVdegNs.Fk k) -
                        (OpenMath.Kullmann14080629MaxVdegNs.varsOf (OpenMath.Kullmann14080629MaxVdegNs.Fk k)).card =
                      k ∧
                    OpenMath.Kullmann14080629MaxVdegNs.maxvdeg (OpenMath.Kullmann14080629MaxVdegNs.Fk k) = 4 ∧
                      ∀ (v : Fin (2 * (k - 1))),
                        OpenMath.Kullmann14080629MaxVdegNs.litDeg (OpenMath.Kullmann14080629MaxVdegNs.Fk k)
                              { var := v, pos := true } =
                            2 ∧
                          OpenMath.Kullmann14080629MaxVdegNs.litDeg (OpenMath.Kullmann14080629MaxVdegNs.Fk k)
                                { var := v, pos := false } =
                              2 ∧
                            OpenMath.Kullmann14080629MaxVdegNs.varDeg (OpenMath.Kullmann14080629MaxVdegNs.Fk k) v = 4 := by
  sorry

theorem OpenMath.Kullmann14080629ElimLit.remark1_saturation_essential :
    have x := { var := 3, pos := true };
    have C' := Finset.erase OpenMath.Kullmann14080629ElimLit.c3 x;
    have F0' := insert C' (Finset.erase OpenMath.Kullmann14080629ElimLit.F0 OpenMath.Kullmann14080629ElimLit.c3);
    OpenMath.Kullmann14080629ElimLit.IsMU OpenMath.Kullmann14080629ElimLit.F0 ∧
      ¬OpenMath.Kullmann14080629ElimLit.IsSMU OpenMath.Kullmann14080629ElimLit.F0 ∧
        OpenMath.Kullmann14080629ElimLit.c3 ∈ OpenMath.Kullmann14080629ElimLit.F0 ∧
          x ∈ OpenMath.Kullmann14080629ElimLit.c3 ∧
            (¬∃ D ∈ Finset.erase OpenMath.Kullmann14080629ElimLit.F0 OpenMath.Kullmann14080629ElimLit.c3, C' ⊂ D) ∧
              ¬OpenMath.Kullmann14080629ElimLit.IsMU F0' := by
  sorry

theorem OpenMath.Kullmann14080629ExtrSed.corollary2_extrSED_infinite_family :
    ∀ (s : ℕ),
      OpenMath.Kullmann14080629ExtrSed.IsUHIT (OpenMath.Kullmann14080629ExtrSed.Fs s) ∧
        OpenMath.Kullmann14080629ExtrSed.IsSMU (OpenMath.Kullmann14080629ExtrSed.Fs s) ∧
          OpenMath.Kullmann14080629ExtrSed.IsMU (OpenMath.Kullmann14080629ExtrSed.Fs s) ∧
            OpenMath.Kullmann14080629ExtrSed.IsVMU (OpenMath.Kullmann14080629ExtrSed.Fs s) ∧
              (OpenMath.Kullmann14080629ExtrSed.varsOf (OpenMath.Kullmann14080629ExtrSed.Fs s)).card = 5 + s ∧
                Finset.card (OpenMath.Kullmann14080629ExtrSed.Fs s) = 11 + s ∧
                  OpenMath.Kullmann14080629ExtrSed.deficiency (OpenMath.Kullmann14080629ExtrSed.Fs s) = 6 ∧
                    OpenMath.Kullmann14080629ExtrSed.minVarDeg (OpenMath.Kullmann14080629ExtrSed.Fs s) ⋯ = 8 ∧
                      (OpenMath.Kullmann14080629ExtrSed.subDeficiency (OpenMath.Kullmann14080629ExtrSed.Fs s)
                              (OpenMath.Kullmann14080629ExtrSed.witnessU s) =
                            5 ∧
                          ∀ (U : Finset (Fin (5 + s))),
                            U.Nonempty →
                              5 ≤
                                OpenMath.Kullmann14080629ExtrSed.subDeficiency (OpenMath.Kullmann14080629ExtrSed.Fs s) U) ∧
                        ¬OpenMath.Kullmann14080629ExtrSed.IsSED (OpenMath.Kullmann14080629ExtrSed.Fs s) := by
  sorry

theorem OpenMath.Volkov250815655A8NoInvolutions.corollary_all_n_ge_7 :
    ∀ (n : ℕ),
      7 ≤ n →
        ∃ m r,
          ∃ (hm : 3 ≤ m),
            m % 2 = 1 ∧
              r ≤ 3 ∧
                Fintype.card (OpenMath.Volkov250815655A8NoInvolutions.PaddedState m r) = n ∧
                  (∀ (q : OpenMath.Volkov250815655A8NoInvolutions.PaddedState m r) (w : List Bool),
                      OpenMath.Volkov250815655A8NoInvolutions.paddedEval m r ⋯ q (w ++ w) = q →
                        OpenMath.Volkov250815655A8NoInvolutions.paddedEval m r ⋯ q w = q) ∧
                    (∃ w,
                        ∀ (q : OpenMath.Volkov250815655A8NoInvolutions.PaddedState m r),
                          OpenMath.Volkov250815655A8NoInvolutions.paddedEval m r ⋯ q w =
                            Sum.inl OpenMath.Volkov250815655A8NoInvolutions.State.sink) ∧
                      (∀ (w : List Bool) (q₀ : OpenMath.Volkov250815655A8NoInvolutions.PaddedState m r),
                          (∀ (q : OpenMath.Volkov250815655A8NoInvolutions.PaddedState m r),
                              OpenMath.Volkov250815655A8NoInvolutions.paddedEval m r ⋯ q w = q₀) →
                            m * m + 2 * m - 1 ≤ w.length) ∧
                        n * n ≤ 4 * (m * m + 2 * m - 1) + 4 * n + 4 ∧ n + n / 2 - 2 < m * m + 2 * m - 1 := by
  sorry

theorem OpenMath.PhcomO6DisjunctiveDb.theorem2_hardness_reduction :
    ∀ {m n : ℕ}
      (ψ : List (OpenMath.PhcomO6DisjunctiveDb.Clause3 m n)),
      (OpenMath.PhcomO6DisjunctiveDb.redDB ψ).sat Finset.univ ∧
        ((∀ (α : Fin m → Bool), ∃ β, OpenMath.PhcomO6DisjunctiveDb.evalCNF3 ψ α β) ↔
            OpenMath.PhcomO6DisjunctiveDb.GCWAEntails (OpenMath.PhcomO6DisjunctiveDb.redDB ψ).sat fun M =>
              OpenMath.PhcomO6DisjunctiveDb.RedVar.w ∉ M) ∧
          ((∀ (α : Fin m → Bool), ∃ β, OpenMath.PhcomO6DisjunctiveDb.evalCNF3 ψ α β) ↔
            OpenMath.PhcomO6DisjunctiveDb.EGCWAEntails (OpenMath.PhcomO6DisjunctiveDb.redDB ψ).sat fun M =>
              OpenMath.PhcomO6DisjunctiveDb.RedVar.w ∉ M) := by
  sorry

theorem OpenMath.PhcomGt10GeneralizedNodeDeletion.theorem1_gap_preservation :
    ∀ {m l g : ℕ}
      (C : OpenMath.PhcomGt10GeneralizedNodeDeletion.CoNondetCircuit m l g),
      C.IsNonemptyMonotone →
        ∀ (k α : ℕ),
          ∃ V' x x_1 F' r',
            2 ≤ r' ∧
              r' ≤ m + g + 1 ∧
                Fintype.card V' < 4 * (m + g) ^ 2 ∧
                  F'.DiamLeTwo ∧
                    (OpenMath.PhcomGt10GeneralizedNodeDeletion.MMWWOptLe C k ↔
                        OpenMath.PhcomGt10GeneralizedNodeDeletion.GNDOptLe F' r' k) ∧
                      (¬OpenMath.PhcomGt10GeneralizedNodeDeletion.MMWWOptLe C (k * α) ↔
                        ¬OpenMath.PhcomGt10GeneralizedNodeDeletion.GNDOptLe F' r' (k * α)) := by
  sorry

theorem OpenMath.PhcomAn3BooleanComponentLength.no_gadget_lbit_threshold :
    ∀ {ε : ℝ},
      0 < ε →
        ε < 1 →
          ∃ s,
            8 ≤ s ∧
              ↑(OpenMath.PhcomAn3BooleanComponentLength.encBitLen s
                      (OpenMath.PhcomAn3BooleanComponentLength.noGadgetFormula s) (2 ^ s)) ^
                  (1 - ε) <
                ↑s := by
  sorry

theorem OpenMath.Volkov250815655A7SmallRank.corollary3_pin_log_class :
    ∀ (n : ℕ) (hn : 4 ≤ n),
      have r := 1 + Nat.log 2 n;
      ∃ k,
        ∃ (hr : 2 ≤ r) (hk : 1 ≤ k) (hmn : k * r + 1 ≤ n),
          2 ^ (r - 1) ≤ n ∧
            n < 2 ^ r ∧
              (Finset.image (fun j => OpenMath.Volkov250815655A7SmallRank.stepB r k n hr hk hmn j false) Finset.univ).card =
                  r ∧
                (∃ w,
                    w.length = (r - 1) * (k * r + 1) + 1 ∧
                      ∀ (j : Fin n), OpenMath.Volkov250815655A7SmallRank.evalB r k n hr hk hmn j w = ⟨0, ⋯⟩) ∧
                  ∀ (w : List Bool) (q₀ : Fin n),
                    (∀ (j : Fin n), OpenMath.Volkov250815655A7SmallRank.evalB r k n hr hk hmn j w = q₀) →
                      (r - 1) * (k * r + 1) + 1 ≤ w.length := by
  sorry

theorem OpenMath.Fremont13042639AffineReachZ.theorem_fremont_end_to_end :
    ∀ {Q0 : Type u_1} {Alph : Type u_2}
      [inst : Fintype Q0] [DecidableEq Q0] [inst_2 : Fintype Alph] [DecidableEq Alph],
      2 ≤ Fintype.card Alph →
        ∀ (M : OpenMath.Fremont13042639AffineReachZ.DetLBA Q0 Alph) (w : Fin M.L0 → Alph),
          ∃ k x y Ffin,
            have F := ↑Ffin;
            have L := max M.L0 2;
            have mBound := ((Fintype.card Q0 + 2) * L + 1) * L;
            4 ≤ k ∧
              2 ^ k < 2 * (Fintype.card Alph + 1) * (mBound + 2) ∧
                Ffin.card ≤ mBound * Fintype.card Alph * mBound * Fintype.card Alph ∧
                  0 ≤ x ∧
                    x < ↑mBound * (2 ^ k) ^ L ∧
                      0 ≤ y ∧
                        y < ↑mBound * (2 ^ k) ^ L ∧
                          x ≠ y ∧
                            (∀ f ∈ F,
                                f.a = 2 ^ k ∧
                                  (OpenMath.Fremont13042639AffineReachZ.affineToUTMat f).det = 2 ^ k ∧
                                    |f.b| ≤ ↑(mBound + 2) * (2 ^ k) ^ (L + 1)) ∧
                              (M.Accepts w ↔ OpenMath.Fremont13042639AffineReachZ.ReachNPos F x y) ∧
                                (M.Accepts w ↔ OpenMath.Fremont13042639AffineReachZ.ReachN F x y) ∧
                                  (M.Accepts w ↔ OpenMath.Fremont13042639AffineReachZ.ReachZPos F x y) ∧
                                    (M.Accepts w ↔ OpenMath.Fremont13042639AffineReachZ.ReachZ F x y) ∧
                                      (M.Accepts w ↔ OpenMath.Fremont13042639AffineReachZ.UTMatReachPos F x y) := by
  sorry

end