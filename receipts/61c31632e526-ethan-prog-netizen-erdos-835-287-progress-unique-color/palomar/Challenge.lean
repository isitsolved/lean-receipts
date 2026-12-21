module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 61c31632e526; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   ErdosProgress.Erdos835.KSet
--   ErdosProgress.Erdos835.ValidColoring
--   ErdosProgress.Erdos835.colorIncidence
--   ErdosProgress.Erdos835.kCompl
--   ErdosProgress.Erdos835.ColoringAut
--   ErdosProgress.Erdos835.invCount

theorem ErdosProgress.Erdos835.unique_color_extension :
    ∀ {k : ℕ} (hk : 1 ≤ k)
      {c : ErdosProgress.Erdos835.KSet k → Fin (k + 1)},
      ErdosProgress.Erdos835.ValidColoring k c →
        ∀ (T : Finset (Fin (2 * k))) (hT : T.card = k - 1) (i : Fin (k + 1)), ∃! x, ∃ (hx : x ∉ T), c ⟨insert x T, ⋯⟩ = i := by
  sorry

theorem ErdosProgress.Erdos835.balanced_incidence :
    ∀ {k : ℕ},
      1 ≤ k →
        ∀ {c : ErdosProgress.Erdos835.KSet k → Fin (k + 1)},
          ErdosProgress.Erdos835.ValidColoring k c →
            ∀ (i : Fin (k + 1)) (U : Finset (Fin (2 * k))),
              U.card < k → (k + 1) * ErdosProgress.Erdos835.colorIncidence c i U = (2 * k - U.card).choose (k - U.card) := by
  sorry

theorem ErdosProgress.Erdos835.complement_closure :
    ∀ {k : ℕ},
      2 ≤ k →
        Even k →
          ∀ {c : ErdosProgress.Erdos835.KSet k → Fin (k + 1)},
            ErdosProgress.Erdos835.ValidColoring k c →
              ∀ (B : ErdosProgress.Erdos835.KSet k), c (ErdosProgress.Erdos835.kCompl B) = c B := by
  sorry

theorem ErdosProgress.Erdos835.hereditary_derivation :
    ∀ {k r : ℕ} (hr : r < k)
      {c : ErdosProgress.Erdos835.KSet k → Fin (k + 1)},
      ErdosProgress.Erdos835.ValidColoring k c →
        ∀ (R : Finset (Fin (2 * k))) (hR : R.card = r) (T : Finset (Fin (2 * k))) (hTdisj : Disjoint R T)
          (hT : T.card = k - 1 - r) (i : Fin (k + 1)), ∃! x, ∃ (hx : x ∉ R ∪ T), c ⟨insert x (R ∪ T), ⋯⟩ = i := by
  sorry

theorem ErdosProgress.Erdos835.validColoring_even :
    ∀ {k : ℕ},
      3 ≤ k → ∀ {c : ErdosProgress.Erdos835.KSet k → Fin (k + 1)}, ErdosProgress.Erdos835.ValidColoring k c → Even k := by
  sorry

theorem ErdosProgress.Erdos835.equivariant_star_fixed_points :
    ∀ {k : ℕ},
      1 ≤ k →
        ∀ {c : ErdosProgress.Erdos835.KSet k → Fin (k + 1)},
          ErdosProgress.Erdos835.ValidColoring k c →
            ∀ (A : ErdosProgress.Erdos835.ColoringAut c) (T : Finset (Fin (2 * k))),
              T.card = k - 1 →
                Finset.map (Equiv.toEmbedding A.g) T = T → {x ∈ Finset.univ \ T | A.g x = x}.card = {i | A.π i = i}.card := by
  sorry

theorem ErdosProgress.Erdos835.symmetry_J2r_reduction :
    ∀ {k r₀ : ℕ},
      1 ≤ r₀ →
        r₀ ≤ k →
          ∀ {c : ErdosProgress.Erdos835.KSet k → Fin (k + 1)},
            ErdosProgress.Erdos835.ValidColoring k c →
              ∀ (A : ErdosProgress.Erdos835.ColoringAut c),
                {x | A.g x = x}.card = 2 * r₀ →
                  {i | A.π i = i}.card = r₀ + 1 →
                    ∀ (M : Finset (Fin (2 * k))),
                      M.card = k - r₀ →
                        Finset.map (Equiv.toEmbedding A.g) M = M →
                          Disjoint M {x | A.g x = x} → ∃ c', ErdosProgress.Erdos835.ValidColoring r₀ c' := by
  sorry

theorem ErdosProgress.Erdos835.no_symmetry_odd_r0 :
    ∀ {k r₀ : ℕ},
      3 ≤ r₀ →
        Odd r₀ →
          r₀ ≤ k →
            ∀ {c : ErdosProgress.Erdos835.KSet k → Fin (k + 1)},
              ErdosProgress.Erdos835.ValidColoring k c →
                ∀ (A : ErdosProgress.Erdos835.ColoringAut c),
                  {x | A.g x = x}.card = 2 * r₀ →
                    {i | A.π i = i}.card = r₀ + 1 →
                      ∀ (M : Finset (Fin (2 * k))),
                        M.card = k - r₀ → Finset.map (Equiv.toEmbedding A.g) M = M → Disjoint M {x | A.g x = x} → False := by
  sorry

theorem ErdosProgress.Erdos835.modular_invariant_extension_bound :
    ∀ {k q : ℕ},
      1 ≤ k →
        Nat.Prime q →
          ∀ {c : ErdosProgress.Erdos835.KSet k → Fin (k + 1)},
            ErdosProgress.Erdos835.ValidColoring k c →
              ∀ (A : ErdosProgress.Erdos835.ColoringAut c),
                A.g ^ q = 1 →
                  ∀ (U : Finset (Fin (2 * k))),
                    U.card < k →
                      Finset.map (Equiv.toEmbedding A.g) U = U →
                        ∀ (i₀ : Fin (k + 1)),
                          {i | A.π i = i}.card * (ErdosProgress.Erdos835.colorIncidence c i₀ U % q) ≤
                            ErdosProgress.Erdos835.invCount A.g U := by
  sorry

theorem ErdosProgress.Erdos835.lucas_divisibility_core :
    ∀ {q m r₀ t d : ℕ},
      Nat.Prime q →
        r₀ < q →
          t < q →
            (m + t).choose t < q →
              (m * q + r₀ + 1) * d = ((m + t) * q + r₀).choose (t * q) →
                (r₀ + 1) * (d % q) ≤ (m + t).choose t → r₀ + 1 ∣ (m + t).choose t := by
  sorry

theorem ErdosProgress.Erdos835.lucas_divisibility_obstruction :
    ∀ {k q m r₀ t : ℕ},
      Nat.Prime q →
        1 ≤ m →
          1 ≤ r₀ →
            r₀ < q →
              1 ≤ t →
                t ≤ m →
                  t < q →
                    k = m * q + r₀ →
                      (m + t).choose t < q →
                        ∀ {c : ErdosProgress.Erdos835.KSet k → Fin (k + 1)},
                          ErdosProgress.Erdos835.ValidColoring k c →
                            ∀ (A : ErdosProgress.Erdos835.ColoringAut c),
                              A.g ^ q = 1 →
                                {i | A.π i = i}.card = r₀ + 1 →
                                  ∀ (U : Finset (Fin (2 * k))),
                                    U.card = (m - t) * q + r₀ →
                                      Finset.map (Equiv.toEmbedding A.g) U = U →
                                        ErdosProgress.Erdos835.invCount A.g U = (m + t).choose t → r₀ + 1 ∣ (m + t).choose t := by
  sorry

theorem ErdosProgress.Erdos835.no_aut_p_eq_4q_add_3 :
    ∀ {q : ℕ},
      Nat.Prime q →
        7 ≤ q →
          ∀ {c : ErdosProgress.Erdos835.KSet (4 * q + 2) → Fin (4 * q + 2 + 1)},
            ErdosProgress.Erdos835.ValidColoring (4 * q + 2) c →
              ∀ (A : ErdosProgress.Erdos835.ColoringAut c),
                A.g ^ q = 1 →
                  {i | A.π i = i}.card = 3 →
                    ∀ (U : Finset (Fin (2 * (4 * q + 2)))),
                      U.card = 3 * q + 2 →
                        Finset.map (Equiv.toEmbedding A.g) U = U → ErdosProgress.Erdos835.invCount A.g U = 5 → False := by
  sorry

theorem ErdosProgress.Erdos835.no_aut_four_cycles_r0_ge_3 :
    ∀ {k q r₀ : ℕ},
      Nat.Prime q →
        3 ≤ r₀ →
          r₀ < q →
            k = 2 * q + r₀ →
              ∀ {c : ErdosProgress.Erdos835.KSet k → Fin (k + 1)},
                ErdosProgress.Erdos835.ValidColoring k c →
                  ∀ (A : ErdosProgress.Erdos835.ColoringAut c),
                    A.g ^ q = 1 →
                      {i | A.π i = i}.card = r₀ + 1 →
                        ∀ (U : Finset (Fin (2 * k))),
                          U.card = q + r₀ →
                            Finset.map (Equiv.toEmbedding A.g) U = U → ErdosProgress.Erdos835.invCount A.g U = 3 → False := by
  sorry

theorem ErdosProgress.Erdos835.no_aut_f2_m_mod4_eq_1 :
    ∀ {k q m : ℕ},
      Nat.Prime q →
        5 ≤ m →
          m % 4 = 1 →
            (m + 2).choose 2 < q →
              k = m * q + 1 →
                ∀ {c : ErdosProgress.Erdos835.KSet k → Fin (k + 1)},
                  ErdosProgress.Erdos835.ValidColoring k c →
                    ∀ (A : ErdosProgress.Erdos835.ColoringAut c),
                      A.g ^ q = 1 →
                        {i | A.π i = i}.card = 2 →
                          ∀ (U : Finset (Fin (2 * k))),
                            U.card = (m - 2) * q + 1 →
                              Finset.map (Equiv.toEmbedding A.g) U = U →
                                ErdosProgress.Erdos835.invCount A.g U = (m + 2).choose 2 → False := by
  sorry

end