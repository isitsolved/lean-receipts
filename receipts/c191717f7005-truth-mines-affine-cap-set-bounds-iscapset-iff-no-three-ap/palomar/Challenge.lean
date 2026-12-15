module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt c191717f7005; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   AffineCapSetBounds.TernarySpace
--   AffineCapSetBounds.IsCapSet
--   AffineCapSetBounds.HasCap
--   AffineCapSetBounds.IsProjectiveCap
--   AffineCapSetBounds.simultaneousBound
--   AffineCapSetBounds.earlyGains
--   AffineCapSetBounds.productDim
--   AffineCapSetBounds.tableProduct
--   AffineCapSetBounds.secantTable
--   AffineCapSetBounds.hillCap
--   AffineCapSetBounds.hillCap.card
--   AffineCapSetBounds.dot6

theorem AffineCapSetBounds.isCapSet_iff_no_three_ap :
    ∀ {d : ℕ} (S : Finset (AffineCapSetBounds.TernarySpace d)),
      AffineCapSetBounds.IsCapSet S ↔ ∀ x ∈ S, ∀ (v : AffineCapSetBounds.TernarySpace d), v ≠ 0 → x + v ∈ S → x + 2 • v ∉ S := by
  sorry

theorem AffineCapSetBounds.cap7 :
    AffineCapSetBounds.HasCap 7 236 := by
  sorry

theorem AffineCapSetBounds.cap8 :
    AffineCapSetBounds.HasCap 8 512 := by
  sorry

theorem AffineCapSetBounds.cap13 :
    AffineCapSetBounds.HasCap 13 27776 := by
  sorry

theorem AffineCapSetBounds.cap15 :
    AffineCapSetBounds.HasCap 15 129792 := by
  sorry

theorem AffineCapSetBounds.cap16_symmetric :
    ∃ S, AffineCapSetBounds.IsCapSet S ∧ S.card = 296192 ∧ 0 ∉ S ∧ ∀ x ∈ S, -x ∈ S := by
  sorry

theorem AffineCapSetBounds.cap21 :
    AffineCapSetBounds.HasCap 21 15698944 := by
  sorry

theorem AffineCapSetBounds.cap22_symmetric :
    ∃ S, AffineCapSetBounds.IsCapSet S ∧ S.card = 35840000 ∧ 0 ∉ S ∧ ∀ x ∈ S, -x ∈ S := by
  sorry

theorem AffineCapSetBounds.projective21 :
    ∃ R, AffineCapSetBounds.IsProjectiveCap R ∧ R.card = 17920000 := by
  sorry

theorem AffineCapSetBounds.hasCap_simultaneousBound :
    ∀ {n : ℕ},
      21 ≤ n → AffineCapSetBounds.HasCap n (AffineCapSetBounds.simultaneousBound n) := by
  sorry

theorem AffineCapSetBounds.cap32_and_cap37 :
    AffineCapSetBounds.HasCap 32 91884617728 ∧
      AffineCapSetBounds.simultaneousBound 32 < 91884617728 ∧
        AffineCapSetBounds.HasCap 37 4813098057728 ∧ AffineCapSetBounds.simultaneousBound 37 < 4813098057728 := by
  sorry

theorem AffineCapSetBounds.simultaneousBound_growth :
    (∀ {n : ℕ},
        159 ≤ n → 5513 ^ n < 2500 ^ n * AffineCapSetBounds.simultaneousBound n) ∧
      2500 ^ 158 * AffineCapSetBounds.simultaneousBound 158 < 5513 ^ 158 := by
  sorry

theorem AffineCapSetBounds.beats_secant_products :
    ∀ {n : ℕ},
      n ∈ AffineCapSetBounds.earlyGains ∨ 135 ≤ n →
        ∃ S,
          AffineCapSetBounds.IsCapSet S ∧
            S.card = AffineCapSetBounds.simultaneousBound n ∧
              ∀ (dims : List (Fin 22)),
                AffineCapSetBounds.productDim dims = n →
                  AffineCapSetBounds.tableProduct AffineCapSetBounds.secantTable dims < S.card := by
  sorry

theorem AffineCapSetBounds.last_secant_product_exception :
    ∃ dims,
      AffineCapSetBounds.productDim dims = 134 ∧
        AffineCapSetBounds.simultaneousBound 134 < AffineCapSetBounds.tableProduct AffineCapSetBounds.secantTable dims := by
  sorry

theorem AffineCapSetBounds.hillCap_isCapSet_and_card :
    AffineCapSetBounds.IsCapSet AffineCapSetBounds.hillCap ∧
      AffineCapSetBounds.hillCap.card = 112 := by
  sorry

theorem AffineCapSetBounds.hillCap_affine_reflectionLift_le_512 :
    ∀
      {L : AffineCapSetBounds.TernarySpace 6 → AffineCapSetBounds.TernarySpace 6},
      L 0 = 0 →
        (∀ (x y : AffineCapSetBounds.TernarySpace 6), L (x + y) = L x + L y) →
          ∀ {b u v : AffineCapSetBounds.TernarySpace 6} {d₁ d₂ : ZMod 3},
            Set.InjOn (fun x => L x + b) ↑AffineCapSetBounds.hillCap →
              Finset.image (fun x => L x + b) AffineCapSetBounds.hillCap = AffineCapSetBounds.hillCap →
                u ≠ 0 →
                  (∀ (c : ZMod 3), v ≠ fun i => c * u i) →
                    (∀ (x : AffineCapSetBounds.TernarySpace 6),
                        L x + b = x → AffineCapSetBounds.dot6 u x = d₁ ∧ AffineCapSetBounds.dot6 v x = d₂) →
                      b = 0 ∧
                        4 * (AffineCapSetBounds.hillCap.card + {x ∈ AffineCapSetBounds.hillCap | L x + b = x}.card) ≤ 512 := by
  sorry

end