module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 8fbf4cbaebf4; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   ProductLayers.activeCount
--   ProductLayers.profileCost
--   ProductLayers.target

theorem ProductLayers.profile_layer_formula :
    ∀ (rs : List ℕ),
      List.Pairwise (fun x1 x2 => x1 ≥ x2) rs →
        ∀ (M : ℕ),
          (∀ r ∈ rs, r ≤ M) → ∑ h ∈ Finset.range M, (ProductLayers.activeCount h rs - 1) = ProductLayers.profileCost rs := by
  sorry

theorem ProductLayers.counted_lower_bound :
    ∀ (rs : List ℕ),
      List.Pairwise (fun x1 x2 => x1 ≥ x2) rs →
        (∀ r ∈ rs, 0 < r) →
          ∀ (M : ℕ),
            (∀ r ∈ rs, r ≤ M) →
              ∀ (counts : ℕ → ℕ),
                (∀ h < M, ProductLayers.activeCount h rs ≤ counts h + 1) →
                  ProductLayers.target rs.sum ≤ ∑ h ∈ Finset.range M, counts h := by
  sorry

theorem ProductLayers.strict_barycentre_cut :
    ∀ {u k : ℕ}, 0 < u → u < k → k * (2 ^ u - 1) < u * (2 ^ k - 1) := by
  sorry

theorem ProductLayers.profile_lower_bound :
    ∀ (rs : List ℕ),
      (∀ r ∈ rs, 0 < r) → ProductLayers.target rs.sum ≤ ProductLayers.profileCost rs := by
  sorry

theorem ProductLayers.profile_equality :
    ∀ (r : ℕ) (rs : List ℕ),
      0 < r →
        (∀ s ∈ rs, 0 < s) →
          (ProductLayers.profileCost (r :: rs) = ProductLayers.target (r + rs.sum) ↔
            r = 1 ∧ rs = [] ∨ rs = [1] ∨ rs = [1, 1]) := by
  sorry

theorem ProductLayers.prefix_injective :
    ∀ {d : ℕ} (r : Fin d → ℕ) (P : (i : Fin d) → Fin (r i + 1) → Fin d → ℕ),
      (∀ (i : Fin d) (n : Fin (r i + 1)), ∀ j < i, P i n j = 0) →
        (∀ (i : Fin d), StrictMono fun n => P i n i) → Function.Injective fun z j => ∑ i, P i (z i) j := by
  sorry

theorem ProductLayers.layer_product :
    ∀ {ι : Type u_1} [inst : Fintype ι] (d y : ι → ℕ) (M : ℕ),
      (∀ (i : ι), d i ≤ M) → (∏ h ∈ Finset.range M, ∏ i, if h < d i then y i else 1) = ∏ i, y i ^ d i := by
  sorry

theorem ProductLayers.layer_count :
    ∀ {ι : Type u_1} [inst : Fintype ι] (cost : ι → ℕ) (M : ℕ),
      (∀ (i : ι), cost i ≤ M) → (∑ h ∈ Finset.range M, ∑ i, if h < cost i then 1 else 0) = ∑ i, cost i := by
  sorry

theorem ProductLayers.main_dimensions :
    ∀ (r : ℕ),
      ProductLayers.target (r + 2) = r ^ 2 + 3 * (r + 1) ∧
        ProductLayers.profileCost [r, 1, 1] = ProductLayers.target (r + 2) ∧
          ProductLayers.profileCost [r + 1, 1] = ProductLayers.target (r + 2) := by
  sorry

end