import HAnswer
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.Topology.Instances.Int

/-! Identification with the infinite product in the topology of coefficientwise convergence. -/
namespace Han
open Polynomial Filter PowerSeries.WithPiTopology
open scoped Topology PowerSeries.WithPiTopology
noncomputable section

private theorem beyond (ρ : ℤ[X]) (h0 : ρ.coeff 0 = 1) (n : ℕ) (s : Finset ℕ)
    (hs : ∀ k ∈ s, n < k) (p : ℤ[X]) :
    ((∏ k ∈ s, expand ℤ (2^k) ρ) * p).coeff n = p.coeff n := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, mul_assoc, mul_comm (expand ℤ (2^i) ρ),
      invisible_factor ρ _ h0 ((hs i (Finset.mem_insert_self i s)).trans Nat.lt_two_pow_self)]
    exact ih (fun k hk => hs k (Finset.mem_insert_of_mem hk))

/-- A formal Mahler product, with all finite subproducts ordered by inclusion. -/
theorem hasProd_mahler (ρ : ℤ[X]) (h0 : ρ.coeff 0 = 1) :
    HasProd (fun k : ℕ => (↑(ρ.comp (X^(2^k))) : PowerSeries ℤ)) (PowerSeries.mk (mahler ρ)) := by
  change Tendsto (fun s : Finset ℕ => ∏ k ∈ s, (↑(ρ.comp (X^(2^k))) : PowerSeries ℤ))
    atTop (𝓝 (PowerSeries.mk (mahler ρ)))
  rw [tendsto_iff_coeff_tendsto]
  simp only [PowerSeries.coeff_mk]
  intro n
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨Finset.range (n+1), ?_⟩)
  intro s hs
  have he : (∏ k ∈ s, (↑(ρ.comp (X^(2^k))) : PowerSeries ℤ)) =
      ↑(∏ k ∈ s, expand ℤ (2^k) ρ) :=
    (map_prod (Polynomial.coeToPowerSeries.ringHom (R:=ℤ)) (fun k => expand ℤ (2^k) ρ) s).symm
  simp only [he, coeff_coe, mahler, truncProd_expand]
  rw [← Finset.prod_sdiff (f := fun k => expand ℤ (2^k) ρ) (show Finset.range (n+1) ⊆ s from hs)]
  symm
  apply beyond ρ h0
  intro k hk
  have h := (Finset.mem_sdiff.mp hk).2
  rw [Finset.mem_range] at h
  omega

def productSeries (ρ : ℤ[X]) : PowerSeries ℤ :=
  ∏' k : ℕ, (↑(ρ.comp (X^(2^k))) : PowerSeries ℤ)

theorem coeff_product (ρ : ℤ[X]) (h0 : ρ.coeff 0 = 1) (n : ℕ) :
    PowerSeries.coeff n (productSeries ρ) = mahler ρ n := by
  rw [productSeries, (hasProd_mahler ρ h0).tprod_eq, PowerSeries.coeff_mk]

/-- The same valuation for the determinant formed directly from the infinite product. -/
theorem product_valuation (ρ : ℤ[X]) (h0 : ρ.coeff 0 = 1)
    (hc : ∀ k, (16:ℤ) ∣ ρ.coeff k - (1-2*X-X^2 : ℤ[X]).coeff k)
    (n : ℕ) (hn : 1 ≤ n) :
    let H := (Matrix.of fun i j : Fin n =>
      PowerSeries.coeff (i.val+j.val+1) (productSeries ρ)).det
    H ≠ 0 ∧ padicValInt 2 H = n + excess n - 2 := by
  simp only [coeff_product ρ h0]
  exact conjecture_2_6 ρ h0 hc n hn

end
end Han
#print axioms Han.hasProd_mahler
#print axioms Han.product_valuation
