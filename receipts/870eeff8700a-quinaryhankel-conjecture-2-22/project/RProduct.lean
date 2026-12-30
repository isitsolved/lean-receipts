import RCore
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Topology.Instances.Int

/-!
# The base-five product and its coefficient law

The infinite product uses the topology of coefficientwise convergence.
No bound on the degree of the multiplier is assumed.
-/
namespace FiveHan

open Filter Polynomial PowerSeries.WithPiTopology
open scoped Topology PowerSeries.WithPiTopology
noncomputable section

/-- The specified representative modulo eight. -/
def target : Polynomial ℤ := 1 - 3*X - X^2 + X^3 + X^4

/-- The factor at scale 5^j in Han's product. -/
def factor (ρ : Polynomial ℤ) (j : ℕ) : PowerSeries ℤ :=
  (↑(expand ℤ (5^j) ρ) : PowerSeries ℤ)

theorem factor_eq (ρ : Polynomial ℤ) (j : ℕ) :
    factor ρ j = (↑(ρ.comp (X ^ (5^j))) : PowerSeries ℤ) := rfl

def truncProd (ρ : Polynomial ℤ) (m : ℕ) : Polynomial ℤ :=
  ∏ j ∈ Finset.range m, expand ℤ (5^j) ρ

def mahler (ρ : Polynomial ℤ) : PowerSeries ℤ := ∏' j : ℕ, factor ρ j

def g (ρ : Polynomial ℤ) (n : ℕ) : ℤ := PowerSeries.coeff n (mahler ρ)

private lemma invisible (ρ : Polynomial ℤ) (h0 : ρ.coeff 0 = 1)
    (j n : ℕ) (h : n < 5^j) (p : Polynomial ℤ) :
    (expand ℤ (5^j) ρ * p).coeff n = p.coeff n := by
  have hpos : 0 < 5^j := by positivity
  rw [coeff_mul, Finset.sum_eq_single (0,n)]
  · simp [coeff_expand hpos, h0]
  · rintro ⟨i,k⟩ hik hne
    have he : i + k = n := Finset.mem_antidiagonal.mp hik
    have hi : i ≠ 0 := fun hi => hne (Prod.ext hi (show k = n by omega))
    have hnd : ¬ 5^j ∣ i := fun hd => by
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hi) hd
      omega
    simp [coeff_expand hpos, hnd]
  · simp

private lemma tail_coeff (ρ : Polynomial ℤ) (h0 : ρ.coeff 0 = 1)
    (n : ℕ) (s : Finset ℕ) (hs : ∀ j ∈ s, n < 5^j) (p : Polynomial ℤ) :
    ((∏ j ∈ s, expand ℤ (5^j) ρ) * p).coeff n = p.coeff n := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have h := hs j (Finset.mem_insert_self j s)
    rw [Finset.prod_insert hj, mul_assoc, invisible ρ h0 j n h]
    exact ih (fun k hk => hs k (Finset.mem_insert_of_mem hk))

private lemma stable_coeff (ρ : Polynomial ℤ) (h0 : ρ.coeff 0 = 1)
    (n m : ℕ) (hm : n < 5^m) (s : Finset ℕ) (hs : Finset.range m ⊆ s) :
    PowerSeries.coeff n (∏ j ∈ s, factor ρ j) = (truncProd ρ m).coeff n := by
  have hp : (∏ j ∈ s, factor ρ j) =
      (↑(∏ j ∈ s, expand ℤ (5^j) ρ) : PowerSeries ℤ) := by
    rw [← coeToPowerSeries.ringHom_apply, map_prod]
    rfl
  rw [hp, coeff_coe, ← Finset.prod_sdiff (f:=fun j => expand ℤ (5^j) ρ) hs]
  apply tail_coeff ρ h0
  intro j hj
  have h := (Finset.mem_sdiff.mp hj).2
  rw [Finset.mem_range] at h
  exact lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide : 0 < 5) (by omega))

private lemma lt_five_pow (n : ℕ) : n < 5^n :=
  lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by decide) n)

private lemma prod_mk (ρ : Polynomial ℤ) (h0 : ρ.coeff 0 = 1) :
    HasProd (factor ρ) (PowerSeries.mk (fun n => (truncProd ρ n).coeff n)) := by
  change Tendsto (fun s : Finset ℕ => ∏ j ∈ s, factor ρ j) atTop
    (𝓝 (PowerSeries.mk (fun n => (truncProd ρ n).coeff n)))
  rw [tendsto_iff_coeff_tendsto]
  intro n
  rw [PowerSeries.coeff_mk]
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨Finset.range n, ?_⟩)
  intro s hs
  exact (stable_coeff ρ h0 n n (lt_five_pow n) s hs).symm

/-- Convergence over all finite subsets of the factors, ordered by inclusion. -/
theorem product_hasProd (ρ : Polynomial ℤ) (h0 : ρ.coeff 0 = 1) :
    HasProd (factor ρ) (mahler ρ) := by
  rw [mahler, (prod_mk ρ h0).tprod_eq]
  exact prod_mk ρ h0

/-- Truncating after m factors preserves all degrees strictly below 5^m. -/
theorem coeff_product (ρ : Polynomial ℤ) (h0 : ρ.coeff 0 = 1)
    (n m : ℕ) (hm : n < 5^m) : g ρ n = (truncProd ρ m).coeff n := by
  rw [g, mahler, (prod_mk ρ h0).tprod_eq, PowerSeries.coeff_mk]
  let s := Finset.range n ∪ Finset.range m
  exact (stable_coeff ρ h0 n n (lt_five_pow n) s Finset.subset_union_left).symm.trans
    (stable_coeff ρ h0 n m hm s Finset.subset_union_right)

private lemma trunc_succ (ρ : Polynomial ℤ) (m : ℕ) :
    truncProd ρ (m+1) = ρ * expand ℤ 5 (truncProd ρ m) := by
  rw [truncProd, Finset.prod_range_succ', truncProd, map_prod, mul_comm ρ]
  simp only [pow_zero, expand_one, pow_succ', expand_expand]

theorem target_coeff (r : ℕ) :
    target.coeff r = if r < 5 then weight r else 0 := by
  simp only [target, coeff_add, coeff_sub, coeff_one, coeff_ofNat_mul, coeff_X, coeff_X_pow,
    weight]
  split_ifs <;> omega

private lemma mul_congr (ρ : Polynomial ℤ)
    (hc : ∀ k, ρ.coeff k ≡ target.coeff k [ZMOD 8]) (q : Polynomial ℤ) (m : ℕ) :
    (ρ*q).coeff m ≡ (target*q).coeff m [ZMOD 8] := by
  rw [coeff_mul, coeff_mul]
  generalize Finset.antidiagonal m = s
  induction s using Finset.induction_on with
  | empty => simp [Int.ModEq]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ((hc i.1).mul_right _).add ih

private lemma target_mul (q : Polynomial ℤ) (k r : ℕ) (hr : r < 5) :
    (target * expand ℤ 5 q).coeff (5*k+r) = weight r * q.coeff k := by
  rw [coeff_mul, Finset.sum_eq_single (r,5*k)]
  · simp [target_coeff, hr, coeff_expand_mul' (by decide : 0 < 5)]
  · rintro ⟨i,j⟩ h hne
    have he : i+j=5*k+r := Finset.mem_antidiagonal.mp h
    by_cases hi : i < 5
    · have hj : ¬ 5 ∣ j := by
        intro hj
        apply hne
        exact Prod.ext (show i=r by omega) (show j=5*k by omega)
      simp [coeff_expand (by decide : 0 < 5), hj]
    · simp [target_coeff, hi]
  · simp [Nat.add_comm]

theorem product_digit (ρ : Polynomial ℤ) (h0 : ρ.coeff 0 = 1)
    (hc : ∀ k, ρ.coeff k ≡ target.coeff k [ZMOD 8]) : DigitLaw (g ρ) := by
  constructor
  · rw [coeff_product ρ h0 0 0 (by decide)]
    simp [truncProd]
  · intro k r hr
    have hk := lt_five_pow k
    rw [coeff_product ρ h0 (5*k+r) (k+1) (by rw [pow_succ]; omega),
        coeff_product ρ h0 k k hk, trunc_succ]
    have h := mul_congr ρ hc (expand ℤ 5 (truncProd ρ k)) (5*k+r)
    rw [target_mul _ k r hr] at h
    exact h

end
end FiveHan
