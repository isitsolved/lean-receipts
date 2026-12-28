import StairMoments
import StairCritical

/-! The stable edge series as an identity in every coefficient.
For the coefficient at degree n, take any cutoff L ≥ n. Factors
of the Euler product at higher degree have constant term 1 and
all omitted geometric-series monomials have degree > n.
-/

namespace Stair
open Finset PowerSeries
noncomputable section
set_option maxHeartbeats 4500000

def stableSeries : ℤ⟦X⟧ := PowerSeries.mk (fun n => (count4 n:ℤ))
def euler (L : ℕ) : ℤ⟦X⟧ := ∏ j ∈ range L, (1-X^(j+1))^4
def geom (L : ℕ) : ℤ⟦X⟧ := ∑ j ∈ range L, X^(j+1)
def evenGeom (L : ℕ) : ℤ⟦X⟧ := ∑ j ∈ range L, (X^(j+1))^2

theorem key_denom (L : ℕ) : denom (keys L) = euler L := by
  rw [denom,keys,prod_product]
  simp [Pigment,euler,Finset.prod_pow]

theorem key_first (L : ℕ) : first (keys L) = 4*geom L := by
  rw [first,keys,sum_product]
  simp [Pigment,geom,nsmul_eq_mul]

theorem key_second (L : ℕ) : second (keys L) = 4*evenGeom L := by
  rw [second,keys,sum_product]
  simp [Pigment,evenGeom,nsmul_eq_mul]

theorem full_slice (n L : ℕ) (hn : n ≤ L) : slice (keys L) n = univ := by
  apply eq_univ_of_forall
  intro x
  rw [mem_slice]
  intro u hu
  have he := (mem_product.mp (mem_filter.mp hu).1).2
  rw [mem_range,x.property.2] at he
  exact mem_product.mpr ⟨mem_univ _,mem_range.mpr (by omega)⟩

theorem stable_coeff (n L : ℕ) (hn : n ≤ L) :
    coeff n stableSeries = coeff n (X*gen (keys L) w2) := by
  rw [stableSeries,coeff_mk]
  cases n with
  | zero => rw [no_empty_edge,coeff_zero_X_mul,Nat.cast_zero]
  | succ n =>
    rw [predecessor_count,←pow_one (X:ℤ⟦X⟧),coeff_X_pow_mul,gen,coeff_mk,weight,
      full_slice n L (by omega),Nat.cast_sum]
    rfl

theorem stable_coeff_mul (n L : ℕ) (hn : n ≤ L) (g : ℤ⟦X⟧) :
    coeff n (g * stableSeries) = coeff n (g * (X * gen (keys L) w2)) := by
  rw [coeff_mul,coeff_mul]
  apply Finset.sum_congr rfl
  intro t ht
  have h := Finset.mem_antidiagonal.mp ht
  rw [stable_coeff t.2 L (by omega)]

/-- The manuscript's generating function, clearing the Euler denominator
and reading each coefficient after the factors have stabilized. -/
theorem stable_generating (n L : ℕ) (hn : n ≤ L) :
    coeff n (euler L * stableSeries) =
    coeff n (X * (6 + 16*geom L + 8*(geom L)^2 - 2*evenGeom L)) := by
  have h := (moments (keys L)).2.2
  rw [key_denom,key_first,key_second] at h
  have hh : (2:ℤ⟦X⟧)*(euler L * (X * gen (keys L) w2)) =
      2*(X * (6 + 16*geom L + 8*(geom L)^2 - 2*evenGeom L)) := by
    calc
      _ = X*(2*(euler L * gen (keys L) w2)) := by ring
      _ = _ := by rw [h];ring
  rw [stable_coeff_mul n L hn]
  have hc := congrArg (coeff n) hh
  have h₂ : (2:ℤ⟦X⟧)=C (2:ℤ) := by simp
  rw [h₂,coeff_C_mul,coeff_C_mul,←h₂] at hc
  omega

#print axioms stable_generating
end
end Stair

