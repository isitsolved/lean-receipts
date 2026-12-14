import RieszOrder8Scale
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.Archimedean
import Mathlib.Algebra.GCDMonoid.Finset

/-! §7. The index in the cyclic group is exactly the gcd of L
and all differences of support labels. The integer lift does not
require canonical representatives, injectivity, or a choice of base. -/
noncomputable section
namespace Trinomial.LabelSupport
open Finset

variable {I : Type} [Fintype I]

def supportPeriod (L : ℕ) (a : I → ℕ) :=
  Nat.gcd L (univ.gcd (fun ij : I × I => ((a ij.1:ℤ) - a ij.2).natAbs))

lemma period_dvd_length (L : ℕ) (a : I → ℕ) : supportPeriod L a ∣ L :=
  Nat.gcd_dvd_left _ _

lemma period_dvd_sub (L : ℕ) (a : I → ℕ) (i j : I) :
    (supportPeriod L a : ℤ) ∣ ((a i:ℤ) - a j) := by
  rw [← Int.dvd_natAbs,Int.natCast_dvd_natCast]
  exact (Nat.gcd_dvd_right _ _).trans (gcd_dvd (mem_univ (i,j)))

/-- The subgroup projects to zero modulo every common divisor. -/
lemma period_kills_difference (L : ℕ) (a : I → ℕ) {z : ℤ}
    (hz : (z:ZMod L) ∈ differences (fun i => (a i : ZMod L))) :
    (supportPeriod L a : ℤ) ∣ z := by
  let φ := ZMod.castHom (period_dvd_length L a) (ZMod (supportPeriod L a))
  have hsub : differences (fun i => (a i : ZMod L)) ≤ φ.toAddMonoidHom.ker := by
    apply (AddSubgroup.closure_le _).mpr
    rintro y ⟨i,j,rfl⟩
    rw [SetLike.mem_coe,AddMonoidHom.mem_ker]
    change φ ((a i:ZMod L) - a j) = 0
    rw [map_sub,map_natCast,map_natCast]
    simpa only [Int.cast_sub,Int.cast_natCast] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (period_dvd_sub L a i j)
  have ht : φ (z:ZMod L) = 0 := AddMonoidHom.mem_ker.mp (hsub hz)
  rw [map_intCast,ZMod.intCast_zmod_eq_zero_iff_dvd] at ht
  exact ht

/-- This equality includes L=0 and singleton supports. -/
theorem support_index_eq_period (L : ℕ) (a : I → ℕ) :
    (differences (fun i => (a i : ZMod L))).index = supportPeriod L a := by
  let H := differences (fun i => (a i : ZMod L))
  let π := Int.castAddHom (ZMod L)
  have hp : Function.Surjective π := ZMod.intCast_surjective
  obtain ⟨d,hd⟩ := Int.subgroup_cyclic (H.comap π)
  rw [← AddSubgroup.zmultiples_eq_closure] at hd
  have he (z : ℤ) : d ∣ z ↔ (z:ZMod L) ∈ H := by
    rw [← Int.mem_zmultiples_iff,← hd,AddSubgroup.mem_comap]
    rfl
  change H.index = _
  rw [← H.index_comap_of_surjective hp,hd,Int.index_zmultiples]
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd
    · rw [← Int.natAbs_natCast L,Int.natAbs_dvd_natAbs,he]
      simp
    · apply Finset.dvd_gcd
      rintro ⟨i,j⟩ _
      rw [Int.natAbs_dvd_natAbs,he,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
      exact AddSubgroup.subset_closure ⟨i,j,rfl⟩
  · rw [← Int.natCast_dvd_natCast,Int.dvd_natAbs]
    exact period_kills_difference L a ((he d).mp (dvd_refl _))

#print axioms support_index_eq_period
end Trinomial.LabelSupport

