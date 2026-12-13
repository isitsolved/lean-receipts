import Mathlib.RingTheory.Valuation.Extension
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp

namespace CapScaleVal101
open Polynomial
noncomputable section
variable {F K Ω Γ : Type} [Field F] [Field K] [Field Ω] [Algebra F K] [Algebra F Ω]
    [LinearOrderedCommGroupWithZero Γ]
/-- A nonzero algebraic element admits a tied valuation in its own
minimal polynomial, for every embedding into an arbitrary valued extension. -/
theorem tied (v : Valuation Ω Γ) (σ : K →ₐ[F] Ω) {x : K} (hx : x ≠ 0)
    (hi : IsIntegral F x) :
    ∃ i ∈ (minpoly F x).support, ∃ j ∈ (minpoly F x).support,
      i < j ∧ v (algebraMap F Ω ((minpoly F x).coeff i)) * v (σ x)^i =
        v (algebraMap F Ω ((minpoly F x).coeff j)) * v (σ x)^j := by
  let p := minpoly F x
  let t := fun i => algebraMap F Ω (p.coeff i) * (σ x)^i
  have e : ∑ i ∈ p.support, t i = 0 := by
    have h : aeval (σ x) p = 0 := by rw [aeval_algHom_apply, minpoly.aeval, map_zero]
    rwa [aeval_def, eval₂_eq_sum, sum_def] at h
  obtain ⟨i,hi,mx⟩ := Finset.exists_max_image p.support (fun i => v (t i))
    (support_nonempty.mpr (minpoly.ne_zero hi))
  have ni : v (t i) ≠ 0 := by
    apply v.ne_zero_iff.mpr
    exact mul_ne_zero ((map_ne_zero_iff _ (algebraMap F Ω).injective).mpr
      (mem_support_iff.mp hi)) (pow_ne_zero _ ((map_ne_zero_iff _ σ.injective).mpr hx))
  have tie : ∃ j ∈ p.support, j ≠ i ∧ v (t j)=v (t i) := by
    by_contra! h
    have s := v.map_sum_eq_of_lt (f := t) hi (fun j hj => by
      obtain ⟨hm,hne⟩ := Finset.mem_sdiff.mp hj
      exact lt_of_le_of_ne (mx j hm) (h j hm (by simpa using hne)))
    exact ni (s.symm.trans (by rw [e,map_zero]))
  obtain ⟨j,hj,hne,h⟩ := tie
  simp only [t, v.map_pow,v.map_mul] at h
  rcases lt_or_gt_of_ne hne with lt|gt
  · exact ⟨j,hj,i,hi,lt,h⟩
  · exact ⟨i,hi,j,hj,gt,h.symm⟩
/-- Uniform exponent without choosing ramification indices or a Galois closure. -/
theorem scaled [FiniteDimensional F K] (v : Valuation Ω Γ) (σ : K →ₐ[F] Ω)
    {x : K} (hx : x ≠ 0) :
    ∃ i ∈ (minpoly F x).support, ∃ j ∈ (minpoly F x).support, ∃ l : ℕ,
      v (σ x) ^ (Module.finrank F K).factorial =
        v (algebraMap F Ω (((minpoly F x).coeff i / (minpoly F x).coeff j)^l)) := by
  obtain ⟨i,hi,j,hj,lt,h⟩ := tied v σ hx (IsIntegral.of_finite F x)
  have hj' := (le_natDegree_of_mem_supp _ hj).trans (minpoly.natDegree_le x)
  obtain ⟨l,hl⟩ := Nat.dvd_factorial (m := j-i) (n := Module.finrank F K) (by omega) (by omega)
  refine ⟨i,hi,j,hj,l,?_⟩
  rw [hl,pow_mul,map_pow,v.map_pow]
  apply congrArg (fun y : Γ => y^l)
  rw [map_div₀,v.map_div]
  have hn := v.ne_zero_iff.mpr ((map_ne_zero_iff _ (algebraMap F Ω).injective).mpr
    (mem_support_iff.mp hj))
  apply (eq_div_iff hn).mpr
  have ht : v (σ x) ≠ 0 := v.ne_zero_iff.mpr ((map_ne_zero_iff _ σ.injective).mpr hx)
  apply mul_right_cancel₀ (pow_ne_zero i ht)
  rw [mul_comm _ (v (algebraMap F Ω _)), mul_assoc,←pow_add,Nat.sub_add_cancel lt.le]
  exact h.symm
/-- Lift the valuation up to comparison equivalence. This requires
only domination by a valuation ring, not completeness. -/
theorem prolong (v : Valuation F Γ) (Ω : Type) [Field Ω] [Algebra F Ω] :
    ∃ A : ValuationSubring Ω, v.HasExtension A.valuation := by
  let R := v.valuationSubring
  let f : R →+* Ω := (algebraMap F Ω).comp R.toSubring.subtype
  obtain ⟨A,h,hl⟩ := IsLocalRing.exists_factor_valuationRing f
  let g : R →+* A := f.codRestrict A.toSubring h
  refine ⟨A, Valuation.HasExtension.ofComapInteger ?_⟩
  rw [A.integer_valuation]
  ext x
  change algebraMap F Ω x ∈ A ↔ x ∈ R
  refine ⟨fun hx => ?_,fun hx => h ⟨x,hx⟩⟩
  by_contra hn
  have hz : x ≠ 0 := fun he => hn (he ▸ R.zero_mem)
  let z : R := ⟨x⁻¹,(R.mem_or_inv_mem x).resolve_left hn⟩
  have hm : z ∈ IsLocalRing.maximalIdeal R :=
    (ValuationSubring.coe_mem_nonunits_iff (A:=R) (a:=z)).mp
      ((R.inv_mem_nonunits_iff).mpr (.inr hn))
  have hnz : ¬IsUnit z := mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal z).mp hm)
  have hm' : g z ∈ IsLocalRing.maximalIdeal A :=
    (IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr
      (fun hu => hnz (IsLocalHom.map_nonunit (f:=g) z hu)))
  have h' : algebraMap F Ω (x⁻¹) ∈ A.nonunits :=
    (ValuationSubring.coe_mem_nonunits_iff (A:=A) (a:=g z)).mpr hm'
  rw [map_inv₀,A.inv_mem_nonunits_iff] at h'
  exact (map_ne_zero_iff _ (algebraMap F Ω).injective).mpr hz (h'.resolve_right (not_not.mpr hx))
end
end CapScaleVal101
#print axioms CapScaleVal101.tied
#print axioms CapScaleVal101.scaled
#print axioms CapScaleVal101.prolong
