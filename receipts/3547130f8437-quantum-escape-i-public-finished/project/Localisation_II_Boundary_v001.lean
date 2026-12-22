import Localisation_II_OrbitChecks_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace LinearPMap
namespace LocalisationII.Separation
open Orbit


/-! Endpoint terms for square-integrable functions on a half-line. -/

theorem end_integral {f g : ℝ → ℂ} (hf : Integrable f dx) (hg : Integrable g dx)
    (h : ∀ R : ℝ, 0 ≤ R → (∫ x in Icc 0 R, g x) = f R - f 0) :
    (∫ x, g x ∂dx) = -f 0 := by
  have hu : (⋃ R : ℝ, Icc 0 R) = Ici 0 := by
    ext x
    simp only [mem_iUnion,mem_Icc,mem_Ici]
    exact ⟨fun ⟨_,h1,_⟩ => h1, fun h1 => ⟨x,h1,le_rfl⟩⟩
  have hm : Monotone (fun R : ℝ => Icc 0 R) := fun _ _ h1 => Icc_subset_Icc_right h1
  have ht := tendsto_setIntegral_of_monotone (μ := volume) (f := g)
    (fun _ => measurableSet_Icc) hm (by rw [hu]; exact hg)
  rw [hu] at ht
  have he : Tendsto f atTop (𝓝 ((∫ x, g x ∂dx) + f 0)) := by
    apply (ht.add_const (f 0)).congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
    exact (congrArg (· + f 0) (h R hR)).trans (sub_add_cancel _ _)
  have hi : IntegrableAtFilter f atTop volume := ⟨Ici 0,Ici_mem_atTop _,hf⟩
  refine eq_neg_of_add_eq_zero_left (hi.eq_zero_of_tendsto ?_ he)
  intro S hS
  obtain ⟨R,hR⟩ := mem_atTop_sets.mp hS
  exact measure_eq_top_mono (show Ici R ⊆ S from fun x hx => hR x hx) Real.volume_Ici

theorem by_parts {f g r s : ℝ → ℂ}
    (hf : MemLp f 2 dx) (hg : MemLp g 2 dx) (hr : MemLp r 2 dx) (hs : MemLp s 2 dx)
    (hu : ∀ R : ℝ, 0 ≤ R → AbsolutelyContinuousOnInterval f 0 R)
    (hv : ∀ R : ℝ, 0 ≤ R → AbsolutelyContinuousOnInterval g 0 R)
    (hd : ∀ᵐ x ∂dx, HasDerivAt f (r x) x)
    (he : ∀ᵐ x ∂dx, HasDerivAt g (s x) x) :
    (∫ x, r x * conj (g x) ∂dx) + (∫ x, f x * conj (s x) ∂dx) =
      -(f 0 * conj (g 0)) := by
  let C := Complex.conjCLE.toContinuousLinearMap
  have cg : MemLp (C ∘ g) 2 dx := C.lipschitzWith.comp_memLp (map_zero C) hg
  have cs : MemLp (C ∘ s) 2 dx := C.lipschitzWith.comp_memLp (map_zero C) hs
  have h1 := hr.integrable_mul cg
  have h2 := hf.integrable_mul cs
  change (∫ x, (r * (C ∘ g)) x ∂dx) + (∫ x, (f * (C ∘ s)) x ∂dx) = _
  rw [← integral_add h1 h2]
  apply end_integral (f := f * (C ∘ g)) (hf.integrable_mul cg) (h1.add h2)
  intro R hR
  apply fundamental hR ((hu R hR).smul (C.lipschitzWith.comp_absolutelyContinuousOnInterval (hv R hR)))
    ((h1.add h2).mono_measure (local_le R))
  filter_upwards [ae_mono (local_le R) hd,ae_mono (local_le R) he] with x h3 h4
  exact h3.mul (C.hasFDerivAt.comp_hasDerivAt x h4)

end LocalisationII.Separation
