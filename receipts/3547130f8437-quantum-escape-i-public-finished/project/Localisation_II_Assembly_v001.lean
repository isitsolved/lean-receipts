import Localisation_II_Consistency_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace
namespace LocalisationII.Orbit

variable {μ : Measure ℝ} [IsFiniteMeasure μ]
variable {W : ℝ → ℝ} {M B R : ℝ}

/-! One measurable boundary factor for the whole cyclic orbit. -/

def band (n : ℕ) := Icc (-(n+1:ℝ)) (n+1:ℝ)

theorem band_meas (n : ℕ) : MeasurableSet (band n) := measurableSet_Icc

theorem band_mono : Monotone band := by
  intro n m h
  have he : (n:ℝ)+1 ≤ (m:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right h 1
  exact Icc_subset_Icc (neg_le_neg he) he

theorem band_mem (E : ℝ) : E ∈ band ⌈|E|⌉₊ :=
  abs_le.mp (le_trans (Nat.le_ceil |E|) (le_add_of_nonneg_right zero_le_one))

theorem band_cover : ⋃ n, band n = univ := by
  exact eq_univ_of_forall fun E => mem_iUnion.mpr ⟨_,band_mem E⟩

theorem band_bound (μ : Measure ℝ) (n : ℕ) :
    ∀ᵐ E ∂μ.restrict (band n), |E| ≤ (n:ℝ)+1 :=
  (ae_restrict_mem (band_meas n)).mono fun _ h => abs_le.mpr h

def Assembled (W : ℝ → ℝ) (J : Lp ℂ 2 μ →ₗᵢ[ℂ] Space) (G : ℝ → ℂ) : Prop :=
  Measurable G ∧ ∀ n, ∃ g : Lp ℂ 2 (μ.restrict (band n)),
    Represents W (J.comp (put μ (band_meas n))) g ∧ G =ᵐ[μ.restrict (band n)] g

variable {V : ℝ → Space →L[ℂ] Space} {z : Space} {J : Lp ℂ 2 μ →ₗᵢ[ℂ] Space}

theorem assemble (hW : Potential W M) (hv : Dynamics V) (hd : DirichletFlow hW V)
    (hJ : ∀ t, J (char μ t) = V t z) : ∃ G, Assembled W J G := by
  have he (n : ℕ) : ∃ g, Represents W (J.comp (put μ (band_meas n))) g := by
    apply identify hW (by positivity) (band_bound μ n) _ hd
    intro t f
    change V t (J (put μ (band_meas n) f)) = J (put μ (band_meas n) _)
    rw [transport hv hJ,put_rotate]
  choose g hg using he
  have heq : ∀ᵐ E ∂μ, ∀ n m : ℕ, n ≤ m → E ∈ band n → g n E = g m E := by
    apply ae_all_iff.mpr
    intro n
    apply ae_all_iff.mpr
    intro m
    by_cases hn : n ≤ m
    · have hc := consistent _ _ (band_mono hn) (hg n) (hg m) hW (by positivity) (band_bound μ n)
      filter_upwards [(ae_restrict_iff' (band_meas n)).mp hc] with E h
      exact fun _ => h
    · exact Eventually.of_forall fun _ h => (hn h).elim
  refine ⟨fun E => g ⌈|E|⌉₊ E,?_,?_⟩
  · have hm : Measurable (fun p : ℝ × ℕ => g p.2 p.1) :=
      measurable_from_prod_countable_left fun n => (Lp.stronglyMeasurable (g n)).measurable
    exact hm.comp (measurable_id'.prodMk (Nat.ceil_mono.measurable.comp
      (continuous_abs : Continuous (fun E : ℝ => |E|)).measurable))
  · intro n
    refine ⟨g n,hg n,(ae_restrict_iff' (band_meas n)).mpr ?_⟩
    filter_upwards [heq] with E h ha
    rcases le_total ⌈|E|⌉₊ n with hh | hh
    · exact h _ _ hh (band_mem E)
    · exact (h _ _ hh ha).symm

theorem Assembled.ne {G : ℝ → ℂ} (h : Assembled W J G) : ∀ᵐ E ∂μ, G E ≠ 0 := by
  have h' : ∀ᵐ E ∂μ.restrict (⋃ n, band n), G E ≠ 0 := by
    rw [ae_restrict_iUnion_iff]
    intro n
    obtain ⟨g,hg,he⟩ := h.2 n
    filter_upwards [slope_ne hg,he] with E h1 h2
    rwa [h2]
  rwa [band_cover,Measure.restrict_univ] at h'

end LocalisationII.Orbit
