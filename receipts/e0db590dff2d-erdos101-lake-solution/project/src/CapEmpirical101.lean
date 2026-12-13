import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import CapBits101

namespace CapEmpirical101
open MeasureTheory Filter Topology CapBits101 CapSquare101
open scoped ENNReal
noncomputable section


theorem continuous_shift (s : Site) : Continuous (shift s) :=
  continuous_pi fun z => continuous_apply (plus s z)

theorem measurable_shift (s : Site) : Measurable (shift s) :=
  (continuous_shift s).measurable

def cloud (n : ℕ) (ω : Code) : Measure Code :=
  (n:ℝ≥0∞)⁻¹ • ((n:ℝ≥0∞)⁻¹ •
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, Measure.dirac (shift (i,j) ω))

def law (n : ℕ) (hn : 0<n) (ω : Code) : ProbabilityMeasure Code := by
  refine ⟨cloud n ω,⟨?_⟩⟩
  have hne : (n:ℝ≥0∞) ≠ 0 := by positivity
  have htop : (n:ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  simp only [cloud,Measure.smul_apply,smul_eq_mul,Measure.finsetSum_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _),Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,mul_one]
  rw [←mul_assoc (n:ℝ≥0∞)⁻¹ n n,ENNReal.inv_mul_cancel hne htop,one_mul,
    ENNReal.inv_mul_cancel hne htop]

theorem empirical (n : ℕ) (hn : 0<n) (ω : Code) (f : Code → ℝ) :
    ∫ x, f x ∂(law n hn ω : Measure Code) = (n:ℝ)⁻¹*((n:ℝ)⁻¹*
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, f (shift (i,j) ω)) := by
  change ∫ x, f x ∂cloud n ω = _
  unfold cloud
  simp only [integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul]
  rw [integral_finsetSum_measure]
  · congr 2
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum_measure]
    · simp only [integral_dirac]
    exact fun j _ => integrable_dirac (by simp)
  intro i _
  exact integrable_finsetSum_measure.mpr (fun j _ => integrable_dirac (by simp))

def axis (d : Bool) : Site := if d then (1,0) else (0,1)
def site (d : Bool) (i j : ℕ) : Site := if d then (j,i) else (i,j)

theorem lattice (d : Bool) (i j : ℕ) :
    plus (axis d) (site d i j) = site d i (j+1) := by
  cases d <;> simp [plus,axis,site,add_comm]

theorem empirical_axis (n : ℕ) (hn : 0<n) (ω : Code) (f : Code → ℝ) (d : Bool) :
    ∫ x, f x ∂(law n hn ω : Measure Code) = (n:ℝ)⁻¹*((n:ℝ)⁻¹*
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, f (shift (site d i j) ω)) := by
  rw [empirical]
  cases d with
  | false => rfl
  | true => congr 2;exact Finset.sum_comm

theorem difference (n : ℕ) (hn : 0<n) (ω : Code)
    (f : BoundedContinuousFunction Code ℝ) (d : Bool) :
    ‖(∫ x, f (shift (axis d) x) ∂(law n hn ω : Measure Code)) -
      ∫ x, f x ∂(law n hn ω : Measure Code)‖ ≤ (2*‖f‖)/(n:ℝ) := by
  rw [empirical_axis _ _ _ _ d,empirical_axis _ _ _ _ d]
  let F := fun i j => f (shift (site d i j) ω)
  simp only [shift_add,lattice,←mul_sub,←Finset.sum_sub_distrib]
  have eq (i : ℕ) : (∑ j ∈ Finset.range n, (F i (j+1)-F i j))=F i n-F i 0 :=
    Finset.sum_range_sub (F i) n
  change ‖(n:ℝ)⁻¹*((n:ℝ)⁻¹*∑ i ∈ Finset.range n,
    ∑ j ∈ Finset.range n, (F i (j+1)-F i j))‖ ≤ _
  simp only [eq,norm_mul,norm_inv,Real.norm_natCast]
  have hb (i j : ℕ) : ‖F i j‖ ≤ ‖f‖ := f.norm_coe_le_norm _
  have h : ‖∑ i ∈ Finset.range n, (F i n-F i 0)‖ ≤ (n:ℝ)*(2*‖f‖) := by
    calc
      _ ≤ ∑ i ∈ Finset.range n, ‖F i n-F i 0‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.range n, 2*‖f‖ := by
        apply Finset.sum_le_sum
        intro i _
        exact (norm_sub_le _ _).trans ((add_le_add (hb i n) (hb i 0)).trans_eq
          (two_mul ‖f‖).symm)
      _ = _ := by simp
  calc
    _ ≤ (n:ℝ)⁻¹*((n:ℝ)⁻¹*((n:ℝ)*(2*‖f‖))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)
    _ = _ := by rw [← mul_assoc (n:ℝ)⁻¹ (n:ℝ),inv_mul_cancel₀ (by positivity),
      one_mul,div_eq_mul_inv,mul_comm]

def invariant (μ : ProbabilityMeasure Code) (s : Site) :=
  MeasurePreserving (shift s) (μ : Measure Code) (μ : Measure Code)

theorem limit_axis {μ : ProbabilityMeasure Code} {m : ℕ → ℕ} {ω : ℕ → Code}
    (hm : ∀ j, 0 < m j) (hg : Tendsto m atTop atTop)
    (hl : Tendsto (fun j => law (m j) (hm j) (ω j)) atTop (𝓝 μ)) (d : Bool) :
    invariant μ (axis d) := by
  let e := axis d
  let L := fun j => law (m j) (hm j) (ω j)
  have hμ : Tendsto (fun j => (L j).map (measurable_shift e).aemeasurable) atTop (𝓝 μ) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    have hx := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hl f
    have hv : Tendsto (fun j =>
      (∫ x, f (shift e x) ∂(L j : Measure Code)) -
      (∫ x, f x ∂(L j : Measure Code))) atTop (𝓝 0) := by
      apply squeeze_zero_norm (fun j => difference (m j) (hm j) (ω j) f d)
      exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hg)
    simp only [ProbabilityMeasure.toMeasure_map,integral_map
      (measurable_shift e).aemeasurable f.continuous.aestronglyMeasurable]
    have h := hv.add hx
    simpa only [L,sub_add_cancel,zero_add] using h
  have hk : μ.map (measurable_shift e).aemeasurable=μ :=
    tendsto_nhds_unique ((ProbabilityMeasure.continuous_map (continuous_shift e)).continuousAt.tendsto.comp hl) hμ
  exact ⟨measurable_shift e,congrArg (fun p : ProbabilityMeasure Code => (p : Measure Code)) hk⟩

variable {μ : ProbabilityMeasure Code} {s t : Site}

theorem invariant.combine (hs : invariant μ s) (ht : invariant μ t) :
    invariant μ (plus s t) := by
  have he : shift (plus s t) = shift s ∘ shift t := by
    funext ω
    exact (shift_add _ _ _).symm
  unfold invariant
  rw [he]
  exact MeasurePreserving.comp hs ht

theorem invariant.inverse (hs : invariant μ s) : invariant μ (-s) := by
  have he : shift (-s) ∘ shift s = id := by
    funext ω
    rw [Function.comp_apply,shift_add]
    have : plus (-s) s = zero := by ext <;> simp [plus,zero]
    rw [this,shift_zero]
    rfl
  refine ⟨measurable_shift _,?_⟩
  calc
    Measure.map (shift (-s)) (μ : Measure Code) =
        Measure.map (shift (-s)) (Measure.map (shift s) (μ : Measure Code)) :=
      congrArg (Measure.map (shift (-s))) (MeasurePreserving.map_eq hs).symm
    _ = _ := by rw [Measure.map_map (measurable_shift _) (measurable_shift _),he,Measure.map_id]

theorem invariant_zero (μ : ProbabilityMeasure Code) : invariant μ zero := by
  have he : shift zero = id := funext shift_zero
  unfold invariant
  rw [he]
  exact MeasurePreserving.id _

def vector (d : Bool) (k : ℤ) : Site := if d then (k,0) else (0,k)
theorem invariant.line (d : Bool) (hs : invariant μ (axis d)) (k : ℤ) :
    invariant μ (vector d k) := by
  induction k using Int.induction_on with
  | zero => cases d <;> exact invariant_zero μ
  | succ i ih =>
    have he : vector d (↑i + 1) = plus (vector d i) (axis d) := by
      cases d <;> simp [vector,plus,axis]
    rw [he]
    exact ih.combine hs
  | pred i ih =>
    have he : vector d (-↑i - 1) = plus (vector d (-↑i)) (-(axis d)) := by
      cases d <;> simp [vector,plus,axis,sub_eq_add_neg]
    rw [he]
    exact ih.combine hs.inverse

theorem invariant.all (h : ∀ d, invariant μ (axis d)) (s : Site) :
    invariant μ s := by
  have he : s = plus (vector true s.1) (vector false s.2) := by simp [vector,plus]
  rw [he]
  exact (invariant.line true (h true) s.1).combine (invariant.line false (h false) s.2)

theorem stationary {m : ℕ → ℕ} (hm : ∀ j, 0 < m j) (hg : Tendsto m atTop atTop)
    (ω : ℕ → Code) :
    ∃ (μ : ProbabilityMeasure Code) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun j => law (m (φ j)) (hm (φ j)) (ω (φ j))) atTop (𝓝 μ) ∧
      ∀ s, invariant μ s := by
  obtain ⟨μ,_,φ,hφ,hl⟩ := isCompact_univ.tendsto_subseq
    (x:=fun j => law (m j) (hm j) (ω j)) (fun _ => Set.mem_univ _)
  exact ⟨μ,φ,hφ,hl,invariant.all (limit_axis (m:=m ∘ φ) (ω:=ω ∘ φ)
    (fun _ => hm _) (hg.comp hφ.tendsto_atTop) hl)⟩

end
end CapEmpirical101

#print axioms CapEmpirical101.law
#print axioms CapEmpirical101.empirical
#print axioms CapEmpirical101.difference
#print axioms CapEmpirical101.limit_axis
#print axioms CapEmpirical101.invariant.all
#print axioms CapEmpirical101.stationary
