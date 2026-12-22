import Localisation_II_Transfer_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

/-!
# Local tests for the unit-hopping half-line Jacobi operator

Site zero is the endpoint. Only the real Gram identities for the endpoint
measure are needed. The complex finite-sum norm identity is a conclusion.
-/

namespace LocalisationII

def jac (U : ℕ → ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X - C (U 0)
  | j+2 => (X - C (U (j+1))) * jac U (j+1) - jac U j

theorem jac_monic_degree (U : ℕ → ℝ) (j : ℕ) :
    (jac U j).Monic ∧ (jac U j).natDegree = j := by
  induction j using Nat.twoStepInduction with
  | zero => exact ⟨monic_one, natDegree_one⟩
  | one => exact ⟨monic_X_sub_C _, natDegree_X_sub_C _⟩
  | more j hj hk =>
    have hm := monic_X_sub_C (U (j+1))
    have he : ((X - C (U (j+1))) * jac U (j+1)).natDegree = j+2 := by
      rw [hm.natDegree_mul hk.1, natDegree_X_sub_C, hk.2]
      omega
    have hl : (jac U j).natDegree < ((X - C (U (j+1))) * jac U (j+1)).natDegree := by
      rw [he, hj.2]; omega
    rw [jac]
    exact ⟨(hm.mul hk.1).sub_of_left (degree_lt_degree hl),
      (natDegree_sub_eq_left_of_natDegree_lt hl).trans he⟩

def latticePoly (U : ℕ → ℝ) (m : ℕ) (v : ℕ → ℂ) : ℂ[X] :=
  ∑ j ∈ Finset.range (m+1), C (v j) * (jac U j).map Complex.ofRealHom

def latticeTest (U : ℕ → ℝ) (m : ℕ) (v : ℕ → ℂ) (E : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (m+1), v j * (Complex.ofReal ((jac U j).eval E))

theorem lattice_degree (U : ℕ → ℝ) (m : ℕ) (v : ℕ → ℂ) :
    (latticePoly U m v).natDegree ≤ m := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  apply (natDegree_mul_le ..).trans
  rw [natDegree_C, zero_add, natDegree_map, (jac_monic_degree U j).2]
  exact Nat.le_of_lt_succ (Finset.mem_range.mp hj)

theorem lattice_eval (U : ℕ → ℝ) (m : ℕ) (v : ℕ → ℂ) :
    val (latticePoly U m v) = latticeTest U m v := by
  funext x
  rw [val, latticePoly, eval_finsetSum, latticeTest]
  apply Finset.sum_congr rfl
  intro j _
  rw [eval_mul, eval_C]
  exact congrArg (fun z => v j * z) (eval_map_apply (p := jac U j) Complex.ofRealHom x)

/-- Unit ball of spatial tests at sites 0,...,m. Entries beyond m are ignored. -/
def latticeBall (U : ℕ → ℝ) (m : ℕ) : Set (ℝ → ℂ) :=
  {b | ∃ v : ℕ → ℂ, (∑ j ∈ Finset.range (m+1), ‖v j‖^2) ≤ 1 ∧ b = latticeTest U m v}

/-- Normalisation against the full endpoint measure. The absolutely continuous
measure used in the pairing need only be dominated by this measure. -/
structure JacobiMeasure (U : ℕ → ℝ) (μ : Measure ℝ) : Prop where
  mem : ∀ j, MemLp (fun x => (Complex.ofReal ((jac U j).eval x))) 2 μ
  gram : ∀ i j, (∫ x, (jac U i).eval x * (jac U j).eval x ∂μ) = if i = j then 1 else 0

variable {U : ℕ → ℝ} {μ ν : Measure ℝ}

theorem lattice_mem (M : JacobiMeasure U μ) (m : ℕ) (v : ℕ → ℂ) :
    MemLp (latticeTest U m v) 2 μ :=
  memLp_finsetSum _ (f := fun j x => v j * (Complex.ofReal ((jac U j).eval x)))
    fun j _ => (M.mem j).const_mul _

theorem lattice_square (M : JacobiMeasure U μ) (m : ℕ) (v : ℕ → ℂ) :
    (∫ x, ‖latticeTest U m v x‖^2 ∂μ) = ∑ j ∈ Finset.range (m+1), ‖v j‖^2 := by
  let S := Finset.range (m+1)
  let T := fun (i j : ℕ) (x : ℝ) => (v i * conj (v j)) *
    ((Complex.ofReal ((jac U i).eval x)) * (Complex.ofReal ((jac U j).eval x)))
  have hi (i j : ℕ) : Integrable (T i j) μ :=
    ((M.mem i).integrable_mul (M.mem j)).const_mul _
  have he (x : ℝ) :
      ((‖latticeTest U m v x‖^2 : ℝ) : ℂ) = ∑ i ∈ S, ∑ j ∈ S, T i j x := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, latticeTest, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul, Complex.conj_ofReal]
    unfold T
    ring
  have hT (i j : ℕ) : (∫ x, T i j x ∂μ) = if i = j then ((‖v i‖^2 : ℝ) : ℂ) else 0 := by
    unfold T
    rw [integral_const_mul]
    simp only [← Complex.ofReal_mul, integral_complex_ofReal, M.gram]
    split_ifs with h
    · subst j
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_one, mul_one]
    · simp
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_sum]
  simp_rw [he]
  rw [integral_finsetSum S (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  apply Finset.sum_congr rfl
  intro i hiS
  rw [integral_finsetSum S (fun j _ => hi i j)]
  simp [hT, hiS]

theorem lattice_near (M : JacobiMeasure U μ) (hν : ν ≤ μ)
    (m : ℕ) (b : ℝ → ℂ) (hb : b ∈ latticeBall U m) : NearTests ν m 0 b := by
  obtain ⟨v, hv, rfl⟩ := hb
  have hb := unit_of_square (lattice_mem M m v) ((lattice_square M m v).trans_le hv)
  refine ⟨(eLpNorm_mono_measure _ hν).trans hb, latticePoly U m v, lattice_degree U m v, ?_⟩
  rw [lattice_eval]
  exact Eventually.of_forall fun x => by simp

theorem floor_budget {R : ℝ → ℝ} (hR : ∀ t, 0 ≤ R t)
    (hr : Tendsto (fun t => R t / |t|) (cocompact ℝ) (𝓝 0)) :
    Tendsto (fun t => (⌊R t⌋₊ : ℝ) / |t|) (cocompact ℝ) (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
    (fun _ => div_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
    (fun t => div_le_div_of_nonneg_right (Nat.floor_le (hR t)) (abs_nonneg _))

theorem lattice_limit [IsFiniteMeasure ν] (M : JacobiMeasure U μ)
    (hν : ν ≤ μ) (hac : ν ≪ volume) {h : ℝ → ℂ} (hh : MemLp h 2 ν)
    {R : ℝ → ℝ} (hR : ∀ t, 0 ≤ R t)
    (hr : Tendsto (fun t => R t / |t|) (cocompact ℝ) (𝓝 0)) :
    Tendsto (fun t => envelope ν h t (latticeBall U ⌊R t⌋₊)) (cocompact ℝ) (𝓝 0) :=
  transfer_limit hac hh (floor_budget hR hr) (tendsto_const_nhds (x := 0))
    (fun t => latticeBall U ⌊R t⌋₊) (fun _ => lattice_near M hν _)

end LocalisationII
