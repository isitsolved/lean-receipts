module
public import Localisation_I_Matrix_v001
@[expose] public section
noncomputable section
namespace Ballistic.Cell
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ComplexConjugate ComplexInnerProductSpace lp

open scoped ENNReal
abbrev Base (d : Spec) := Samples (Index d) (Hop d)
abbrev World (d : Spec) := Base d × Orb d
abbrev Field (d : Spec) := World d → Op (Index d)
variable {d : Spec}

/-- Only the cell translations of the original law are assumed to preserve it. -/
def rebase (a : Index d) (w : Base d) : Base d :=
  (fun i => w.1 (i+a), translate a w.2)

theorem rebase_meas (a : Index d) : Measurable (rebase a) :=
  (Measurable.of_eval fun i => (measurable_pi_apply (i+a)).comp measurable_fst).prodMk
    ((translate_meas a).comp measurable_snd)

theorem rebase_add (b a : Index d) (w : Base d) : rebase b (rebase a w) = rebase (b+a) w := by
  simp only [rebase,translate_add,add_assoc]

theorem rebase_zero (w : Base d) : rebase 0 w = w := by simp [rebase,translate_zero]

structure Law (d : Spec) where
  P : Measure (Base d)
  prob : IsProbabilityMeasure P
  inv : ∀ x, MeasurePreserving (rebase (x,0)) P P

attribute [instance] Law.prob

def moveWorld (a : Index d) (w : World d) : World d := (rebase (a.1,0) w.1,w.2+a.2)
theorem world_meas (a : Index d) : Measurable (moveWorld a) :=
  ((rebase_meas _).comp measurable_fst).prodMk
    ((measurable_of_countable (fun b : Orb d => b+a.2)).comp measurable_snd)

theorem world_add (b a : Index d) (w : World d) : moveWorld b (moveWorld a w) =
    moveWorld (b+a) w := by
  simp only [moveWorld,rebase_add,Prod.mk_add_mk,zero_add,Prod.fst_add,Prod.snd_add,
    add_assoc,add_comm a.2 b.2]

theorem world_zero (w : World d) : moveWorld 0 w = w := by
  change (rebase 0 w.1,w.2+0) = w
  rw [rebase_zero,add_zero]

def env (a : Index d) : World d ≃ᵐ World d where
  toFun := moveWorld a
  invFun := moveWorld (-a)
  left_inv w := by rw [world_add,neg_add_cancel,world_zero]
  right_inv w := by rw [world_add,add_neg_cancel,world_zero]
  measurable_toFun := world_meas _
  measurable_invFun := world_meas _

theorem env_add (a b : Index d) (w : World d) : env b (env a w) = env (b+a) w := world_add _ _ _
theorem env_zero (w : World d) : env 0 w = w := world_zero w

def readWorld (w : World d) : Base d := rebase (0,w.2) w.1

theorem read_world (a : Index d) (w : World d) :
    readWorld (env a w) = rebase a (readWorld w) := by
  change rebase (0,w.2+a.2) (rebase (a.1,0) w.1) = rebase a (rebase (0,w.2) w.1)
  rw [rebase_add,rebase_add]
  congr 1
  ext <;> simp [add_comm]

theorem read_zero (w : Base d) : readWorld (w,0) = w := rebase_zero w

theorem read_meas (d : Spec) : Measurable (@readWorld d) := by
  apply measurable_from_prod_countable_left
  intro b
  exact rebase_meas (0,b)

def uniform (d : Spec) : Measure (Orb d) :=
  (↑(Fintype.card (Orb d)) : ℝ≥0∞)⁻¹ • Measure.count

instance prob_uniform (d : Spec) : IsProbabilityMeasure (uniform d) := by
  constructor
  rw [uniform,smul_apply,smul_eq_mul,Measure.count_apply_finite univ (finite_univ)]
  simp [ENNReal.inv_mul_cancel,Orb]

theorem rotate_preserves (b : Orb d) :
    MeasurePreserving (fun a => a+b) (uniform d) (uniform d) := by
  suffices h : MeasurePreserving (fun a => a+b) Measure.count Measure.count from h.smul_measure _
  have m := measurable_of_countable (fun a => a+b)
  refine ⟨m,?_⟩
  ext S hS
  rw [Measure.map_apply m hS,Measure.count_apply (m hS),Measure.count_apply hS,
    Set.encard_preimage_of_bijective (show Function.Bijective (fun a => a+b) from (Equiv.addRight b).bijective)]

structure Ensemble (d : Spec) where
  P : Measure (World d)
  prob : IsProbabilityMeasure P
  inv : ∀ a, MeasurePreserving (env a) P P
attribute [instance] Ensemble.prob

def liftLaw (μ : Law d) : Ensemble d where
  P := μ.P.prod (uniform d)
  prob := inferInstance
  inv a := (μ.inv a.1).prod (rotate_preserves a.2)

theorem all_orbitals (μ : Law d) (p : World d → Prop) :
    (∀ᵐ w ∂(liftLaw μ).P, p w) ↔ ∀ b, ∀ᵐ w ∂μ.P, p (w,b) := by
  constructor
  · intro h b
    filter_upwards [Measure.ae_ae_of_ae_prod (μ := μ.P) (ν := uniform d) h] with w hw
    by_contra hn
    have ne : uniform d {b} ≠ 0 := by
      rw [uniform,smul_apply,smul_eq_mul,Measure.count_singleton,mul_one]
      simp
    apply ne
    exact measure_mono_null (singleton_subset_iff.mpr hn) (ae_iff.mp hw)
  · intro h
    exact (Measure.quasiMeasurePreserving_fst.ae (ae_all_iff.mpr h)).mono fun w hw => hw w.2

#print axioms all_orbitals
end Ballistic.Cell
