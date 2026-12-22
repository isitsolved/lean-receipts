module
public import Localisation_I_Information_v001
@[expose] public section
noncomputable section
namespace Ballistic.Cell
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ComplexConjugate ComplexInnerProductSpace lp

/-! Use the same closed space of columns over ℂ. Its Heisenberg action is
complex linear and the projection agrees with the real one on every vector. -/
variable {d : Spec}
def scale (z : ℂ) (A : BF d) : BF d := by
  refine ⟨z • A.val,?_⟩
  obtain ⟨C,b⟩ := (goodF A).bd
  exact ⟨fun a ω x => by
    change z • A.val (env a ω) (tr a x) = tr a (z • A.val ω x)
    rw [(goodF A).cov,map_smul],
    fun x => (measurable_const (a := z)).smul ((goodF A).meas x),‖z‖*C,fun ω => by
    rw [Pi.smul_apply,norm_smul]; exact mul_le_mul_of_nonneg_left (b ω) (norm_nonneg _)⟩

variable (μ : Ensemble d)
theorem scale_col (z : ℂ) (A : BF d) :
    (ensEmbed μ (scale z A)).val = z • (ensEmbed μ A).val := by
  apply Lp.ext
  filter_upwards [ensColumn_ae μ (scale z A), Lp.coeFn_smul z (ensEmbed μ A).val,
    ensColumn_ae μ A] with ω h e g
  rw [h,e,Pi.smul_apply,g]; rfl

theorem stable (z : ℂ) (x : ensHT μ) : z • x.val ∈ ensTraceSub μ := by
  refine (ensDense_embed μ).induction ?_
    ((LinearMap.range (ensColumnMap μ)).isClosed_topologicalClosure.preimage
      (show Continuous (fun y : ensHT μ => z • y.val) by fun_prop)) x
  rintro _ ⟨A,rfl⟩
  rw [← scale_col]
  exact (ensEmbed μ (scale z A)).property

def cTrace : Submodule ℂ (Lp (Vec d) 2 μ.P) where
  carrier := ↑(ensTraceSub μ)
  zero_mem' := (ensTraceSub μ).zero_mem
  add_mem' := (ensTraceSub μ).add_mem
  smul_mem' := fun z x hx => stable μ z ⟨x,hx⟩

abbrev TC := ↥(cTrace μ)
instance tcComplete : CompleteSpace (TC μ) :=
  (show IsClosed (↑(cTrace μ) : Set (Lp (Vec d) 2 μ.P)) from isClosed_closure).completeSpace_coe

def toC (x : ensHT μ) : TC μ := ⟨x.val,x.property⟩
def toR (x : TC μ) : ensHT μ := ⟨x.val,x.property⟩

theorem continuousC : Continuous (toC μ) := continuous_subtypeVal.subtype_mk _
theorem continuousR : Continuous (toR μ) := continuous_subtypeVal.subtype_mk _

theorem scale_heis (z : ℂ) (t : ℝ) (x : ensHT μ) :
    toC μ (ensHeisIso μ 1 t (toR μ (z • toC μ x))) =
      z • toC μ (ensHeisIso μ 1 t x) := by
  refine (ensDense_embed μ).induction ?_ (isClosed_eq
    ((continuousC μ).comp ((ensHeisIso μ 1 t).continuous.comp
      ((continuousR μ).comp ((continuousC μ).const_smul z))))
    (((continuousC μ).comp (ensHeisIso μ 1 t).continuous).const_smul z)) x
  rintro _ ⟨A,rfl⟩
  have h : toR μ (z • toC μ (ensEmbed μ A)) = ensEmbed μ (scale z A) :=
    Subtype.ext (scale_col μ z A).symm
  have e : turn 1 t (scale z A) = scale z (turn 1 t A) := by
    apply Subtype.ext; funext ω; ext v : 1
    exact map_smul ((flow 1 ω).U (-t)) z _
  rw [h,ensHeis_on,ensHeis_on,e]
  exact Subtype.ext (scale_col μ z _)

def cHeis (t : ℝ) : TC μ →ₗᵢ[ℂ] TC μ where
  toFun x := toC μ (ensHeisIso μ 1 t (toR μ x))
  map_add' x y := congrArg (toC μ) (map_add (ensHeisIso μ 1 t) (toR μ x) (toR μ y))
  map_smul' z x := scale_heis μ z t (toR μ x)
  norm_map' x := (ensHeisIso μ 1 t).norm_map (toR μ x)

def cFixed : Submodule ℂ (TC μ) where
  carrier := {x | ∀ t, cHeis μ t x = x}
  zero_mem' := fun t => map_zero _
  add_mem' := fun {x y} hx hy t => by rw [map_add,hx t,hy t]
  smul_mem' := fun z x hx t => by rw [map_smul,hx t]

instance fixedComplete : CompleteSpace ↥(cFixed μ) := by
  have h : IsClosed (↑(cFixed μ) : Set (TC μ)) := by
    change IsClosed {x | ∀ t, cHeis μ t x = x}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun t => isClosed_eq (cHeis μ t).continuous continuous_id
  exact h.completeSpace_coe


theorem same_projection (j : Fin d.dim) (x : ensHT μ) :
    (ensModelAction μ 1 j).fixed.starProjection x =
      toR μ ((cFixed μ).starProjection (toC μ x)) := by
  let p := (cFixed μ).starProjection (toC μ x)
  have mem : toR μ p ∈ (ensModelAction μ 1 j).fixed := by
    intro t
    have h : ∀ s, cHeis μ s p = p := (cFixed μ).starProjection_apply_mem (toC μ x)
    exact congrArg (toR μ) (h t)
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero mem
  intro y hy
  have cy : toC μ y ∈ cFixed μ := fun t => congrArg (toC μ) (hy t)
  have h := (Submodule.mem_orthogonal' (cFixed μ) _).mp
    (Submodule.sub_starProjection_mem_orthogonal (K := cFixed μ) (toC μ x)) _ cy
  apply (norm_add_sq_eq_norm_sq_add_norm_sq_iff_real_inner_eq_zero _ _).mp
  have hh := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (toC μ x - p) (toC μ y) h
  exact hh

def cEmbed (A : BF d) := toC μ (ensEmbed μ A)
theorem cDense : DenseRange (cEmbed μ) := by
  intro x
  apply closure_subtype.mpr
  refine closure_mono ?_ (show x.val ∈ closure (Set.range (ensColumnMap μ)) from x.property)
  rintro _ ⟨A,rfl⟩
  exact ⟨cEmbed μ A,mem_range_self _,rfl⟩

theorem cAction (t : ℝ) (A : BF d) :
    cHeis μ t (cEmbed μ A) = cEmbed μ (turn 1 t A) :=
  congrArg (toC μ) (ensHeis_on μ 1 t A)

theorem cZero (x : TC μ) : cHeis μ 0 x = x :=
  congrArg (toC μ) (ensHeis_zero μ 1 (toR μ x))
theorem cGroup (t s : ℝ) (x : TC μ) :
    cHeis μ t (cHeis μ s x) = cHeis μ (t+s) x :=
  congrArg (toC μ) (ensHeis_mul μ 1 t s (toR μ x))

theorem cell_norm (ν : Law d) (A : BF d) :
    ‖cEmbed (liftLaw ν) A‖^2 =
      (Fintype.card (Orb d) : ℝ)⁻¹ * ∑ b : Orb d,
        ∫ w, ‖restrict0 A w (site (0,b))‖^2 ∂ν.P := trace_norm ν A

/-- Theorem II using the orthogonal projection in the complex trace space. -/
theorem complexTheoremI (ν : Law d) (nd : siteRandom ν.P) :
    (∀ j : Fin d.dim, (cFixed (liftLaw ν)).starProjection
      (cEmbed (liftLaw ν) (instJ j)) = 0) ∧ Physical ν.P := by
  obtain ⟨q,h⟩ := theoremI ν nd
  refine ⟨fun j => ?_, h⟩
  have e := (same_projection (liftLaw ν) j (ensEmbed (liftLaw ν) (instJ j))).symm.trans (q j)
  exact congrArg (toC (liftLaw ν)) e

#print axioms same_projection
#print axioms complexTheoremI
end Ballistic.Cell
