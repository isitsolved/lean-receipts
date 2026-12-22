module
public import Localisation_I_Theorem_v001
@[expose] public section
noncomputable section
namespace Ballistic.Cell
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ComplexConjugate ComplexInnerProductSpace lp

variable {d : Spec}
abbrev Observable (d : Spec) := Base d → Op (Index d)

def restrict0 (A : BF d) : Observable d := fun w => A.val (w,0)

def expand (A : Observable d) : Field d := fun z =>
  (tr (0,z.2)).comp ((A z.1).comp (tr (0,-z.2)))

theorem expand_at (A : Observable d) (w : Base d) (b : Orb d) (x : Vec d) :
    expand A (w,b) x = tr (0,b) (A w (tr (0,-b) x)) := rfl

theorem expand_zero (A : Observable d) (w : Base d) : expand A (w,0) = A w := by
  ext x : 1
  rw [expand_at,neg_zero,show ((0,0) : Index d) = 0 from rfl,tr_zero,tr_zero]

theorem expand_restrict (A : BF d) : expand (restrict0 A) = A.val := by
  funext z; obtain ⟨w,b⟩ := z; ext x : 1
  exact (cell_field A w b x).symm

def CellRegular (A : Observable d) : Prop :=
  (∀ a w x, A (rebase (a,0) w) (tr (a,0) x) = tr (a,0) (A w x)) ∧
  (∀ x, Measurable fun w => A w x) ∧ ∃ C : ℝ, ∀ w, ‖A w‖ ≤ C

theorem restriction (A : BF d) : CellRegular (restrict0 A) := by
  obtain ⟨C,h⟩ := (goodF A).bd
  refine ⟨?_,fun x => ((goodF A).meas x).comp
    (measurable_id.prodMk (measurable_const (a := (0:Orb d)))),C,fun w => h (w,0)⟩
  intro a w x
  have e : env (a,0) (w,0) = (rebase (a,0) w,0) := by
    change (rebase (a,0) w,(0:Orb d)+0) = _
    rw [zero_add]
  unfold restrict0; rw [← e,(goodF A).cov]

theorem expansion {A : Observable d} (h : CellRegular A) : Reg (expand A) := by
  obtain ⟨cov,meas,C,b⟩ := h
  refine ⟨?_,?_,C,?_⟩
  · intro a w x
    obtain ⟨i,k⟩ := a
    obtain ⟨w,r⟩ := w
    change expand A (rebase (i,0) w,r+k) (tr (i,k) x) = _
    have e : ((0,-(r+k)) : Index d) + (i,k) = (i,0) + (0,-r) := by
      ext <;> simp [add_assoc]
    rw [expand_at,tr_add,e,← tr_add,cov,tr_add,expand_at,tr_add]
    simp [Prod.mk_add_mk,add_comm r k]
  · intro x
    apply measurable_from_prod_countable_left
    intro r
    exact (tr (0,r)).continuous.measurable.comp (meas (tr (0,-r) x))
  · rintro ⟨w,r⟩
    apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (b w))
    intro x; rw [expand_at,tr_norm]
    exact ((A w).le_of_opNorm_le (b w) _).trans_eq (by rw [tr_norm])

theorem on_original (c : ℝ) (t : ℝ) (A : BF d) (w : Base d) (x : Vec d) :
    restrict0 (turn c t A) w x =
      (flow c (w,0)).U (-t) (restrict0 A w ((flow c (w,0)).U t x)) := rfl

theorem trace_norm (μ : Law d) (A : BF d) :
    ‖ensEmbed (liftLaw μ) A‖^2 =
      (Fintype.card (Orb d) : ℝ)⁻¹ * ∑ b : Orb d,
        ∫ w, ‖restrict0 A w (site (0,b))‖^2 ∂μ.P := by
  rw [ensHt_sq]; exact cell_trace μ A

#print axioms expansion
#print axioms trace_norm
end Ballistic.Cell
