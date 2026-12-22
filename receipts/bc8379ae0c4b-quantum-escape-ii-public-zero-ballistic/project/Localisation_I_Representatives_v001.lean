module
public import Localisation_I_Dictionary_v001
@[expose] public section
noncomputable section
namespace Ballistic.Cell
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ComplexConjugate ComplexInnerProductSpace lp

variable {d : Spec}

theorem columns_meas {A : Observable d}
    (h : ∀ i k, Measurable (fun w => A w (site k) i)) (x : Vec d) :
    Measurable (fun w => A w x) := by
  have m (k : Index d) : Measurable fun w => A w (site k) := by
    have e : (fun w => A w (site k)) = fun w => ∑' i, A w (site k) i • site i :=
      funext fun w => (site_sum _).tsum_eq.symm
    rw [e]
    exact Measurable.tsum (f := fun i w => A w (site k) i • site i)
      fun i => (h i k).smul measurable_const
  have e : (fun w => A w x) = fun w => ∑' i, x i • A w (site i) := by
    funext w; simpa only [Function.comp_def,map_smul] using ((site_sum x).mapL (A w)).tsum_eq.symm
  rw [e]; exact Measurable.tsum (f := fun i w => x i • A w (site i))
    fun i => (m i).const_smul (x i)

/-- Every essentially bounded measurable field covariant almost surely for each cell
translation admits a bounded everywhere-covariant representative in the lifted space. -/
theorem all_fields (μ : Law d) (A : Observable d)
    (meas : ∀ i k, Measurable (fun w => A w (site k) i))
    (bound : ∃ C, ∀ᵐ w ∂μ.P, ‖A w‖ ≤ C)
    (cov : ∀ a, ∀ᵐ w ∂μ.P, ∀ x, A (rebase (a,0) w) (tr (a,0) x) = tr (a,0) (A w x)) :
    ∃ B : BF d, restrict0 B =ᵐ[μ.P] A := by
  classical
  obtain ⟨C,hC⟩ := bound
  let ok (w : Base d) := ‖A w‖ ≤ C ∧
    ∀ a x, A (rebase (a,0) w) (tr (a,0) x) = tr (a,0) (A w x)
  have full : ∀ᵐ w ∂μ.P, ok w := hC.and (ae_all_iff.mpr cov)
  obtain ⟨N,hN,mN,z⟩ := exists_measurable_superset_of_null (ae_iff.mp full)
  let G : Set (Base d) := {w | ∀ a, rebase (a,0) w ∉ N}
  have mG : MeasurableSet G := by
    simp only [G,Set.ofPred_forall]
    exact MeasurableSet.iInter fun a => ((rebase_meas (a,0)) mN).compl
  have g : ∀ᵐ w ∂μ.P, w ∈ G := by
    apply ae_all_iff.mpr; intro a
    have hn : ∀ᵐ w ∂μ.P, w ∉ N := by simpa [ae_iff] using z
    exact (μ.inv a).quasiMeasurePreserving.ae hn
  have k (w) (hw : w ∈ G) : ok w := by
    apply of_not_not; intro no
    have e : w ∉ N := by simpa only [show ((0,0) : Index d) = 0 from rfl,rebase_zero] using hw 0
    exact e (hN no)
  have inv (a) (w : Base d) : rebase (a,0) w ∈ G ↔ w ∈ G := by
    constructor
    · intro h b
      simpa only [rebase_add,Prod.mk_add_mk,sub_add_cancel,zero_add] using h (b-a)
    · intro h b
      simpa only [rebase_add,Prod.mk_add_mk,zero_add] using h (b+a)
  let B : Observable d := fun w => if w ∈ G then A w else 0
  have hb : CellRegular B := by
    refine ⟨?_,?_,|C|,?_⟩
    · intro a w x
      by_cases e : w ∈ G
      · simp only [B,inv,e,ite_true]; exact (k w e).2 a x
      · simp [B,inv,e]
    · intro x
      have h : (fun w => B w x) = G.indicator (fun w => A w x) := by
        funext w; by_cases hw : w ∈ G <;> simp [hw,B]
      rw [h]; exact (columns_meas meas x).indicator mG
    · intro w; dsimp [B]; split
      · next e => exact (k w e).1.trans (le_abs_self _)
      · rw [norm_zero]; exact abs_nonneg _
  refine ⟨⟨expand B,expansion hb⟩,?_⟩
  filter_upwards [g] with w hw
  change expand B (w,0) = _
  rw [expand_zero]; simp [B,hw]

#print axioms all_fields
end Ballistic.Cell
