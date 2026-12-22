module
public import Localisation_I_Generator_v001
/-! Vector integration for the Heisenberg current and the bounded observable identity. -/
@[expose] public section
noncomputable section
namespace Ballistic
open Filter Set MeasureTheory
open scoped Topology ComplexConjugate ComplexInnerProductSpace lp
variable {ι : Type*} {F : Flow (Space ι) K}

def FlowCont (F : Flow (Space ι) K) : Prop := ∀ x, Continuous fun t => F.U t x

theorem FlowCont.joint (hf : FlowCont F) {α : Type*} [TopologicalSpace α]
    {τ : α → ℝ} {u : α → Space ι} (ht : Continuous τ) (hx : Continuous u) :
    Continuous fun a => F.U (τ a) (u a) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  have h : Tendsto (fun b => F.U (τ b) (u b) - F.U (τ b) (u a)) (𝓝 a) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [← map_sub,F.norm]
    exact tendsto_iff_norm_sub_tendsto_zero.mp (hx.tendsto a)
  simpa using! h.add ((hf (u a)).comp ht |>.tendsto a)

def heis (F : Flow (Space ι) K) (J : Op ι) (x : Space ι) (s : ℝ) :=
  F.U (-s) (J (F.U s x))

theorem FlowCont.heis (hf : FlowCont F) (J : Op ι) (x : Space ι) :
    Continuous (Ballistic.heis F J x) :=
  hf.joint continuous_id.neg (J.continuous.comp (hf x))

def disp (F : Flow (Space ι) K) (J : Op ι) (t : ℝ) (x : Space ι) :=
  ∫ s in (0:ℝ)..t, heis F J x s

theorem disp_le (F : Flow (Space ι) K) (J : Op ι) (t : ℝ) (x : Space ι) :
    ‖disp F J t x‖ ≤ ‖J‖ * |t| * ‖x‖ := by
  have b : ∀ s, ‖heis F J x s‖ ≤ ‖J‖ * ‖x‖ := by
    intro s; rw [heis,F.norm]; exact (J.le_opNorm _).trans_eq (by rw [F.norm])
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
    (fun s _ => b s)).trans_eq
  rw [sub_zero]; ring

def displacement (hf : FlowCont F) (J : Op ι) (t : ℝ) : Op ι :=
  LinearMap.mkContinuous (𝕜 := ℂ)
    { toFun := disp F J t
      map_add' := fun x y => by
        have e : heis F J (x+y) = fun s => heis F J x s + heis F J y s := by
          funext; simp [heis]
        unfold disp; rw [e]
        exact intervalIntegral.integral_add ((hf.heis J x).intervalIntegrable _ _)
          ((hf.heis J y).intervalIntegrable _ _)
      map_smul' := fun c x => by
        have e : heis F J (c • x) = fun s => c • heis F J x s := by
          funext; simp [heis]
        unfold disp; rw [e,intervalIntegral.integral_smul]; rfl }
    (‖J‖*|t|) (disp_le F J t)

theorem disp_deriv (hf : FlowCont F) (J : Op ι) (t : ℝ) (x : Space ι) :
    HasDerivAt (fun r => displacement hf J r x) (heis F J x t) t := by
  have h := hf.heis J x
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

def currentAvg (hf : FlowCont F) (J : Op ι) (t : ℝ) : Op ι :=
  t⁻¹ • displacement hf J t

theorem avg_bound (hf : FlowCont F) (J : Op ι) (t : ℝ) : ‖currentAvg hf J t‖ ≤ ‖J‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  change ‖t⁻¹ • disp F J t x‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_inv]
  by_cases ht : t = 0
  · simp [ht]; positivity
  rw [inv_mul_le_iff₀ (abs_pos.mpr ht)]
  exact (disp_le F J t x).trans_eq (by ring)

theorem boundedObservable {D : Set (Space ι)} {H : Space ι → Space ι}
    (hf : FlowCont F) (g : GroupLaw F) (hd : Dense D) (sol : Solves F D H)
    (sym : ∀ x ∈ D, ∀ y ∈ D, ⟪H x,y⟫ = ⟪x,H y⟫)
    (B J : Op ι) (inv : ∀ x ∈ D, B x ∈ D)
    (comm : ∀ x ∈ D, J x = Complex.I • (H (B x) - B (H x)))
    (t : ℝ) : ∀ x, F.U (-t) (B (F.U t x)) = B x + displacement hf J t x := by
  apply funext_iff.mp
  refine Continuous.ext_on hd (by fun_prop) (by fun_prop) ?_
  intro x hx
  apply ext_inner_left ℂ
  intro y
  suffices h : ∀ y ∈ D, ⟪y,F.U (-t) (B (F.U t x))⟫ = ⟪y,B x + displacement hf J t x⟫ by
    exact congrFun (Continuous.ext_on hd (f := fun y => ⟪y,F.U (-t) (B (F.U t x))⟫)
      (g := fun y => ⟪y,B x + displacement hf J t x⟫) (by fun_prop) (by fun_prop)
      (fun z hz => h z hz)) y
  intro z hz
  have adj (s : ℝ) (u v : Space ι) : ⟪u,F.U (-s) v⟫ = ⟪F.U s u,v⟫ := by
    rw [← F.ip s u (F.U (-s) v),g.cancel]
  have der : ∀ s, HasDerivAt
      (fun r => ⟪F.U r z,B (F.U r x)⟫ - ⟪z,displacement hf J r x⟫) 0 s := by
    intro s
    have h₁ := (sol.eqn z hz s).inner ℂ
      ((B.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (sol.eqn x hx s))
    have h₂ := (hasDerivAt_const s z).inner ℂ (disp_deriv hf J s x)
    have h := h₁.sub h₂
    simp only [ContinuousLinearMap.coe_restrictScalars',Function.comp_def,Pi.sub_def,heis,
      adj,inner_zero_left,add_zero,comm _ (sol.inv x hx s),map_smul,inner_smul_left,
      inner_smul_right,inner_sub_right,sym _ (sol.inv z hz s) _ (inv _ (sol.inv x hx s)),
      map_neg,Complex.conj_I] at h
    convert h using 1
    ring
  have e := is_const_of_deriv_eq_zero (fun r => (der r).differentiableAt)
    (fun r => (der r).deriv) t 0
  have zero : displacement hf J 0 x = 0 := by change disp F J 0 x = 0; simp [disp]
  rw [zero,inner_zero_right,sub_zero,F.init,F.init] at e
  rw [adj,inner_add_right,← e,sub_add_cancel]

#print axioms boundedObservable
end Ballistic
