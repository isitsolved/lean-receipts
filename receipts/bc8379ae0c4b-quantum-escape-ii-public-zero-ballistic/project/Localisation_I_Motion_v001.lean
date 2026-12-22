module
public import Localisation_I_Gauge_v001
@[expose] public section
noncomputable section
namespace Ballistic
open Filter Set MeasureTheory
open scoped Topology ComplexConjugate ComplexInnerProductSpace lp

/-! Recover the domain of unbounded position by strong differentiation at zero. -/
variable {ι : Type*} {F : Flow (Space ι) K}

theorem disp_scale (hf : FlowCont F) (J : Op ι) (t : ℝ) (x : Space ι) (z : ℂ) (h : ℝ) :
    displacement hf (z • h • J) t x = h • z • displacement hf J t x := by
  change disp F _ t x = h • z • disp F _ t x
  simp only [disp,heis,FunLike.coe_smul,Pi.smul_apply,map_smul,
    ContinuousLinearMap.map_smul_of_tower,intervalIntegral.integral_smul]
  rw [smul_comm]

theorem linear_factor {f : ℝ → Space ι} (hf : Continuous f) :
    HasDerivAt (fun h => h • f h) (f 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  apply ((hf.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))).congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  simp only [zero_add,zero_smul,sub_zero,inv_smul_smul₀ (show h ≠ 0 from hh)]

variable {d : ℕ} {G : Flow (Space (Lattice d)) K}
theorem twist_cont (hg : FlowCont G) (j : Fin d) (t : ℝ) (x : Space (Lattice d)) :
    Continuous fun h => displacement hg (twist j h) t x := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun h s => heis G (twist j h) x s)
  have a : Continuous fun p : ℝ × ℝ => G.U p.2 x := (hg x).comp continuous_snd
  apply hg.joint continuous_snd.neg
  simp only [twist,ContinuousLinearMap.comp_apply,FunLike.coe_add,Pi.add_apply,
    FunLike.coe_smul,Pi.smul_apply]
  exact R_cont continuous_const continuous_fst
    ((((coeff_cont 1).comp continuous_fst).smul ((shift (move j)).continuous.comp a)).add
     (((coeff_cont (-1)).comp continuous_fst).smul ((shift (move j).symm).continuous.comp a)))

theorem andersonCont (c : ℝ) (ω : Lattice d → ℝ) : FlowCont (andersonFlow c ω) :=
  evolution_cont (hopReal d) _

theorem andersonGroup (c : ℝ) (ω : Lattice d → ℝ) : GroupLaw (andersonFlow c ω) :=
  evolution_group (hopReal d) _

theorem twist_integral (c : ℝ) (ω : Lattice d → ℝ) (j : Fin d) (t h : ℝ)
    (x : Space (Lattice d)) :
    (andersonFlow c ω).U (-t) (R (coordinate j) h ((andersonFlow c ω).U t x)) =
    R (coordinate j) h x +
      h • -Complex.I • displacement (andersonCont c ω) (twist j h) t x := by
  rw [← disp_scale]
  refine boundedObservable (andersonCont c ω) (andersonGroup c ω) (domDense _)
    (andersonSolves c ω) ?_ _ _ (diag_inv _ _ _) ?_ t x
  · intro u hu v hv
    rw [ham,ham,inner_add_left,inner_add_right,hopSymm,diagSymm _ u hu v hv]
  · intro u hu
    rw [FunLike.coe_smul,Pi.smul_apply,FunLike.coe_smul,Pi.smul_apply,gauge_comm c ω j h u hu,
      neg_smul,← smul_neg,neg_sub]

theorem position_motion (c : ℝ) (ω : Lattice d → ℝ) (j : Fin d) (t : ℝ)
    (x : Space (Lattice d)) (hx : x ∈ dom (coordinate j)) :
    (andersonFlow c ω).U t x ∈ dom (coordinate j) ∧
    (andersonFlow c ω).U (-t) (diag (coordinate j) ((andersonFlow c ω).U t x)) =
      diag (coordinate j) x + displacement (andersonCont c ω) (currentOp j) t x := by
  let U := andersonFlow c ω
  let X := coordinate j
  let hf := andersonCont c ω
  have g := andersonGroup c ω
  have z := linear_factor (f := fun h => -Complex.I • displacement hf (twist j h) t x)
    ((continuous_const (y := -Complex.I)).smul (twist_cont hf j t x))
  rw [twist_zero] at z
  have hd := ((U.U t).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 ((R_deriv hx).add z)
  have hd' : HasDerivAt (fun h => R X h (U.U t x))
      (U.U t (-Complex.I • (diag X x + displacement hf (currentOp j) t x))) 0 := by
    have e : (fun h => R X h (U.U t x)) = (fun h => U.U t (R X h x +
        h • -Complex.I • displacement hf (twist j h) t x)) := by
      funext h
      rw [← twist_integral c ω j t h x]
      exact (g.cancel t _).symm
    rw [e,smul_add]; exact hd
  have hy := diag_converse hd'
  refine ⟨hy,?_⟩
  have a := (R_deriv hy).unique hd'
  rw [map_smul] at a
  have e := smul_right_injective _ (neg_ne_zero.mpr Complex.I_ne_zero) a
  change U.U (-t) (diag X (U.U t x)) = _
  rw [e,g,neg_add_cancel,U.init]

#print axioms position_motion
end Ballistic
