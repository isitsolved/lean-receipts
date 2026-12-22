module
public import Localisation_I_Dynamics_v001
@[expose] public section
noncomputable section
namespace Ballistic
open Filter Set MeasureTheory
open scoped Topology ComplexConjugate ComplexInnerProductSpace lp

abbrev Config (d : ℕ) := Lattice d → ℝ
abbrev State (d : ℕ) := Space (Lattice d)
abbrev Field (d : ℕ) := Config d → Op (Lattice d)
abbrev law (d : ℕ) (μ : Measure ℝ) := Measure.infinitePi (fun _ : Lattice d => μ)

variable {d : ℕ}
def tr (a : Lattice d) := shift (Equiv.addRight a)
def env (a : Lattice d) := MeasurableEquiv.piCongrLeft
    (fun _ : Lattice d => ℝ) (Equiv.addRight a).symm

theorem tr_at (a : Lattice d) (x : State d) (i : Lattice d) : tr a x i = x (i+a) := rfl

theorem env_at (a : Lattice d) (ω : Config d) (i : Lattice d) : env a ω i = ω (i+a) := by
  rw [env,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_eq_cast]
  exact cast_eq _ _

theorem env_add (a b : Lattice d) (ω : Config d) : env b (env a ω) = env (b+a) ω := by
  funext i; simp only [env_at,add_assoc]

theorem env_zero (ω : Config d) : env 0 ω = ω := by funext i; simp [env_at]

theorem stationary (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : Lattice d) :
    MeasurePreserving (env a) (law d μ) (law d μ) :=
  ⟨(env a).measurable, Measure.infinitePi_map_piCongrLeft (fun _ => μ) (Equiv.addRight a).symm⟩

theorem tr_norm (a : Lattice d) (x : State d) : ‖tr a x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),show ⟪tr a x,tr a x⟫ = ⟪x,x⟫ from
    permuteIP _ x x,← norm_eq_sqrt_re_inner]

theorem tr_site (a i : Lattice d) : tr a (site (i+a)) = site i := by
  apply lp.ext; funext k
  rw [tr_at]
  by_cases h : k = i
  · subst k; simp [site]
  · simp [site,lp.single_apply_ne _ _ _ h,lp.single_apply_ne _ _ _ (show k+a ≠ i+a from
      fun e => h (add_right_cancel e))]

theorem tr_inv (a : Lattice d) (x : State d) : tr (-a) (tr a x) = x := by
  apply lp.ext; funext k; rw [tr_at,tr_at,add_assoc,neg_add_cancel,add_zero]

def Cov (A : Field d) : Prop := ∀ a ω x, A (env a ω) (tr a x) = tr a (A ω x)

theorem tr_hop (a : Lattice d) (x : State d) : hopping d (tr a x) = tr a (hopping d x) := by
  apply lp.ext; funext i
  rw [tr_at]
  simp only [hopping,FunLike.coe_sum,Finset.sum_apply,FunLike.coe_add,Pi.add_apply]
  apply Finset.sum_congr rfl
  intro j _
  change x (i + Pi.single j 1 + a) + x (i - Pi.single j 1 + a) =
    x (i + a + Pi.single j 1) + x (i + a - Pi.single j 1)
  rw [add_right_comm,sub_add_eq_add_sub]

theorem cov_current (j : Fin d) : Cov (fun _ => currentOp j) := by
  intro a ω x
  apply lp.ext; funext i
  change Complex.I * x (i + Pi.single j 1 + a) + -Complex.I * x (i - Pi.single j 1 + a) =
    Complex.I * x (i + a + Pi.single j 1) + -Complex.I * x (i + a - Pi.single j 1)
  rw [add_right_comm,sub_add_eq_add_sub]

theorem cov_R (c t : ℝ) : Cov (fun ω : Config d => R (potential c ω) t) := by
  intro a ω x; apply lp.ext; funext i
  rw [tr_at,R_at,R_at,tr_at,potential,env_at,potential]

theorem cov_U (c t : ℝ) : Cov (fun ω : Config d => (andersonFlow c ω).U t) := by
  intro a ω x
  let q := potential c ω
  let r := potential c (env a ω)
  let L := hopping d
  have h : PathEq L r (fun s => tr a (wave L x q s)) := by
    intro s
    have k := ((tr a).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (wave_d L x q s)
    change HasDerivAt (fun s => tr a (wave L x q s)) (tr a (fieldOp L q s (wave L x q s))) s at k
    simp only [field_at,map_smul] at k ⊢
    unfold q r L at *
    rw [cov_R c s,tr_hop,cov_R c (-s)]
    exact k
  have he := uniquePath (hopReal d) (wave_eq L r (tr a x)) h (by simp) t
  change R r t (wave L (tr a x) r t) = tr a (R q t (wave L x q t))
  rw [he]; exact cov_R c t a ω _

theorem cov_disp (c : ℝ) (j : Fin d) (t : ℝ) :
    Cov (fun ω => displacement (andersonCont c ω) (currentOp j) t) := by
  intro a ω x
  change disp _ _ _ _ = tr a (disp _ _ _ _)
  unfold disp
  rw [← (tr a).intervalIntegral_comp_comm (((andersonCont c ω).heis _ _).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro s _
  simp only [heis]
  rw [cov_U c s,cov_current j a ω,cov_U c (-s)]

theorem cov_avg (c : ℝ) (j : Fin d) (t : ℝ) : Cov (fun ω => andersonAvg c j ω t) := by
  intro a ω x
  change t⁻¹ • displacement (andersonCont c _) (currentOp j) t (tr a x) =
    tr a (t⁻¹ • displacement (andersonCont c ω) (currentOp j) t x)
  rw [cov_disp c j t,ContinuousLinearMap.map_smul_of_tower]

#print axioms stationary
#print axioms cov_U
#print axioms cov_avg
end Ballistic
