import Physics.Quantum.Bosons

section
/-! Uniform estimates all the way to unbounded spectral frequencies.
No finite frequency cutoff is imposed. -/
namespace Equilibrium.Round
noncomputable section
open Single Equilibrium.Heat Filter Topology MeasureTheory
open FieldTheory.Scalar.RoundClosed FieldTheory.Scalar.RoundBasis FieldTheory.Scalar.RoundCollar
open FieldTheory.Scalar.RoundPositivity FieldTheory.Scalar.RoundParity
open FieldTheory.Vacuum.PolynomialSymmetry
open scoped lp Topology
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 200000

def decay (x t : ℝ) := Real.exp (-(t*x))
def speed (x t : ℝ) := -x * decay x t

theorem first (x t : ℝ) : HasDerivAt (decay x) (speed x t) t := by
  have h := ((hasDerivAt_id' t).mul_const x).neg.exp
  rw [one_mul, mul_comm _ (-x)] at h
  exact h

theorem second (x t : ℝ) : HasDerivAt (speed x) (x^2 * decay x t) t := by
  have e : x^2 * decay x t = -x * speed x t := by unfold speed; ring
  rw [e]
  exact (first x t).const_mul _

theorem weighted {x r u : ℝ} (hx : 0 ≤ x) (hr : 0 < r) (hu : r ≤ u) :
    x * decay x u ≤ 1/r := by
  rw [decay,Real.exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (Real.exp_pos _) hr,one_mul,mul_comm x]
  exact (mul_le_mul_of_nonneg_right hu hx).trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

theorem remainder {x t u : ℝ} (hx : 0 ≤ x) (ht : 0 < t) (hu : ‖u-t‖ ≤ t/2) :
    ‖decay x u - decay x t - (u-t)*speed x t‖ ≤ (1/(t/4))^2 * ‖u-t‖ * ‖u-t‖ := by
  let K := (1/(t/4))^2
  let S := Metric.closedBall t ‖u-t‖
  have hc : Convex ℝ S := convex_closedBall _ _
  have ct : t ∈ S := Metric.mem_closedBall_self (norm_nonneg _)
  have cu : u ∈ S := Metric.mem_closedBall.mpr (by rw [dist_eq_norm])
  have h2 (v : ℝ) (hv : v ∈ S) : ‖x^2 * decay x v‖ ≤ K := by
    have h := Metric.mem_closedBall.mp hv
    rw [Real.dist_eq] at h
    have hv' : t/4 ≤ v/2 := by
      rw [Real.norm_eq_abs] at hu
      linarith [(abs_le.mp (h.trans hu)).1]
    have bound := weighted hx (show 0 < t/4 by positivity) hv'
    have eq : decay x v = (decay x (v/2))^2 := by
      unfold decay
      rw [sq,← Real.exp_add]
      congr 1
      ring
    rw [eq,← mul_pow,Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (mul_nonneg hx (Real.exp_pos _).le) bound 2
  have h1 (v : ℝ) (hv : v ∈ S) : ‖speed x v - speed x t‖ ≤ K * ‖u-t‖ := by
    have h := hc.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ => (second x s).hasDerivWithinAt) h2 ct hv
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    rw [← dist_eq_norm]
    exact Metric.mem_closedBall.mp hv
  let F (s : ℝ) := decay x s - s * speed x t
  have diff (s : ℝ) : HasDerivAt F (speed x s - speed x t) s := by
    have h := (first x s).sub ((hasDerivAt_id' s).mul_const (speed x t))
    rw [one_mul] at h
    exact h
  have e : decay x u - decay x t - (u-t)*speed x t = F u - F t := by unfold F; ring
  rw [e]
  exact hc.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (diff s).hasDerivWithinAt) h1 ct cu

end
end Equilibrium.Round
end

section
namespace Equilibrium.Round
noncomputable section
open Single Equilibrium.Heat Filter Topology MeasureTheory
open FieldTheory.Scalar.RoundClosed FieldTheory.Scalar.RoundBasis FieldTheory.Scalar.RoundCollar
open FieldTheory.Scalar.RoundPositivity FieldTheory.Scalar.RoundParity
open FieldTheory.Vacuum.PolynomialSymmetry
open scoped lp Topology
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 200000

local notation "Space5" => Single.Field

theorem ext5 {u v : Space5} (h : ∀ k, coeff u k = coeff v k) : u = v := by
  apply (completedBasis 5).repr.injective
  apply lp.ext
  funext k
  simp only [HilbertBasis.repr_apply_apply,completedBasis_apply]
  exact h k

theorem coord (f : Space5) (k : Mode 5) : (completedBasis 5).repr f k = coeff f k := by
  rw [HilbertBasis.repr_apply_apply,completedBasis_apply]

theorem boundOp (U : Cov) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ f k, ‖coeff (U f) k‖ ≤ r * ‖coeff f k‖) : ‖U‖ ≤ r := by
  apply U.opNorm_le_bound hr
  intro f
  let b := (completedBasis 5).repr
  calc
    ‖U f‖ = ‖b (U f)‖ := (b.norm_map _).symm
    _ ≤ ‖(r:ℂ) • b f‖ := lp.norm_mono (by norm_num) (by
      intro k
      change ‖b (U f) k‖ ≤ ‖(r:ℂ) * (b f k)‖
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hr,coord,coord]
      exact h f k)
    _ = r * ‖f‖ := by rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hr,b.norm_map]

theorem decay_bound (x t : ℝ) (hx : 0 ≤ x) : ‖decay x (max t 0)‖ ≤ 1 := by
  rw [decay,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (le_max_right ..) hx))

/-- Nonpositive arguments get the identity extension. All conclusions below
about the Cauchy problem concern nonnegative time only. -/
def heat (t : ℝ) : Cov := multiplier (fun x => decay x (max t 0)) 1 zero_le_one
  (fun k => decay_bound _ t (eigenvalue_nonneg k))

def slopeOp (t : ℝ) (ht : 0 < t) : Cov :=
  multiplier (fun x => speed x t) (1/t) (by positivity) (fun k => by
    have h := eigenvalue_nonneg k
    have p : 0 ≤ decay (eigenvalue k) t := (Real.exp_pos _).le
    rw [speed,neg_mul,norm_neg,Real.norm_of_nonneg (mul_nonneg h p)]
    exact weighted h ht le_rfl)

theorem heat_coeff (t : ℝ) (f : Space5) (k : Mode 5) :
    coeff (heat t f) k = (decay (eigenvalue k) (max t 0):ℂ) * coeff f k :=
  multiplier_coeff ..

theorem slope_coeff (t : ℝ) (ht : 0 < t) (f : Space5) (k : Mode 5) :
    coeff (slopeOp t ht f) k = (speed (eigenvalue k) t:ℂ) * coeff f k :=
  multiplier_coeff ..

theorem heat_zero (f : Space5) : heat 0 f = f := by
  apply ext5
  intro k
  simp [heat_coeff,decay]

theorem heat_add {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (f : Space5) :
    heat (t+s) f = heat t (heat s f) := by
  apply ext5
  intro k
  rw [heat_coeff,heat_coeff,heat_coeff,max_eq_left ht,max_eq_left hs,
    max_eq_left (add_nonneg ht hs)]
  simp only [decay,add_mul,neg_add,Real.exp_add,Complex.ofReal_mul,mul_assoc]

theorem contract (t : ℝ) : ‖heat t‖ ≤ 1 := by
  refine boundOp _ _ zero_le_one (fun f k => ?_)
  rw [heat_coeff,norm_mul,Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (decay_bound _ t (eigenvalue_nonneg k)) (norm_nonneg _)

end
end Equilibrium.Round
end

section
namespace Equilibrium.Round
noncomputable section
open Single Equilibrium.Heat Filter Topology MeasureTheory
open FieldTheory.Scalar.RoundClosed FieldTheory.Scalar.RoundBasis FieldTheory.Scalar.RoundCollar
open FieldTheory.Scalar.RoundPositivity FieldTheory.Scalar.RoundParity
open FieldTheory.Vacuum.PolynomialSymmetry
open scoped lp Topology
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 200000

local notation "Space5" => Single.Field

/-- The all-mode limit is continuous in the Hilbert norm, including at zero. -/
theorem strong (f : Space5) : Continuous (fun t => heat t f) := by
  let b := (completedBasis 5).repr
  have point (s : ℝ) (i : Mode 5) : b (heat s f) i =
      (decay (eigenvalue i) (max s 0) : ℂ) * b f i := by
    rw [coord,coord,heat_coeff]
  have small (s : ℝ) (i : Mode 5) : ‖b (heat s f) i‖ ≤ ‖b f i‖ := by
    rw [point,norm_mul,Complex.norm_real]
    exact mul_le_of_le_one_left (norm_nonneg _) (decay_bound _ s (eigenvalue_nonneg i))
  refine continuous_iff_continuousAt.mpr (fun t => ?_)
  change Tendsto (fun s => heat s f) (𝓝 t) (𝓝 (heat t f))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let err (s : ℝ) (i : Mode 5) := ‖b (heat s f) i - b (heat t f) i‖ ^ 2
  have hsum : Summable (fun i => ‖b f i‖ ^ 2) := by
    simpa using (lp.memℓp (b f)).summable (by norm_num : 0 < (2 : ENNReal).toReal)
  have hpoint (i : Mode 5) : Tendsto (fun s => err s i) (𝓝 t) (𝓝 0) := by
    have hc : Continuous (fun s => err s i) := by
      simp only [err, point, decay]
      fun_prop
    simpa [ContinuousAt,err] using hc.continuousAt (x := t)
  have hbd (s : ℝ) (i : Mode 5) : ‖err s i‖ ≤ 4 * ‖b f i‖ ^ 2 := by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h := (norm_sub_le (b (heat s f) i) (b (heat t f) i)).trans
      (add_le_add (small s i) (small t i))
    calc
      _ ≤ (‖b f i‖ + ‖b f i‖)^2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = _ := by ring
  have ht : Tendsto (fun s => ∑' i, err s i) (𝓝 t) (𝓝 (0 : ℝ)) := by
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence
      (hsum.mul_left 4) hpoint (Eventually.of_forall hbd)
  have hnorm (s : ℝ) : Real.sqrt (∑' i, err s i) = ‖heat s f - heat t f‖ := by
    have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal)
      (b (heat s f) - b (heat t f))
    have heq : ‖b (heat s f) - b (heat t f)‖^2 = ∑' i, err s i := by
      simpa [err] using h
    rw [← heq, Real.sqrt_sq (norm_nonneg _),← map_sub,b.norm_map]
  simpa only [Function.comp_def, hnorm, Real.sqrt_zero] using
    (Real.continuous_sqrt.continuousAt.tendsto.comp ht)

end
end Equilibrium.Round
end

section
namespace Equilibrium.Round
noncomputable section
open Single Equilibrium.Heat Filter Topology MeasureTheory
open FieldTheory.Scalar.RoundClosed FieldTheory.Scalar.RoundBasis FieldTheory.Scalar.RoundCollar
open FieldTheory.Scalar.RoundPositivity FieldTheory.Scalar.RoundParity
open FieldTheory.Vacuum.PolynomialSymmetry
open scoped lp Topology
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 200000

local notation "Space5" => Single.Field

theorem boundError {t u : ℝ} (ht : 0 < t) (hu : ‖u-t‖ ≤ t/2) :
    ‖heat u - heat t - (u-t) • slopeOp t ht‖ ≤
      (1/(t/4))^2 * ‖u-t‖ * ‖u-t‖ := by
  have hu' : 0 ≤ u := by
    rw [Real.norm_eq_abs] at hu
    linarith [(abs_le.mp hu).1]
  apply boundOp _ _ (by positivity)
  intro f k
  have e : coeff ((heat u - heat t - (u-t) • slopeOp t ht) f) k =
      ((decay (eigenvalue k) u - decay (eigenvalue k) t -
       (u-t)*speed (eigenvalue k) t:ℝ):ℂ) * coeff f k := by
    let r : Space5 →L[ℝ] ℂ := (innerSL ℂ (fullMode k)).restrictScalars ℝ
    change r (heat u f - heat t f - (u-t) • (slopeOp t ht f)) = _
    rw [map_sub,map_sub,map_smul,Complex.real_smul]
    change coeff (heat u f) k - coeff (heat t f) k -
      ((u-t:ℝ):ℂ) * coeff (slopeOp t ht f) k = _
    rw [heat_coeff,heat_coeff,slope_coeff,max_eq_left hu',max_eq_left ht.le]
    simp only [Complex.ofReal_sub,Complex.ofReal_mul,sub_mul,mul_assoc]
  rw [e,norm_mul,Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (remainder (eigenvalue_nonneg k) ht hu) (norm_nonneg _)

theorem derivative {t : ℝ} (ht : 0 < t) :
    HasDerivAt heat (slopeOp t ht) t := by
  rw [hasDerivAt_iff_tendsto]
  let K := (1/(t/4))^2
  have lim : Tendsto (fun u => K * ‖u-t‖) (𝓝 t) (𝓝 0) := by
    have e : Continuous (fun u => K * ‖u-t‖) := by fun_prop
    simpa using e.tendsto t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall (fun u => by positivity)) ?_
  filter_upwards [Metric.ball_mem_nhds t (show 0 < t/2 by positivity)] with u hu
  rw [Metric.mem_ball,dist_eq_norm] at hu
  calc
    _ ≤ ‖u-t‖⁻¹ * (K * ‖u-t‖ * ‖u-t‖) :=
      mul_le_mul_of_nonneg_left (boundError ht hu.le) (by positivity)
    _ = K * ‖u-t‖ := by
      by_cases h : ‖u-t‖ = 0
      · rw [h]; ring
      field_simp

theorem apply_derivative {t : ℝ} (ht : 0 < t) (f : Space5) :
    HasDerivAt (fun r => heat r f) (slopeOp t ht f) t := by
  let ev : Cov →L[ℂ] Space5 := ContinuousLinearMap.apply ℂ Space5 f
  exact (ev.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (derivative ht)

theorem heat_equation {t : ℝ} (ht : 0 < t) (f : Space5) :
    ∃! v, (heat t f, v) ∈ closure coreGraph ∧
      HasDerivAt (fun r => heat r f) (-v) t := by
  refine ⟨-(slopeOp t ht f),⟨?_,by rw [neg_neg]; exact apply_derivative ht f⟩,?_⟩
  · rw [graph_closure_exact]
    intro k
    change coeff (-(slopeOp t ht f)) k = (eigenvalue k : ℂ) * coeff (heat t f) k
    have aux (x : Space5) : coeff (-x) k = -coeff x k := inner_neg_right ..
    rw [aux,heat_coeff,slope_coeff,max_eq_left ht.le,speed,Complex.ofReal_mul,Complex.ofReal_neg]
    ring
  · intro v hv
    have e := hv.2.unique (apply_derivative ht f)
    exact neg_eq_iff_eq_neg.mp e

end
end Equilibrium.Round
end

section
namespace Equilibrium.Round
noncomputable section
open Single Equilibrium.Heat Filter Topology MeasureTheory
open FieldTheory.Scalar.RoundClosed FieldTheory.Scalar.RoundBasis FieldTheory.Scalar.RoundCollar
open FieldTheory.Scalar.RoundPositivity FieldTheory.Scalar.RoundParity
open FieldTheory.Vacuum.PolynomialSymmetry
open scoped lp Topology
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 200000

local notation "Space5" => Single.Field

/-- Two different spectral points exist on this Hilbert space. -/
theorem two_points : ∃ i j : Mode 5, eigenvalue i = 0 ∧ 0 < eigenvalue j := by
  have aux (x : Space5) (hx : x ≠ 0) : ∃ k, coeff x k ≠ 0 := by
    by_contra! h
    apply hx
    exact ext5 (fun k => by rw [h]; exact (inner_zero_right ..).symm)
  have ne : even (d:=5) ≠ 0 := by
    intro h
    have e := (even_odd_norm (0:Ix)).symm
    rw [h,norm_zero] at e
    exact odd_nonzero (0:Ix) (norm_eq_zero.mp (by nlinarith))
  obtain ⟨i,hi⟩ := aux _ ne
  obtain ⟨j,hj⟩ := aux _ (odd_nonzero (0:Ix))
  refine ⟨i,j,?_,lt_of_le_of_ne (eigenvalue_nonneg j) (fun h =>
    hj (zero_mode_odd_coeff (by decide) (0:Ix) j h.symm))⟩
  have h := even_graph_zero (d:=5)
  rw [graph_closure_exact] at h
  have hg : coeff (0:Space5) i = (eigenvalue i:ℂ) * coeff even i := h i
  have hz : coeff (0:Space5) i = 0 := inner_zero_right ..
  rw [hz] at hg
  exact_mod_cast (mul_eq_zero.mp hg.symm).resolve_right hi

/-- The entries are inverse amplitude and positive shift. The readout uses
only two diagonal matrix elements. Neither parameter is supplied. -/
def line (p : Cal × Cal) (x : ℝ) : ℝ := p.1.val * (x + p.2.val)
def readsPair (C : Cov) (p : Cal × Cal) : Prop :=
  ∃ i j : Mode 5, eigenvalue i = 0 ∧ 0 < eigenvalue j ∧
    coeff (C (fullMode i)) i = ((line p (eigenvalue i))⁻¹:ℝ) ∧
    coeff (C (fullMode j)) j = ((line p (eigenvalue j))⁻¹:ℝ)

def presents (C : Cov) (p : Cal × Cal) : Prop :=
  ∀ f, C f = ((p.1.val⁻¹:ℝ):ℂ) • massiveResolvent p.2.val p.2.property f

theorem readout {C : Cov} {p : Cal × Cal} (hp : presents C p) (k : Mode 5) :
    coeff (C (fullMode k)) k = ((line p (eigenvalue k))⁻¹:ℝ) := by
  have one : coeff (fullMode k) k = 1 := by
    unfold coeff
    rw [inner_self_eq_norm_sq_to_K,orthonormal_fullMode.norm_eq_one]
    norm_num
  have cs (x : Space5) (a : ℂ) : coeff (a • x) k = a * coeff x k := inner_smul_right ..
  rw [hp,cs,massiveResolvent_coeff,one,mul_one,line,mul_inv,Complex.ofReal_mul]

theorem probes_exact {C : Cov} {p : Cal × Cal} (hp : presents C p) (q : Cal × Cal) :
    readsPair C q ↔ q = p := by
  constructor
  · rintro ⟨i,j,hi,hj,ei,ej⟩
    have a := inv_injective (Complex.ofReal_injective ((readout hp i).symm.trans ei))
    have b := inv_injective (Complex.ofReal_injective ((readout hp j).symm.trans ej))
    simp only [line,hi,zero_add] at a b
    have e : q.1.val = p.1.val := by
      apply mul_right_cancel₀ hj.ne'
      linarith only [a,b]
    rw [e] at a
    exact Prod.ext (Subtype.ext e) (Subtype.ext (mul_left_cancel₀ p.1.property.ne' a.symm))
  · rintro rfl
    obtain ⟨i,j,hi,hj⟩ := two_points
    exact ⟨i,j,hi,hj,readout hp i,readout hp j⟩

end
end Equilibrium.Round
end

section
namespace Equilibrium.Round
noncomputable section
open Single Equilibrium.Heat Filter Topology MeasureTheory
open FieldTheory.Scalar.RoundClosed FieldTheory.Scalar.RoundBasis FieldTheory.Scalar.RoundCollar
open FieldTheory.Scalar.RoundPositivity FieldTheory.Scalar.RoundParity
open FieldTheory.Vacuum.PolynomialSymmetry
open scoped lp Topology
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 200000

local notation "Space5" => Single.Field

def generator (C : Cov) : Set (Space5 × Space5) :=
  {w | ∃ p : Cal × Cal, readsPair C p ∧
    C (w.2 + (p.2.val:ℂ) • w.1) = ((p.1.val⁻¹:ℝ):ℂ) • w.1}

theorem recover {C : Cov} {p : Cal × Cal} (hp : presents C p) :
    generator C = closure coreGraph := by
  ext ⟨x,v⟩
  have key := massiveResolvent_iff p.2.val p.2.property (v + (p.2.val:ℂ) • x) x
  rw [add_sub_cancel_right] at key
  rw [key]
  constructor
  · rintro ⟨q,k,h⟩
    have e := (probes_exact hp _).mp k
    subst q
    change C (v + (p.2.val:ℂ) • x) = ((p.1.val⁻¹:ℝ):ℂ) • x at h
    rw [hp] at h
    exact smul_right_injective Space5
      (show ((p.1.val⁻¹:ℝ):ℂ) ≠ 0 by exact_mod_cast inv_ne_zero p.1.property.ne') h.symm
  · intro h
    refine ⟨p,(probes_exact hp _).mpr rfl,?_⟩
    change C (v + (p.2.val:ℂ) • x) = ((p.1.val⁻¹:ℝ):ℂ) • x
    rw [hp,← h]

theorem parameters {C : Cov} (hc : C ∈ Observables.massiveCovariances 5) :
    (∃! p, readsPair C p) ∧ (∀ p, readsPair C p ↔ presents C p) ∧
    generator C = closure coreGraph := by
  obtain ⟨b,s,hb,hs,law⟩ := hc
  let p : Cal × Cal := (⟨b,hb⟩,⟨s,hs⟩)
  have hp : presents C p := law
  refine ⟨⟨_,(probes_exact hp _).mpr rfl,fun q => (probes_exact hp q).mp⟩,?_,recover hp⟩
  intro q
  refine ⟨fun e => ?_, fun h => (probes_exact h _).mpr rfl⟩
  rwa [(probes_exact hp q).mp e]

/-- A strong solution on the half-line, encoded by any extension to ℝ.
No derivative at zero or semigroup law enters this definition. -/
def solves (C : Cov) (f : Space5) (u : ℝ → Space5) : Prop :=
  u 0 = f ∧ ContinuousWithinAt u (Set.Ici 0) 0 ∧
  ∀ t : ℝ, 0 < t → ∃ v, (u t,v) ∈ generator C ∧ HasDerivAt u (-v) t

theorem solution {C : Cov} (hc : C ∈ Observables.massiveCovariances 5) (f : Space5) :
    solves C f (fun r => heat r f) := by
  have e := (parameters hc).2.2
  refine ⟨heat_zero f,(strong f).continuousWithinAt,fun t ht => ?_⟩
  rw [e]
  exact (heat_equation ht f).exists

end
end Equilibrium.Round
end

section
namespace Equilibrium.Round
noncomputable section
open Single Equilibrium.Heat Filter Topology MeasureTheory
open FieldTheory.Scalar.RoundClosed FieldTheory.Scalar.RoundBasis FieldTheory.Scalar.RoundCollar
open FieldTheory.Scalar.RoundPositivity FieldTheory.Scalar.RoundParity
open FieldTheory.Vacuum.PolynomialSymmetry
open scoped lp Topology
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 200000

local notation "Space5" => Single.Field

/-- Uniqueness among all strong solutions, even when the proposed
solution is not presented by linear maps. -/
theorem only {C : Cov} (hc : C ∈ Observables.massiveCovariances 5)
    {f : Space5} {u : ℝ → Space5} (hu : solves C f u) :
    Set.EqOn u (fun r => heat r f) (Set.Ici 0) := by
  intro t ht
  rcases (show 0 ≤ t from ht).eq_or_lt with rfl|pos
  · exact hu.1.trans (heat_zero f).symm
  apply ext5
  intro k
  let r : Space5 →L[ℝ] ℂ := (innerSL ℂ (fullMode k)).restrictScalars ℝ
  let x := eigenvalue k
  let g (s : ℝ) := (Real.exp (s*x) : ℂ) * r (u s)
  have deriv0 (s : ℝ) (hs : 0 < s) : HasDerivAt g 0 s := by
    obtain ⟨v,vg,vd⟩ := hu.2.2 s hs
    rw [(parameters hc).2.2,graph_closure_exact] at vg
    have eq : r v = (x : ℂ) * r (u s) := vg k
    have h := (((hasDerivAt_id' s).mul_const x).exp.ofReal_comp).mul
      (r.hasFDerivAt.comp_hasDerivAt s vd)
    refine h.congr_deriv ?_
    rw [map_neg,eq,one_mul,Complex.ofReal_mul,Function.comp_apply]
    ring
  have const (s : ℝ) (hs : 0 < s) : g s = g t := by
    refine isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0:ℝ)).isPreconnected
      ?_ ?_ hs pos
    · exact fun u' h => (deriv0 u' h).differentiableAt.differentiableWithinAt
    · exact fun {u'} h => (deriv0 u' h).deriv
  have ct : ContinuousWithinAt g (Set.Ici 0) 0 := by
    have ce : Continuous (fun s : ℝ => (Real.exp (s*x) : ℂ)) := by fun_prop
    exact ce.continuousWithinAt.mul (r.continuous.continuousAt.comp_continuousWithinAt hu.2.1)
  have lim : Tendsto g (𝓝[>] 0) (𝓝 (g t)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (const s hs).symm
  have key := tendsto_nhds_unique (ct.mono Set.Ioi_subset_Ici_self).tendsto lim
  simp only [g,zero_mul,Real.exp_zero,Complex.ofReal_one,one_mul,hu.1] at key
  change r (u t) = coeff (heat t f) k
  rw [heat_coeff,max_eq_left pos.le,decay,Real.exp_neg,Complex.ofReal_inv]
  change r (u t) = (Real.exp (t*x) : ℂ)⁻¹ * r f
  rw [key,inv_mul_cancel_left₀ (by exact_mod_cast (Real.exp_pos (t*x)).ne')]

theorem exact_solutions {C : Cov} (hc : C ∈ Observables.massiveCovariances 5)
    (f : Space5) (u : ℝ → Space5) :
    solves C f u ↔ Set.EqOn u (fun t => heat t f) (Set.Ici 0) := by
  refine ⟨only hc,fun e => ?_⟩
  have q := solution hc f
  have at0 := e (show (0:ℝ) ∈ Set.Ici 0 by simp)
  refine ⟨at0.trans q.1,q.2.1.congr e at0,fun t ht => ?_⟩
  obtain ⟨v,hv,hd⟩ := q.2.2 t ht
  refine ⟨v,?_,hd.congr_of_eventuallyEq ?_⟩
  · rw [e (Set.mem_Ici.mpr ht.le)]
    exact hv
  · filter_upwards [lt_mem_nhds ht] with s hs
    exact e (Set.mem_Ici.mpr (le_of_lt hs))

end
end Equilibrium.Round
end

section
namespace Equilibrium.Round
noncomputable section
open Single Equilibrium.Heat Filter Topology MeasureTheory
open FieldTheory.Scalar.RoundClosed FieldTheory.Scalar.RoundBasis FieldTheory.Scalar.RoundCollar
open FieldTheory.Scalar.RoundPositivity FieldTheory.Scalar.RoundParity
open FieldTheory.Vacuum.PolynomialSymmetry
open scoped lp Topology
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 200000

local notation "Space5" => Single.Field

/-- Equality is on the whole time half-line, not on arbitrary extensions. -/
abbrev Path := Set.Ici (0:ℝ) → Space5

def trajectory (C : Cov) (f : Space5) (u : Path) : Prop :=
  ∃ v : ℝ → Space5, solves C f v ∧ ∀ t : Set.Ici (0:ℝ), u t = v t.val

theorem unique_path {C : Cov} (hc : C ∈ Observables.massiveCovariances 5) (f : Space5) :
    ∃! u, trajectory C f u := by
  refine ⟨fun t => heat t.val f, ⟨_,solution hc f,fun _ => rfl⟩,?_⟩
  rintro u ⟨v,h,e⟩
  exact funext (fun t => (e t).trans (only hc h t.property))

structure HeatFacts (z : Candidate) : Prop where
  extraction : ∀ h C, C ∈ (z.1 h).scalars →
    (∃! p, readsPair C p) ∧ (∀ p, readsPair C p ↔ presents C p) ∧
    generator C = closure coreGraph
  paths : ∀ h C, C ∈ (z.1 h).scalars → ∀ f,
    (∃! u, trajectory C f u) ∧
    (∀ v, solves C f v ↔ Set.EqOn v (fun t => heat t f) (Set.Ici 0))
  start : ∀ f, heat 0 f = f
  bounded : ∀ t, ‖heat t‖ ≤ 1
  compose : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ f, heat (s+t) f = heat s (heat t f)
  continuous : ∀ f : Space5, Continuous (fun t => heat t f)
  derivativeOp : ∀ t ht, HasDerivAt heat (slopeOp t ht) t
  differential : ∀ t : ℝ, 0 < t → ∀ f : Space5, ∃! v,
    (heat t f, v) ∈ closure coreGraph ∧ HasDerivAt (fun r => heat r f) (-v) t

end
end Equilibrium.Round
end
