module
public import Localisation_I_Pair_v001
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
/-!
# Common-domain generators and extension of the weak Duhamel identity
The generator is specified by values on D. No boundedness, basis of eigenvectors,
or domain membership of the limiting velocities is required.
-/
@[expose] public section
noncomputable section
namespace Ballistic
open Filter Set
open scoped Topology ComplexConjugate ComplexInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {K : E → E} {F G : Flow E K} {e : E} {b : ℝ}

def rhs (F G : Flow E K) (e : E) (b : ℝ) (x y : E) (t : ℝ) :=
  (-Complex.I * (b : ℂ)) * (conj ⟪e, F.U t x⟫ * ⟪e, G.U t y⟫)

theorem siteBound (F : Flow E K) (e x : E) (t : ℝ) :
    ‖⟪e,F.U t x⟫‖ ≤ ‖e‖ * ‖x‖ :=
  (norm_inner_le_norm _ _).trans_eq (by rw [F.norm])

theorem rhsBound (F G : Flow E K) (e : E) (b : ℝ) (x y x' y' : E) (t : ℝ) :
    dist (rhs F G e b x y t) (rhs F G e b x' y' t) ≤
    ‖-Complex.I * (b : ℂ)‖ *
    ((‖e‖ * ‖x - x'‖) * (‖e‖ * ‖y‖) + (‖e‖ * ‖x'‖) * (‖e‖ * ‖y - y'‖)) := by
  unfold rhs
  rw [dist_eq_norm, ← mul_sub, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [show ∀ a b c d : ℂ, a*b-c*d=(a-c)*b+c*(b-d) by intros; ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,← map_sub,Complex.norm_conj,Complex.norm_conj,
      ← inner_sub_right, ← inner_sub_right, ← map_sub, ← map_sub]
  exact add_le_add (mul_le_mul (siteBound ..) (siteBound ..) (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    (mul_le_mul (siteBound ..) (siteBound ..) (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)))

theorem crossOfCore {D : Set E} (hD : Dense D)
    (d : ∀ x ∈ D, ∀ y ∈ D, ∀ t, HasDerivAt (fun s => ⟪F.U s x,G.U s y⟫)
      (rhs F G e b x y t) t) : Cross F G e b := by
  intro x y
  obtain ⟨X,hX,lX⟩ := mem_closure_iff_seq_limit.mp (hD x)
  obtain ⟨Y,hY,lY⟩ := mem_closure_iff_seq_limit.mp (hD y)
  have hu : TendstoUniformly (fun n => rhs F G e b (X n) (Y n)) (rhs F G e b x y) atTop := by
    have h0 : Tendsto (fun n => ‖-Complex.I * (b : ℂ)‖ *
        ((‖e‖ * ‖x - X n‖) * (‖e‖ * ‖y‖) + (‖e‖ * ‖X n‖) * (‖e‖ * ‖y - Y n‖)))
        atTop (𝓝 0) := by
      simpa only [sub_self,norm_zero, mul_zero,zero_mul,add_zero] using
        ((((lX.const_sub x).norm.const_mul ‖e‖).mul_const (‖e‖ * ‖y‖)).add
          ((lX.norm.const_mul ‖e‖).mul ((lY.const_sub y).norm.const_mul ‖e‖))).const_mul
            ‖-Complex.I * (b : ℂ)‖
    apply Metric.tendstoUniformly_iff.mpr
    intro δ hδ
    filter_upwards [h0.eventually (gt_mem_nhds hδ)] with n hn t
    exact lt_of_le_of_lt (rhsBound ..) hn
  exact hasDerivAt_of_tendstoUniformly (f := fun n s => ⟪F.U s (X n),G.U s (Y n)⟫)
    (g := fun t => ⟪F.U t x,G.U t y⟫) hu (Eventually.of_forall fun n => d _ (hX n) _ (hY n))
    (fun t => (((F.U t).continuous.tendsto _).comp lX).inner
      (((G.U t).continuous.tendsto _).comp lY))

/-- D is the invariant domain of a strong solution. Values of H off D are unused. -/
structure Solves (F : Flow E K) (D : Set E) (H : E → E) : Prop where
  inv : ∀ x ∈ D, ∀ t, F.U t x ∈ D
  eqn : ∀ x ∈ D, ∀ t, HasDerivAt (fun r => F.U r x) (-Complex.I • H (F.U t x)) t

theorem rankOne {D : Set E} {H J : E → E} (hD : Dense D)
    (hf : Solves F D H) (hg : Solves G D J)
    (sym : ∀ x ∈ D, ∀ y ∈ D, ⟪H x,y⟫ = ⟪x,H y⟫)
    (pert : ∀ y ∈ D, J y = H y + ((b : ℂ) * ⟪e,y⟫) • e) :
    Cross F G e b := by
  apply crossOfCore hD
  intro x hx y hy t
  convert (hf.eqn x hx t).inner ℂ (hg.eqn y hy t) using 1
  unfold rhs
  rw [pert _ (hg.inv y hy t), inner_smul_right, inner_add_right, inner_smul_right,
    inner_smul_left, sym _ (hf.inv x hx t) _ (hg.inv y hy t), inner_conj_symm]
  simp only [map_neg,Complex.conj_I]
  ring

/-- The deterministic comparison on the closed orbit span, including unbounded
generators. All analytic input about asymptotic position is contained in Seen. -/
theorem pairOnDomain {D : Set E} {H J : E → E} (hD : Dense D)
    (hf : Solves F D H) (hg : Solves G D J)
    (sym : ∀ x ∈ D, ∀ y ∈ D, ⟪H x,y⟫ = ⟪x,H y⟫)
    (pert : ∀ y ∈ D, J y = H y + ((b : ℂ) * ⟪e,y⟫) • e)
    (he : K e = e) (hb : b ≠ 0) (A : Velocity F) (B : Velocity G)
    {R : ℝ → E → E} {p m : ℕ → ℝ}
    (hp : Tendsto p atTop atTop) (hm : Tendsto m atTop atBot)
    (ap : Seen A R p) (bp : Seen B R p)
    (am : Seen A R m) (bm : Seen B R m) :
    A.V e = 0 ∧ B.V e = 0 ∧
    (∀ x ∈ (Submodule.span ℂ (range (fun t => F.U t e))).topologicalClosure, A.V x = 0) ∧
    (∀ x ∈ (Submodule.span ℂ (range (fun t => G.U t e))).topologicalClosure, B.V x = 0) := by
  obtain ⟨ha, hb', h⟩ := twoSided (rankOne hD hf hg sym pert) he hb A B hp hm ap bp am bm
  have close (T : E →L[ℂ] E) (f : ℝ → E) (h : ∀ t, T (f t) = 0) :
      ∀ x ∈ (Submodule.span ℂ (range f)).topologicalClosure, T x = 0 := by
    intro x hx
    apply (show x ∈ LinearMap.ker T.toLinearMap from ?_)
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (isClosed_eq T.continuous continuous_const) hx
    rintro _ ⟨t,rfl⟩
    exact h t
  exact ⟨ha,hb',close _ _ (fun t => (h t).1),close _ _ (fun t => (h t).2)⟩

#print axioms rankOne
#print axioms pairOnDomain
end Ballistic
