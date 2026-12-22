module
public import Localisation_I_Position_v001
/-!
# A common limit of scaled positions is automatically a candidate velocity
-/
@[expose] public section
noncomputable section
namespace Ballistic
open Filter Set
open scoped lp Topology ComplexConjugate ComplexInnerProductSpace
variable {ι : Type*} {X : ι → ℝ} {F : Flow (Space ι) K}
  {V : Space ι →L[ℂ] Space ι}

def GroupLaw (F : Flow (Space ι) K) : Prop :=
  ∀ t s x, F.U t (F.U s x) = F.U (t+s) x

theorem Solves.groupLaw {H : Space ι → Space ι} {D : Set (Space ι)}
    (h : Solves F D H) (hd : Dense D)
    (sym : ∀ x ∈ D, ∀ y ∈ D, ⟪H x,y⟫ = ⟪x,H y⟫) : GroupLaw F := by
  intro t s
  apply funext_iff.mp
  refine Continuous.ext_on hd (by fun_prop) (by fun_prop) ?_
  intro x hx
  let z (r : ℝ) := F.U r (F.U s x) - F.U (r+s) x
  have dz : ∀ r, HasDerivAt z (-Complex.I • H (F.U r (F.U s x)) -
      -Complex.I • H (F.U (r+s) x)) r := by
    intro r
    have h₂ := (h.eqn x hx (r+s)).scomp r ((hasDerivAt_id' r).add_const s)
    simpa only [one_smul,Function.comp_def] using! (h.eqn _ (h.inv x hx s) r).sub h₂
  have d : ∀ r, HasDerivAt (fun u => ⟪z u,z u⟫) 0 r := by
    intro r
    convert (dz r).inner ℂ (dz r) using 1
    dsimp only [z]
    have a := h.inv _ (h.inv x hx s) r
    have b := h.inv x hx (r+s)
    simp only [inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,
      map_neg,Complex.conj_I,sym _ a _ a,sym _ a _ b,sym _ b _ a,sym _ b _ b]
    ring
  have eq := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt)
    (fun s => (d s).deriv) t 0
  have h0 : z 0 = 0 := by simp [z,F.init]
  rw [h0,inner_zero_left] at eq
  exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℂ)).mp eq)

theorem GroupLaw.cancel (h : GroupLaw F) (t : ℝ) (x : Space ι) :
    F.U t (F.U (-t) x) = x := by rw [h,add_neg_cancel,F.init]

theorem GroupLaw.adj (h : GroupLaw F) (t : ℝ) (x y : Space ι) :
    ⟪F.U (-t) x,y⟫ = ⟪x,F.U t y⟫ := by
  rw [← F.ip t (F.U (-t) x) y, h.cancel]

theorem K_K (x : Space ι) : K (K x) = x := by
  apply lp.ext; funext; simp

theorem K_ip (F : Flow (Space ι) K) (x y : Space ι) : ⟪K x,K y⟫ = ⟪y,x⟫ := by
  simpa only [F.init] using F.rev 0 x y

theorem K_cont (F : Flow (Space ι) K) : Continuous (@K ι) := by
  have h : Isometry (@K ι) := by
    apply isometry_iff_dist_eq.mpr
    intro x y
    have sub : K x - K y = K (x-y) := by apply lp.ext; funext; simp
    rw [dist_eq_norm,dist_eq_norm,sub,norm_eq_sqrt_re_inner (𝕜 := ℂ),K_ip F,
      ← norm_eq_sqrt_re_inner]
  exact h.continuous

theorem GroupLaw.reverse (h : GroupLaw F) (t : ℝ) (x : Space ι) :
    K (F.U t x) = F.U (-t) (K x) := by
  apply ext_inner_right ℂ; intro y
  rw [h.adj,← K_K y, K_ip F, F.rev]

theorem K_mem {x : Space ι} (hx : x ∈ dom X) : K x ∈ dom X := by
  exact ⟨K (diag X x), by intro i; simp [diag_apply hx]⟩

theorem K_scaled (t : ℝ) {x : Space ι} (hx : x ∈ dom X) :
    K (scaled X t x) = -scaled X (-t) (K x) := by
  apply lp.ext; funext i; simp [scaled_apply t hx,scaled_apply (-t) (K_mem hx),div_neg]

def pull (X : ι → ℝ) (F : Flow (Space ι) K) (t : ℝ) (x : Space ι) :=
  F.U (-t) (scaled X t (F.U t x))

/-- No parity, invariance, vanishing or commutation premise on V. -/
structure Limits (X : ι → ℝ) (F : Flow (Space ι) K)
    (V : Space ι →L[ℂ] Space ι) : Prop where
  inv : ∀ x ∈ dom X, ∀ t, F.U t x ∈ dom X
  pos : ∀ x ∈ dom X, Tendsto (fun t => pull X F t x) atTop (𝓝 (V x))
  neg : ∀ x ∈ dom X, Tendsto (fun t => pull X F t x) atBot (𝓝 (V x))

theorem pullSymm (g : GroupLaw F) (t : ℝ) {x y : Space ι}
    (hx : F.U t x ∈ dom X) (hy : F.U t y ∈ dom X) :
    ⟪pull X F t x,y⟫ = ⟪x,pull X F t y⟫ := by
  rw [pull,pull,g.adj,← F.ip t x (F.U (-t) _),g.cancel]
  simp only [scaled, ← Complex.coe_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    diagSymm X _ hx _ hy]

variable [DecidableEq ι]
theorem Limits.symm (h : Limits X F V) (g : GroupLaw F) (x y : Space ι) :
    ⟪V x,y⟫ = ⟪x,V y⟫ := by
  suffices eq : (fun a => fun b => ⟪V a,b⟫) = (fun a => fun b => ⟪a,V b⟫) from
    congrFun (congrFun eq x) y
  funext a b
  refine eqOn_closure₂ (f := fun a b => ⟪V a,b⟫) (g := fun a b => ⟪a,V b⟫)
    ?_ (by unfold Function.uncurry; fun_prop) (by unfold Function.uncurry; fun_prop) a (domDense X a) b (domDense X b)
  intro u hu v hv
  have i := (h.pos u hu).inner (𝕜 := ℂ) (tendsto_const_nhds (x := v))
  have j := (tendsto_const_nhds (x := u)).inner (𝕜 := ℂ) (h.pos v hv)
  exact tendsto_nhds_unique (i.congr fun t => pullSymm g t (h.inv u hu t) (h.inv v hv t)) j

theorem Limits.odd (h : Limits X F V) (g : GroupLaw F) : ∀ x, K (V x) = -(V (K x)) := by
  apply funext_iff.mp
  refine Continuous.ext_on (domDense X) ((K_cont F).comp V.continuous)
    (V.continuous.comp (K_cont F)).neg ?_
  intro x hx
  have i := ((K_cont F).tendsto _).comp (h.pos x hx)
  have j := ((h.neg (K x) (K_mem hx)).comp tendsto_neg_atTop_atBot).neg
  apply tendsto_nhds_unique _ j
  apply i.congr
  intro t
  simp only [Function.comp_apply,pull,g.reverse, K_scaled _ (h.inv x hx t),map_neg]

theorem Limits.comm (h : Limits X F V) (g : GroupLaw F) (s : ℝ) :
    ∀ x, V (F.U s x) = F.U s (V x) := by
  apply funext_iff.mp
  refine Continuous.ext_on (domDense X) (by fun_prop) (by fun_prop) ?_
  intro x hx
  have ht := tendsto_atTop_add_const_right atTop s tendsto_id
  have hfac : Tendsto (fun t : ℝ => 1 + s * t⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add
      (tendsto_inv_atTop_zero.const_mul s)
  have hl := hfac.smul (((F.U s).continuous.tendsto _).comp ((h.pos x hx).comp ht))
  rw [one_smul] at hl
  apply tendsto_nhds_unique (h.pos _ (h.inv x hx s))
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),ht.eventually (eventually_gt_atTop (0:ℝ))]
    with t ht0 hts
  change 0 < t+s at hts
  change (1+s*t⁻¹) • F.U s (pull X F (t+s) x) = pull X F t (F.U s x)
  rw [pull,pull,g,g,show s + -(t+s) = -t by ring,scaled,scaled,← Complex.coe_smul,
    ← Complex.coe_smul, ← Complex.coe_smul,map_smul,map_smul,smul_smul,← Complex.ofReal_mul]
  congr 2
  field_simp

def Limits.velocity (h : Limits X F V) (g : GroupLaw F) : Velocity F :=
  ⟨V,h.symm g,h.odd g,h.comm g⟩

theorem Limits.tracks (h : Limits X F V) (g : GroupLaw F) {l : Filter ℝ}
    (hl : ∀ x ∈ dom X, Tendsto (fun t => pull X F t x) l (𝓝 (V x))) :
    Tracks X (h.velocity g) l := by
  refine ⟨h.inv,fun x hx => ?_⟩
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply (tendsto_iff_norm_sub_tendsto_zero.mp (hl x hx)).congr
  intro t
  change ‖pull X F t x - V x‖ = _
  rw [← F.norm t (pull X F t x - V x),map_sub,pull,g.cancel]
  rfl

#print axioms Limits.velocity
#print axioms Limits.tracks
end Ballistic
