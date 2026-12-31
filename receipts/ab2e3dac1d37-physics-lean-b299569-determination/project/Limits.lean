import Determination

/-! # Limits and equations of motion

The methods below take a determined law along with the hypotheses required by
each comparison. In the static chart δ = c⁻². In the wave comparison ℏ = 1.
-/

namespace Limits
open Physics Dynamics.SolutionLaw Single

/-- The continuation at the boundary is already determined from arbitrarily
small positive scales. Its generator is determined there by continuation. -/
theorem right_limit :
    (∀ u, nearby 0 u ↔ ∀ ε : ℝ, 0 < ε → ∃ h : ℝ, 0 < h ∧ h < ε ∧ SignedSpin.normal h u) ∧
    ∀ F, fits (nearby 0) F ↔ F = weyl := by
  have p := Physics.determination.{0,0}.direct.physics _ ((Physics.determination.{0,0}.direct.answer _).mpr rfl)
  have e (h : ℝ) (q : h ≠ 0) : SignedSpin.normal h = nearby 0 := by
    rw [p.contraction.2.1 h q]
    funext u
    exact propext ((p.solutions h u).trans (p.solutions 0 u).symm)
  constructor
  · intro u
    constructor
    · intro u0 ε a
      exact ⟨ε/2,by positivity,by linarith,by rwa [e _ (by positivity)]⟩
    intro right
    obtain ⟨h,q,_,sol⟩ := right 1 one_pos
    rwa [e h q.ne'] at sol
  intro F
  rw [← e 1 one_ne_zero,(Physics.determination.{0,0}.intrinsic 1).fits_iff,and_iff_right one_ne_zero]

end Limits

/-! A static metric at one spatial normal-frame point, with x⁰ = ct.
The paths are the restrictions of a lapse to the spatial coordinate
directions. Only local derivatives at the chosen point are required.
The time component of the sourced equation remains explicit. -/
namespace Limits.Static
noncomputable section
open Filter Topology
set_option maxHeartbeats 800000

structure Lapse (ι : Type*) where
  N : ℝ
  positive : 0 < N
  line : ι → ℝ → ℝ
  base : ∀ i, line i 0 = N
  around : ∀ i, ∀ᶠ x in 𝓝 (0 : ℝ), DifferentiableAt ℝ (line i) x
  second : ∀ i, DifferentiableAt ℝ (deriv (line i)) 0

namespace Lapse
variable {ι : Type*} (J : Lapse ι) {δ : ℝ}

def d (i : ι) := deriv (J.line i) 0
def dd (i : ι) := deriv (deriv (J.line i)) 0

/-- Inverse squared speed scale δ = 1/c². -/
def potential (δ : ℝ) := (J.N^2 - 1) / (2*δ)

def along (δ : ℝ) (i : ι) (x : ℝ) := ((J.line i x)^2 - 1) / (2*δ)

def grad (δ : ℝ) (i : ι) := deriv (J.along δ i) 0

def connection (i : ι) (x : ℝ) := J.line i x * deriv (J.line i) x

private theorem first (i : ι) : HasDerivAt (J.line i) (J.d i) 0 :=
  (J.around i).self_of_nhds.hasDerivAt

private theorem square (hδ : 0 < δ) : J.N^2 = 1 + 2*δ*J.potential δ := by
  unfold potential
  field_simp
  ring

private theorem connection_derivative (i : ι) :
    HasDerivAt (J.connection i) (J.d i ^ 2 + J.N * J.dd i) 0 := by
  have h := (J.first i).mul (J.second i).hasDerivAt
  rw [J.base] at h
  rw [sq]
  exact h

private theorem derivative_along (δ : ℝ) (i : ι) :
    ∀ᶠ x in 𝓝 (0 : ℝ), deriv (J.along δ i) x = J.connection i x / δ := by
  filter_upwards [J.around i] with x hx
  have a := hx.hasDerivAt
  have e := (((a.mul a).sub_const 1).div_const (2*δ)).deriv
  unfold along connection
  simp only [pow_two]
  exact e.trans (by ring)

private theorem gradient (δ : ℝ) (i : ι) : J.grad δ i = J.N * J.d i / δ := by
  rw [grad,(J.derivative_along δ i).self_of_nhds,connection,J.base,d]

private theorem second_along (δ : ℝ) (i : ι) :
    deriv (deriv (J.along δ i)) 0 = (J.d i ^ 2 + J.N * J.dd i) / δ :=
  (((J.connection_derivative i).div_const δ).congr_of_eventuallyEq
    (J.derivative_along δ i)).deriv

variable [Fintype ι]

def lapN := ∑ i, J.dd i

def lap (δ : ℝ) := ∑ i, deriv (deriv (J.along δ i)) 0

def gradSq (δ : ℝ) := ∑ i, J.grad δ i ^ 2

/-- Static normal-frame contraction. The two time-space terms have
opposite formal signs to the trace term. -/
def ricci00 := ∑ i, (deriv (J.connection i) 0 +
    J.connection i 0 * (J.d i / J.N) - 2 * J.connection i 0 * (J.d i / J.N))

private theorem ricci : J.ricci00 = J.N * J.lapN := by
  have n := J.positive
  rw [ricci00, lapN, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(J.connection_derivative i).deriv,connection,J.base]
  unfold d
  field_simp
  ring

private theorem laplacian (hδ : 0 < δ) :
    J.lap δ = J.ricci00 / δ + δ * J.gradSq δ / J.N^2 := by
  have n := J.positive
  rw [J.ricci, lap, lapN, gradSq, Finset.mul_sum, Finset.sum_div, Finset.mul_sum,
    Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [J.second_along,J.gradient]
  field_simp
  ring

/-- S = κ ε / (2δ), W = κ tr(spatial stress) / (2δ).
There is no assumption on the scaling or sign of Λ. -/
def Source (δ S W Λ : ℝ) : Prop :=
  J.ricci00 = J.N^2 * (δ*(S+W) - Λ)

private theorem source_iff (hδ : 0 < δ) (S W Λ : ℝ) :
    J.Source δ S W Λ ↔
    J.lap δ = J.N^2 * (S + W - Λ/δ) + δ * J.gradSq δ / J.N^2 := by
  rw [Source,J.laplacian hδ,add_left_inj,div_eq_iff hδ.ne']
  field_simp

end Lapse
end
end Limits.Static

/-! Quantitative Poisson reduction for actual lapse derivatives.
The homogeneous and lapse-weighted vacuum subtractions have different
limits. All source conditions concern the static temporal component. -/
namespace Limits.Static
noncomputable section
open Filter Topology
set_option maxHeartbeats 800000
variable {ι : Type*} [Fintype ι] {δ S W Λ M : ℝ}

namespace Lapse

def remainder (J : Lapse ι) (δ S W : ℝ) :=
  δ * (2*J.potential δ*(S+W) + J.gradSq δ / J.N^2)

variable {J : Lapse ι}

/-- Vacuum subtraction with the exact lapse weight. -/
private theorem Source.weighted (s : J.Source δ S W Λ) (hδ : 0 < δ) :
    J.lap δ + J.N^2*(Λ/δ) - S = W + J.remainder δ S W := by
  have n := J.positive
  rw [(J.source_iff hδ S W Λ).mp s,remainder,potential]
  field_simp
  ring

/-- For homogeneous subtraction a mixed vacuum-potential term survives. -/
private theorem Source.homogeneous (s : J.Source δ S W Λ) (hδ : 0 < δ) :
    J.lap δ + Λ/δ - S = (W - 2*J.potential δ*Λ) + J.remainder δ S W := by
  have a := s.weighted hδ
  rw [J.square hδ] at a
  field_simp at a ⊢
  linarith

private theorem Source.raw (s : J.Source δ S W Λ) (hδ : 0 < δ) :
    J.lap δ - S = (W - J.N^2*(Λ/δ)) + J.remainder δ S W := by
  linarith [s.weighted hδ]

/-- No smallness of Λ is needed for the remainder estimate. -/
private theorem budget (hδ : 0 < δ) (cut : δ*M ≤ 1/4)
    (f : |J.potential δ| ≤ M) (u : |S| ≤ M) (v : |W| ≤ M) (g : |J.gradSq δ| ≤ M) :
    |J.remainder δ S W| ≤ δ*(4*M^2 + 2*M) := by
  have m : 0 ≤ M := (abs_nonneg _).trans f
  have lower : 1/2 ≤ J.N^2 := by
    rw [J.square hδ]
    have a := mul_le_mul_of_nonneg_left (abs_le.mp f).1 hδ.le
    linarith
  have a : |2*J.potential δ*(S+W)| ≤ 4*M^2 := by
    rw [abs_mul,abs_mul,abs_of_pos zero_lt_two]
    calc
      _ ≤ 2*M*(M+M) := mul_le_mul
        (mul_le_mul_of_nonneg_left f zero_le_two) ((abs_add_le _ _).trans (add_le_add u v))
          (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have b : |J.gradSq δ / J.N^2| ≤ 2*M := by
    rw [abs_div,abs_of_nonneg (sq_nonneg J.N), div_le_iff₀ (show 0 < J.N^2 by linarith)]
    nlinarith
  rw [remainder,abs_mul,abs_of_pos hδ]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add a b)) hδ.le

end Lapse

variable {α : Type*} {l : Filter α} {d s w b : α → ℝ} {J : α → Lapse ι}

/-- Bounded potential, bounded squared gradient and bounded scaled sources.
No convergence of the sources or potential is required. -/
structure Weak (l : Filter α) (d s w : α → ℝ) (J : α → Lapse ι) : Prop where
  scale : Tendsto d l (𝓝 0)
  positive : ∀ᶠ x in l, 0 < d x
  bounded : ∃ M : ℝ, ∀ᶠ x in l,
    |(J x).potential (d x)| ≤ M ∧ |s x| ≤ M ∧ |w x| ≤ M ∧ |(J x).gradSq (d x)| ≤ M

private theorem Weak.small (h : Weak l d s w J) :
    Tendsto (fun x => (J x).remainder (d x) (s x) (w x)) l (𝓝 0) := by
  obtain ⟨m,hm⟩ := h.bounded
  have lim (a : ℝ) : Tendsto (fun x => d x * a) l (𝓝 0) := by
    simpa only [zero_mul] using h.scale.mul_const a
  apply squeeze_zero_norm' _ (lim (4*m^2 + 2*m))
  filter_upwards [h.positive,hm,(lim m).eventually_le_const
    (show (0:ℝ) < 1/4 by norm_num)] with x hd hx cut
  rw [Real.norm_eq_abs]
  exact Lapse.budget hd cut hx.1 hx.2.1 hx.2.2.1 hx.2.2.2

private theorem remove_small {f g e : α → ℝ} (he : Tendsto e l (𝓝 0))
    (eq : ∀ᶠ x in l, f x = g x + e x) :
    Tendsto f l (𝓝 0) ↔ Tendsto g l (𝓝 0) := by
  rw [tendsto_congr' eq]
  refine ⟨fun h => ?_,fun h => ?_⟩
  · simpa only [add_sub_cancel_right,sub_zero] using h.sub he
  · simpa only [add_zero] using h.add he

/-- Three exact criteria. Cancellation between pressure and vacuum is
allowed. The equivalences do not infer that either term vanishes alone. -/
theorem criteria (h : Weak l d s w J)
    (src : ∀ᶠ x in l, (J x).Source (d x) (s x) (w x) (b x)) :
    (Tendsto (fun x => (J x).lap (d x) + (J x).N^2*(b x/d x) - s x) l (𝓝 0) ↔
      Tendsto w l (𝓝 0)) ∧
    (Tendsto (fun x => (J x).lap (d x) + b x/d x - s x) l (𝓝 0) ↔
      Tendsto (fun x => w x - 2*(J x).potential (d x)*b x) l (𝓝 0)) ∧
    (Tendsto (fun x => (J x).lap (d x) - s x) l (𝓝 0) ↔
      Tendsto (fun x => w x - (J x).N^2*(b x/d x)) l (𝓝 0)) := by
  refine ⟨remove_small h.small ?_,remove_small h.small ?_,remove_small h.small ?_⟩
  · filter_upwards [h.positive,src] with x hd hs using hs.weighted hd
  · filter_upwards [h.positive,src] with x hd hs using hs.homogeneous hd
  · filter_upwards [h.positive,src] with x hd hs using hs.raw hd

end
end Limits.Static

/-! Coordinate-time Newton limit of the affinely parametrized geodesic
at a spatial normal-coordinate point of a static lapse metric. The motion
rule is an explicit condition, and the clock conversion is differentiated. -/
namespace Limits.Static
noncomputable section
open Filter Topology
set_option maxHeartbeats 950000

structure Twice (f : ℝ → ℝ) (t : ℝ) : Prop where
  near : ∀ᶠ x in 𝓝 t, DifferentiableAt ℝ f x
  twice : DifferentiableAt ℝ (deriv f) t

variable {f t : ℝ → ℝ} {u : ℝ}

private theorem Twice.first (h : Twice f u) : HasDerivAt f (deriv f u) u :=
  h.near.self_of_nhds.hasDerivAt

private theorem Twice.chain (hf : Twice f (t u)) (ht : Twice t u) :
    deriv (f ∘ t) u = deriv f (t u) * deriv t u :=
  (hf.first.comp u ht.first).deriv

private theorem Twice.chain2 (hf : Twice f (t u)) (ht : Twice t u) :
    deriv (deriv (f ∘ t)) u =
      deriv (deriv f) (t u) * (deriv t u)^2 + deriv f (t u) * deriv (deriv t) u := by
  have eq : deriv (f ∘ t) =ᶠ[𝓝 u] (deriv f ∘ t) * deriv t := by
    filter_upwards [ht.near,ht.first.continuousAt.eventually hf.near] with x a b
    exact (b.hasDerivAt.comp x a.hasDerivAt).deriv
  have d := (hf.twice.hasDerivAt.comp u ht.first).mul ht.twice.hasDerivAt
  rw [(d.congr_of_eventuallyEq eq).deriv,Function.comp_apply]
  ring

variable {ι : Type*} [Fintype ι] {J : Lapse ι} {δ : ℝ} {x : ι → ℝ → ℝ}

def velocity (x : ι → ℝ → ℝ) (r : ℝ) (i : ι) := deriv (x i) r

def acceleration (x : ι → ℝ → ℝ) (r : ℝ) (i : ι) := deriv (deriv (x i)) r

def contract (v g : ι → ℝ) := ∑ i, v i * g i

/-- The affine parameter is u. The metric uses physical coordinate
time t, so Γⁱₜₜ = N ∂ᵢN / δ and Γᵗₜᵢ = ∂ᵢN / N. -/
def Geodesic (J : Lapse ι) (δ : ℝ) (x : ι → ℝ → ℝ) (t : ℝ → ℝ) (u : ℝ) : Prop :=
  deriv (deriv t) u + 2 * deriv t u *
    (∑ i, (J.d i / J.N) * deriv (x i ∘ t) u) = 0 ∧
  ∀ i, deriv (deriv (x i ∘ t)) u + (J.connection i 0 / δ) * (deriv t u)^2 = 0

def drift (J : Lapse ι) (δ : ℝ) (v : ι → ℝ) := 2*δ*contract v (J.grad δ) / J.N^2

private theorem geodesic_iff (hδ : 0 < δ) (ht : Twice t u) (clock : deriv t u ≠ 0)
    (hx : ∀ i, Twice (x i) (t u)) :
    Geodesic J δ x t u ↔
      deriv (deriv t) u = -drift J δ (velocity x (t u)) * (deriv t u)^2 ∧
      ∀ i, acceleration x (t u) i + J.grad δ i =
        drift J δ (velocity x (t u)) * velocity x (t u) i := by
  have n := J.positive
  have tt : 2 * deriv t u * (∑ i, J.d i / J.N * deriv (x i ∘ t) u) =
      drift J δ (velocity x (t u)) * (deriv t u)^2 := by
    rw [drift,contract,Finset.mul_sum,Finset.mul_sum,Finset.sum_div,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hx i).chain ht,J.gradient,velocity]
    field_simp
  have xx (i : ι) : J.connection i 0 / δ = J.grad δ i := by
    rw [Lapse.connection,J.base,J.gradient,Lapse.d]
  rw [Geodesic,tt,add_eq_zero_iff_eq_neg,neg_mul]
  refine and_congr_right fun a => forall_congr' fun i => ?_
  rw [(hx i).chain2 ht,xx,a,acceleration,velocity]
  constructor
  · intro h
    apply mul_right_cancel₀ (pow_ne_zero 2 clock)
    linear_combination h
  · intro h
    linear_combination (deriv t u)^2 * h

private theorem Geodesic.law (geo : Geodesic J δ x t u)
    (hδ : 0 < δ) (ht : Twice t u) (clock : deriv t u ≠ 0) (hx : ∀ i, Twice (x i) (t u)) :
    ∀ i, acceleration x (t u) i + J.grad δ i =
      drift J δ (velocity x (t u)) * velocity x (t u) i :=
  ((geodesic_iff hδ ht clock hx).mp geo).2

def speedSq (v : ι → ℝ) := ∑ i, (v i)^2

def fraction (J : Lapse ι) (δ : ℝ) (v : ι → ℝ) := δ * speedSq v / J.N^2

def errSq (J : Lapse ι) (δ : ℝ) (a : ι → ℝ) := ∑ i, (a i + J.grad δ i)^2

private theorem error_formula {a v : ι → ℝ}
    (h : ∀ i, a i + J.grad δ i = drift J δ v * v i) :
    errSq J δ a = (2*δ/J.N^2)^2 * speedSq v * (contract v (J.grad δ))^2 := by
  unfold errSq speedSq
  simp only [h,mul_pow,← Finset.mul_sum,drift]
  ring

private theorem error_bound {a v : ι → ℝ}
    (h : ∀ i, a i + J.grad δ i = drift J δ v * v i) :
    errSq J δ a ≤ (2*fraction J δ v)^2 * J.gradSq δ := by
  have u : 0 ≤ speedSq v := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have cs : contract v (J.grad δ)^2 ≤ speedSq v * J.gradSq δ :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  rw [error_formula h]
  exact (mul_le_mul_of_nonneg_left cs (by positivity :
    0 ≤ (2*δ/J.N^2)^2 * speedSq v)).trans_eq (by unfold fraction; ring)

end
end Limits.Static

namespace Limits.Static
noncomputable section
open Filter Topology
set_option maxHeartbeats 900000
variable {ι α : Type*} [Fintype ι]

/-- Bounded squared potential gradient and vanishing speed fraction
suffice. Cosmological or matter equations are not used. -/
theorem slow_limit {l : Filter α} {J : α → Lapse ι} {d u : α → ℝ}
    {x : α → ι → ℝ → ℝ} {t : α → ℝ → ℝ}
    (motion : ∀ᶠ z in l, 0 < d z ∧ Twice (t z) (u z) ∧ deriv (t z) (u z) ≠ 0 ∧
      (∀ i, Twice (x z i) (t z (u z))) ∧ Geodesic (J z) (d z) (x z) (t z) (u z))
    (slow : Tendsto (fun z => fraction (J z) (d z) (velocity (x z) (t z (u z)))) l (𝓝 0))
    (bounded : ∃ M, ∀ᶠ z in l, (J z).gradSq (d z) ≤ M) :
    Tendsto (fun z => errSq (J z) (d z) (acceleration (x z) (t z (u z)))) l (𝓝 0) := by
  obtain ⟨M,hM⟩ := bounded
  have lim : Tendsto (fun z =>
      (2 * fraction (J z) (d z) (velocity (x z) (t z (u z))))^2 * M) l (𝓝 0) := by
    simpa only [mul_zero,zero_pow (by decide : 2 ≠ 0),zero_mul] using
      ((slow.const_mul 2).pow 2).mul_const M
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
  · exact Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  filter_upwards [motion,hM] with z hz h
  obtain ⟨hd,h1,h2,h3,g⟩ := hz
  exact (error_bound (g.law hd h1 h2 h3)).trans (mul_le_mul_of_nonneg_left h (sq_nonneg _))

end
end Limits.Static

namespace Limits.Static
noncomputable section
open Physics FieldTheory.Cartan FieldTheory.Cartan.Contractions Filter Topology

/-- The weighted source criterion with the cosmological term read from the finite score. -/
theorem poisson_from_tree (z : AllScales) (hz : Consequences z) {ι α : Type*} [Fintype ι]
    {l : Filter α} {d s w h : α → ℝ} {J : α → Lapse ι}
    (a : Weak l d s w J)
    (src : ∀ᶠ i in l, (J i).Source (d i) (s i) (w i) (3*(h i)^2)) :
    (Tendsto (fun i => (J i).lap (d i) + (J i).N^2*
       ((Real.sqrt ((9*Physics.Tree.reading (z.1 (h i)).coefficient-3)/2) - 3)/d i) - s i) l (𝓝 0) ↔
     Tendsto w l (𝓝 0)) := by
  simp_rw [fun i => (hz.finite (h i)).1.recover]
  exact (criteria a (b := fun i => 3*(h i)^2) src).1

/-- The static chart identifies its temporal Ricci component with the
frame component multiplied by the squared lapse. The vacuum Laplacian has
limit −3β² exactly when the squared curvature scale divided by δ tends to β². -/
theorem vacuum_lap (z : AllScales) (hz : Consequences z) {α : Type*}
    {l : Filter α} {d h : α → ℝ} {J : α → Lapse (Fin 3)} {β : ℝ}
    (a : Weak l d 0 0 J)
    (chart : ∀ᶠ i in l, ∃ v ∈ (z.1 (h i)).patches, ∃ x ∈ v.U,
      (J i).ricci00 = (J i).N^2 * curvatureRicci (FieldVacuum.curvature v.E v.Γ x) 0 0) :
    Tendsto (fun i => (J i).lap (d i)) l (𝓝 (-3*β^2)) ↔
      Tendsto (fun i => (h i)^2 / d i) l (𝓝 (β^2)) := by
  have src : ∀ᶠ i in l, (J i).Source (d i) 0 0 (3*(h i)^2) := by
    filter_upwards [chart] with i hj
    obtain ⟨v,hv,x,hx,e⟩ := hj
    rw [Lapse.Source,e,hz.geometry.ricci _ v hv x hx,show lorentzMetric 0 0 = -1 by rfl]
    ring
  have t := (criteria a (b := fun i => 3*(h i)^2) src).1.mpr tendsto_const_nhds
  have N2 : Tendsto (fun i => (J i).N^2) l (𝓝 1) := by
    obtain ⟨M,hM⟩ := a.bounded
    have sm : Tendsto (fun i => (J i).N^2 - 1) l (𝓝 0) := by
      apply squeeze_zero_norm' _ (show Tendsto (fun i => 2*d i*M) l (𝓝 0) by simpa using (a.scale.const_mul 2).mul_const M)
      filter_upwards [a.positive,hM] with i h1 h2
      rw [(J i).square h1,add_sub_cancel_left,Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 2 * d i)]
      exact mul_le_mul_of_nonneg_left h2.1 (by positivity)
    simpa using sm.add_const 1
  constructor
  · intro lap
    have lim := ((t.sub lap).div N2 one_ne_zero).div_const 3
    have eq (i) : (J i).N^2*(3*(h i)^2/d i) / (J i).N^2 / 3 = (h i)^2 / d i := by
      rw [mul_div_cancel_left₀ _ (pow_ne_zero _ (J i).positive.ne')]
      ring
    simpa [eq] using lim
  · intro scale
    simpa [mul_div_assoc,neg_mul] using t.sub (N2.mul (scale.const_mul 3))

/-- Lapse along a unit spatial geodesic on the round static slice. The lapse
is its normalized height, with initial cosine and sine components a and b. -/
private def arc (H a b t : ℝ) := a * Real.cos (H*t) + b * Real.sin (H*t)

private theorem arc_deriv (H a b : ℝ) : deriv (arc H a b) = arc H (b*H) (-a*H) := by
  funext t
  have h := (hasDerivAt_id' t).const_mul H
  have d := ((h.cos.const_mul a).add (h.sin.const_mul b)).deriv
  unfold arc
  exact d.trans (by ring)

/-- Normal spatial axes at areal radius r in the static de Sitter chart.
The first axis points radially outward. The other two are transverse. -/
def deSitter (H r : ℝ) (hr : (H*r)^2 < 1) : Lapse (Fin 3) where
  N := Real.sqrt (1-(H*r)^2)
  positive := Real.sqrt_pos.mpr (by linarith)
  line i := arc H (Real.sqrt (1-(H*r)^2)) (if i = 0 then -(H*r) else 0)
  base i := by simp [arc]
  around i := Eventually.of_forall fun t => by unfold arc; fun_prop
  second i := by rw [arc_deriv]; unfold arc; fun_prop

/-- Exact potential and spatial Laplacian at H = β/c, δ = 1/c². -/
theorem deSitter_lap (β c r : ℝ) (hc : 0 < c) (hr : (β/c*r)^2 < 1) :
    let J := deSitter (β/c) r hr
    J.ricci00 = -3*(β/c)^2 * J.N^2 ∧
    J.potential (1/c^2) = -(β^2*r^2)/2 ∧
    J.lap (1/c^2) = -3*β^2 + 4*β^4*r^2/c^2 := by
  let J := deSitter (β/c) r hr
  have n : J.N^2 = 1-(β/c*r)^2 := Real.sq_sqrt (by linarith)
  have d (i) : J.d i = (if i = 0 then -(β/c*r) else 0) * (β/c) := by
    simp only [Lapse.d,J,deSitter,arc_deriv]
    simp [arc]
  have dd (i) : J.dd i = -(J.N*(β/c))*(β/c) := by
    simp only [Lapse.dd,J,deSitter,arc_deriv]
    simp [arc,neg_mul]
  change J.ricci00 = _ ∧ _ ∧ _
  refine ⟨?_,?_,?_⟩
  · rw [Lapse.ricci,Lapse.lapN,Fin.sum_univ_three,dd,dd,dd]
    ring
  · change J.potential _ = _
    rw [Lapse.potential,n]
    field_simp
    ring
  · change J.lap _ = _
    rw [Lapse.lap,Fin.sum_univ_three,Lapse.second_along,Lapse.second_along,Lapse.second_along]
    simp only [dd,d,ite_true,show (1 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 0 by decide,
      ite_false]
    field_simp
    grind

end
end Limits.Static

namespace Limits.Spherical
noncomputable section
open Filter Topology

/-- Spherical vacuum ansatz in areal radius, with inverse radial component f. -/
def f (H M r : ℝ) := 1 - 2*M/r - H^2*r^2
def angular (H M r : ℝ) := (1 - f H M r)/r^2
def q (H M r : ℝ) := (angular H M r - H^2)/2

/-- Local recovery from the angular curvature and the squared gradient of
its excess. Bounded angular curvature at the centre is equivalent to zero mass. -/
theorem mass (H M : ℝ) :
    (∀ r : ℝ, 0 < r →
      let u := q H M r
      let g := f H M r * deriv (q H M) r ^ 2
      let k := H^2 + 2*u + g/(9*u^2)
      u ≠ 0 → k = (r^2)⁻¹ ∧ r = (Real.sqrt k)⁻¹ ∧ M = u * ((Real.sqrt k)⁻¹)^3) ∧
    ((∃ B : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), |angular H M r| ≤ B) ↔ M = 0) := by
  have eq (r : ℝ) (hr : r ≠ 0) : q H M r = M/r^3 := by
    unfold q angular f
    field_simp
    ring
  constructor
  · intro r hr u g k hu
    have e : q H M =ᶠ[𝓝 r] (fun x => M/x^3) := (eventually_ne_nhds hr.ne').mono eq
    have du : deriv (q H M) r = -3*u/r := by
      rw [e.deriv_eq]
      refine ((hasDerivAt_const r M).div ((hasDerivAt_id' r).pow 3)
        (pow_ne_zero 3 hr.ne')).deriv.trans ?_
      unfold u
      simp only [eq r hr.ne',Pi.pow_apply]
      field_simp
      ring
    have i : k = (r^2)⁻¹ := by
      unfold k g
      rw [du]
      have a : 2*u = (1-f H M r)/r^2 - H^2 := by unfold u q angular; ring
      rw [a]
      field_simp
      ring
    have t : r = (Real.sqrt k)⁻¹ := by rw [i,Real.sqrt_inv,Real.sqrt_sq hr.le,inv_inv]
    refine ⟨i,t,?_⟩
    rw [← t,show u = _ from eq r hr.ne',div_mul_cancel₀ _ (pow_ne_zero 3 hr.ne')]
  constructor
  · rintro ⟨B,b⟩
    by_contra nz
    have small : Tendsto (fun r : ℝ => (B+H^2)/2 * r^3) (𝓝[>] 0) (𝓝 0) := by
      have t : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (t.pow 3).const_mul ((B+H^2)/2)
    have pos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
    obtain ⟨r,hr,br,lt⟩ := (pos.and
      (b.and (small.eventually (gt_mem_nhds (abs_pos.mpr nz))))).exists
    have u : |q H M r| ≤ (B+H^2)/2 := by
      rw [abs_le] at br ⊢
      unfold q
      constructor <;> linarith [sq_nonneg H]
    rw [eq r hr.ne',abs_div,abs_of_pos (pow_pos hr 3)] at u
    exact lt.not_ge ((div_le_iff₀ (pow_pos hr 3)).mp u)
  · rintro rfl
    refine ⟨|H^2|,?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    change 0 < r at hr
    have e := eq r hr.ne'
    unfold q at e
    rw [show angular H 0 r = H^2 by simpa [sub_eq_zero] using e]

end
end Limits.Spherical

/-! Directional Hamilton equations from a genuine scalar-valued function
on phase space. Potentials are differentiated at the site in question.
No formula for velocity or for canonical force is assumed. -/
namespace Limits.Particle
noncomputable section
open scoped InnerProductSpace
set_option maxHeartbeats 1200000

variable {Z V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- z is a site, p canonical momentum, A and φ the potentials there.
No separate dependence on their derivatives is included in this class. -/
abbrev Energy (Z V : Type*) := Z → V → V → ℝ → ℝ

def model (m q : ℝ) (U : Z → ℝ) : Energy Z V :=
  fun z p A φ => U z + ‖p-q • A‖^2 / (2*m) + q*φ

abbrev Site (V : Type*) := ℝ × V

abbrev Gradient (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :=
  Site V →L[ℝ] ℝ

abbrev Jacobian (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :=
  Site V →L[ℝ] V

def value (H : Energy (Site V) V) (A : Site V → V) (φ : Site V → ℝ) (z : Site V) (p : V) :=
  H z p (A z) (φ z)

/-- Only spatial directions are varied in the second derivative test. -/
def Canonical (H : Energy (Site V) V) (A : Site V → V) (φ : Site V → ℝ)
    (z : Site V) (p v dp : V) : Prop :=
  ∀ u : V,
    HasDerivAt (fun s : ℝ => value H A φ z (p+s • u)) ⟪v,u⟫_ℝ 0 ∧
    HasDerivAt (fun s : ℝ => value H A φ (z+s • ((0 : ℝ),u)) p) (-⟪dp,u⟫_ℝ) 0

variable {m q : ℝ} {A : Site V → V} {U φ : Site V → ℝ} {z : Site V}
  {D : Jacobian V} {L E : Gradient V} {p v dp : V}

private theorem line {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (x y : X) :
    HasDerivAt (fun t : ℝ => x + t • y) y 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const y).const_add x

private theorem vary {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : Site V → X} {F : Site V →L[ℝ] X}
    (h : HasFDerivAt f F z) (u : V) :
    HasDerivAt (fun s : ℝ => f (z+s • ((0 : ℝ),u))) (F (0,u)) 0 :=
  h.comp_hasDerivAt_of_eq 0 (line z (0,u)) (by simp)

private theorem kinetic_derivative {f : ℝ → V} (m : ℝ) (h : HasDerivAt f v 0) :
    HasDerivAt (fun s => ‖f s‖^2/(2*m)) (⟪f 0,v⟫_ℝ/m) 0 := by
  convert h.norm_sq.div_const (2*m) using 1
  ring

private theorem momentum_derivative (A : Site V → V) (U φ : Site V → ℝ)
    (z : Site V) (m q : ℝ) (p u : V) :
    HasDerivAt (fun s : ℝ => value (model m q U) A φ z (p+s • u))
      (⟪p-q • A z,u⟫_ℝ / m) 0 := by
  have h := kinetic_derivative m ((line p u).sub_const (q • A z))
  simpa only [zero_smul,add_zero] using!
    (h.const_add (U z)).add_const (q * φ z)

private theorem spatial_derivative (hA : HasFDerivAt A D z) (hu : HasFDerivAt U L z)
    (hφ : HasFDerivAt φ E z) (m q : ℝ) (p u : V) :
    HasDerivAt (fun s : ℝ => value (model m q U) A φ (z+s • ((0 : ℝ),u)) p)
      (L (0,u) - q*⟪p-q • A z,D (0,u)⟫_ℝ / m + q*E (0,u)) 0 := by
  have base : HasDerivAt (fun s : ℝ => p - q • A (z+s • ((0 : ℝ),u))) (-(q • D (0,u))) 0 :=
    HasDerivAt.const_sub p (HasDerivAt.const_smul q (vary hA u))
  have a := kinetic_derivative m base
  have d := ((vary hu u).add a).add ((vary hφ u).const_mul q)
  simp only [zero_smul,add_zero,inner_neg_right,real_inner_smul_right] at d
  rw [sub_eq_add_neg,← neg_div]
  exact d

private theorem canonical_iff (hm : 0 < m) (hA : HasFDerivAt A D z) (hu : HasFDerivAt U L z)
    (hφ : HasFDerivAt φ E z) :
    Canonical (model m q U) A φ z p v dp ↔
      m • v = p-q • A z ∧
      ∀ u, ⟪dp,u⟫_ℝ = q*⟪v,D (0,u)⟫_ℝ - L (0,u) - q*E (0,u) := by
  have reduce (a : m • v = p-q • A z) (u : V) :
      L (0,u) - q*⟪p-q • A z,D (0,u)⟫_ℝ/m + q*E (0,u) =
      L (0,u) - q*⟪v,D (0,u)⟫_ℝ + q*E (0,u) := by
    rw [← a,real_inner_smul_left]
    field_simp
  constructor
  · intro h
    have a : m • v = p-q • A z := by
      apply ext_inner_right ℝ
      intro u
      rw [real_inner_smul_left,mul_comm]
      exact (eq_div_iff hm.ne').mp ((h u).1.unique (momentum_derivative ..))
    refine ⟨a,fun u => ?_⟩
    have e := (h u).2.unique (spatial_derivative hA hu hφ m q p u)
    rw [reduce a] at e
    linarith
  rintro ⟨a,b⟩ u
  have f := momentum_derivative A U φ z m q p u
  have g := spatial_derivative hA hu hφ m q p u
  rw [show ⟪p-q • A z,u⟫_ℝ / m = ⟪v,u⟫_ℝ by
    rw [← a,real_inner_smul_left,mul_div_cancel_left₀ _ hm.ne']] at f
  rw [reduce a,show L (0,u) - q*⟪v,D (0,u)⟫_ℝ + q*E (0,u) = -⟪dp,u⟫_ℝ
    by rw [b]; ring] at g
  exact ⟨f,g⟩

end
end Limits.Particle

/-! The canonical and mechanical trajectory descriptions are equivalent.
The antisymmetric magnetic force is expressed as a covector, valid in
an arbitrary real inner-product space. Hamilton's equations are external. -/
namespace Limits.Particle
noncomputable section
open scoped InnerProductSpace
set_option maxHeartbeats 1200000
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Pairing with a direction u. The ordered difference is the magnetic
two-form. Its sign agrees with v × curl A in three dimensions. -/
def magnetic (D : Jacobian V) (v u : V) :=
  ⟪v,D (0,u)⟫_ℝ - ⟪D (0,v),u⟫_ℝ

def electric (D : Jacobian V) (E : Gradient V) (u : V) :=
  - E (0,u) - ⟪D (1,0),u⟫_ℝ

def force (q : ℝ) (D : Jacobian V) (L E : Gradient V) (v u : V) :=
  - L (0,u) + q * (electric D E u + magnetic D v u)

private theorem mechanical_iff {q m : ℝ} {D : Jacobian V} {L E : Gradient V} {a v dp : V}
    (h : m • a = dp - q • D (1,v)) :
    (∀ u, ⟪dp,u⟫_ℝ = q*⟪v,D (0,u)⟫_ℝ - L (0,u) - q*E (0,u)) ↔
      (∀ u, m*⟪a,u⟫_ℝ = force q D L E v u) := by
  have k : D (1,v) = D (1,0) + D (0,v) := by rw [← map_add]; simp
  refine forall_congr' fun u => ?_
  rw [← real_inner_smul_left a u m,h,inner_sub_left,real_inner_smul_left,k,inner_add_left,
    force,electric,magnetic]
  constructor <;> intro y <;> linarith

/-- Hamilton's two equations along a differentiable curve. -/
def Hamilton (H : Energy (Site V) V) (A : Site V → V) (φ : Site V → ℝ)
    (x v p : ℝ → V) : Prop :=
  ∀ t, HasDerivAt x (v t) t ∧
    ∃ dp, HasDerivAt p dp t ∧ Canonical H A φ (t,x t) (p t) (v t) dp

def applied (A : Site V → V) (U φ : Site V → ℝ) (q : ℝ) (t : ℝ) (x v u : V) :=
  force q (fderiv ℝ A (t,x)) (fderiv ℝ U (t,x)) (fderiv ℝ φ (t,x)) v u

def Mechanical (A : Site V → V) (U φ : Site V → ℝ) (m q : ℝ) (x v : ℝ → V) : Prop :=
  ∀ t, HasDerivAt x (v t) t ∧
    ∃ a, HasDerivAt v a t ∧ ∀ u, m*⟪a,u⟫_ℝ = applied A U φ q t (x t) (v t) u

def SmoothAlong (A : Site V → V) (U φ : Site V → ℝ) (x : ℝ → V) : Prop :=
  ∀ t, DifferentiableAt ℝ A (t,x t) ∧ DifferentiableAt ℝ U (t,x t) ∧
    DifferentiableAt ℝ φ (t,x t)

variable {m q : ℝ} {A : Site V → V} {U φ : Site V → ℝ} {x v p : ℝ → V}

private theorem path_derivative {t : ℝ} (h : DifferentiableAt ℝ A (t,x t))
    (hx : HasDerivAt x (v t) t) :
    HasDerivAt (fun s => A (s,x s)) (fderiv ℝ A (t,x t) (1,v t)) t :=
  h.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk hx)

/-- Equivalence of full trajectories. In the forward direction the
acceleration exists by differentiation of the recovered momentum relation. -/
theorem trajectory_iff (hm : 0 < m) (hs : SmoothAlong A U φ x) :
    Hamilton (model m q U) A φ x v p ↔
      Mechanical A U φ m q x v ∧ (∀ t, p t = m • v t + q • A (t,x t)) := by
  constructor
  · intro h
    have momentum (t : ℝ) : m • v t = p t - q • A (t,x t) := by
      obtain ⟨_,_,y⟩ := (h t).2
      obtain ⟨hA,hU,hφ⟩ := hs t
      exact ((canonical_iff hm hA.hasFDerivAt hU.hasFDerivAt hφ.hasFDerivAt).mp y).1
    refine ⟨?_,fun t => (eq_sub_iff_add_eq.mp (momentum t)).symm⟩
    intro t
    obtain ⟨hx,dp,hp,y⟩ := h t
    obtain ⟨hA,hU,hφ⟩ := hs t
    have r := (canonical_iff hm hA.hasFDerivAt hU.hasFDerivAt hφ.hasFDerivAt).mp y
    let a := m⁻¹ • (dp - q • fderiv ℝ A (t,x t) (1,v t))
    have eq : m • a = dp - q • fderiv ℝ A (t,x t) (1,v t) :=
      smul_inv_smul₀ hm.ne' _
    refine ⟨hx,a,?_,(mechanical_iff eq).mp r.2⟩
    have d := (hp.sub ((path_derivative hA hx).const_smul q)).const_smul m⁻¹
    apply d.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun s => by
      change v s = m⁻¹ • (p s - q • A (s,x s))
      rw [← momentum, inv_smul_smul₀ hm.ne']
  rintro ⟨h,momentum⟩ t
  obtain ⟨hx,a,ha,law⟩ := h t
  obtain ⟨hA,hU,hφ⟩ := hs t
  let dp := m • a + q • fderiv ℝ A (t,x t) (1,v t)
  have hp : HasDerivAt p dp t := by
    rw [funext momentum]
    exact (ha.const_smul m).add ((path_derivative hA hx).const_smul q)
  refine ⟨hx,dp,hp,(canonical_iff hm hA.hasFDerivAt hU.hasFDerivAt hφ.hasFDerivAt).mpr ?_⟩
  have eq : m • a = dp - q • fderiv ℝ A (t,x t) (1,v t) := by unfold dp; abel
  exact ⟨eq_sub_iff_add_eq.mpr (momentum t).symm,(mechanical_iff eq).mpr law⟩

end
end Limits.Particle

namespace Limits.Slow
noncomputable section
open Filter Topology

def energy (m c P : ℝ) : ℝ := c * Real.sqrt (P + (m*c)^2)

def kinetic (m c P : ℝ) : ℝ := energy m c P - m*c^2

def quadratic (m P : ℝ) : ℝ := P / (2*m)

def correction (m c P : ℝ) : ℝ := P^2 / (8*m^3*c^2)

variable {m c P : ℝ}

private theorem positive_shell (hc : 0 < c) (hp : 0 ≤ P) (m : ℝ) :
    0 ≤ energy m c P ∧ energy m c P ^ 2 = (m*c^2)^2 + P*c^2 := by
  unfold energy
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  ring

private theorem kinetic_nonneg (hm : 0 < m) (hc : 0 < c) (hp : 0 ≤ P) :
    0 ≤ kinetic m c P := by
  unfold kinetic energy
  rw [sub_nonneg,show m*c^2 = c*(m*c) by ring]
  apply mul_le_mul_of_nonneg_left _ hc.le
  exact (Real.le_sqrt (by positivity) (by positivity)).mpr (by linarith)

private theorem defect (hm : 0 < m) (hc : 0 < c) (hp : 0 ≤ P) :
    quadratic m P - kinetic m c P = kinetic m c P ^ 2 / (2*m*c^2) := by
  have e := (positive_shell hc hp m).2
  unfold quadratic kinetic
  field_simp
  nlinarith

private theorem first_bound (hm : 0 < m) (hc : 0 < c) (hp : 0 ≤ P) :
    0 ≤ quadratic m P - kinetic m c P ∧
      quadratic m P - kinetic m c P ≤ correction m c P := by
  have lo : 0 ≤ quadratic m P - kinetic m c P := by
    rw [defect hm hc hp]
    positivity
  refine ⟨lo,?_⟩
  rw [defect hm hc hp]
  calc
    _ ≤ quadratic m P ^ 2 / (2*m*c^2) :=
      div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (kinetic_nonneg hm hc hp) (sub_nonneg.mp lo) _) (by positivity)
    _ = _ := by unfold quadratic correction; ring

private theorem leading (hm : 0 < m) (hp : 0 ≤ P) :
    Tendsto (fun c : ℝ => kinetic m c P) atTop (𝓝 (quadratic m P)) := by
  have bound : Tendsto (fun c : ℝ => correction m c P) atTop (𝓝 0) := by
    simp only [correction, ← div_div]
    exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have rate : Tendsto (fun c : ℝ => quadratic m P - kinetic m c P) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds bound
    · exact (eventually_gt_atTop 0).mono fun _ hc => (first_bound hm hc hp).1
    · exact (eventually_gt_atTop 0).mono fun _ hc => (first_bound hm hc hp).2
  simpa only [sub_sub_cancel,sub_zero] using
    (tendsto_const_nhds (x := quadratic m P)).sub rate

end
end Limits.Slow

namespace Limits.Slow
noncomputable section
open FieldTheory.Vacuum.Evolution Filter Topology
open scoped lp
variable {ι : Type*} {m c P : ℝ}

private theorem phase_shift (x y t : ℝ) : phase (x+y) t = phase x t * phase y t := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem rest_phase (m c P t : ℝ) :
    phase (kinetic m c P) t =
      phase (-(m*c^2)) t * phase (Real.sqrt (P + (m*c)^2)) (c*t) := by
  unfold kinetic energy phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem phase_lipschitz (x y t : ℝ) :
    ‖phase x t - phase y t‖ ≤ |t| * |x-y| := by
  have e : phase x t - phase y t = (phase (x-y) t - 1) * phase y t := by
    rw [sub_mul, ← phase_shift, sub_add_cancel, one_mul]
  rw [e,norm_mul,norm_phase,mul_one,phase,mul_comm _ Complex.I,
    ← abs_mul, ← abs_neg, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

def times (T : ℝ) := {t : ℝ | |t| ≤ T}

def window (T : ℝ) : Filter (ℝ × ℝ) := atTop ×ˢ 𝓟 (times T)

private theorem time_bound (T : ℝ) : ∀ᶠ z in window T, |z.2| ≤ T :=
  eventually_prod_principal_iff.mpr (Eventually.of_forall fun _ _ h => h)

private theorem uniform_iff {E : Type*} [NormedAddCommGroup E] (F : ℝ → ℝ → E) (f : ℝ → E) (T : ℝ) :
    TendstoUniformlyOn F f atTop (times T) ↔
      Tendsto (fun z : ℝ × ℝ => F z.1 z.2 - f z.2) (window T) (𝓝 0) := by
  rw [Metric.tendstoUniformlyOn_iff,Metric.tendsto_nhds]
  simp only [window,eventually_prod_principal_iff,dist_eq_norm_sub',zero_sub,norm_neg]

private theorem phase_close {d : ℝ → ℝ} {e : ℝ} (a : Tendsto d atTop (𝓝 e)) (T : ℝ) :
    Tendsto (fun z : ℝ × ℝ => phase (d z.1) z.2 - phase e z.2) (window T) (𝓝 0) := by
  have l : Tendsto (fun z : ℝ × ℝ => T * |d z.1 - e|) (window T) (𝓝 0) := by
    have f : Tendsto Prod.fst (window T) atTop := tendsto_fst
    simpa only [Function.comp_def,sub_self,abs_zero,mul_zero] using
      (((a.comp f).sub (tendsto_const_nhds (x := e))).abs.const_mul T)
  apply squeeze_zero_norm' _ l
  filter_upwards [time_bound T] with z hz
  exact (phase_lipschitz _ _ _).trans (mul_le_mul_of_nonneg_right hz (abs_nonneg _))

end
end Limits.Slow

namespace Limits.Slow
noncomputable section
open FieldTheory.Vacuum.Evolution Filter Topology
open scoped lp
set_option maxHeartbeats 900000
variable {ι α : Type*} {m c : ℝ}

private theorem wave_zero {l : Filter α} {u : α → ℓ²(ι, ℂ)} (g : ℓ²(ι, ℂ))
    (point : ∀ i, Tendsto (fun a => u a i) l (𝓝 0))
    (bound : ∀ᶠ a in l, ∀ i, ‖u a i‖ ≤ 2 * ‖g i‖) :
    Tendsto u l (𝓝 0) := by
  let err (a : α) (i : ι) := ‖u a i‖ ^ 2
  have hs : Summable (fun i => ‖g i‖ ^ 2) := by
    simpa using (lp.memℓp g).summable (by norm_num : 0 < (2 : ENNReal).toReal)
  have he (i : ι) : Tendsto (fun a => err a i) l (𝓝 0) := by
    simpa only [err,norm_zero,zero_pow (by decide : 2 ≠ 0)] using (point i).norm.pow 2
  have h : ∀ᶠ a in l, ∀ i, ‖err a i‖ ≤ 4 * ‖g i‖ ^ 2 := by
    filter_upwards [bound] with a ha i
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (norm_nonneg _) (ha i) 2).trans_eq (by ring)
  have ht : Tendsto (fun a => ∑' i, err a i) l (𝓝 (0 : ℝ)) := by
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence (hs.mul_left 4) he h
  have hn (a : α) : Real.sqrt (∑' i, err a i) = ‖u a‖ := by
    have e : ‖u a‖^2 = ∑' i, err a i := by
      simpa [err] using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) (u a)
    rw [← e,Real.sqrt_sq (norm_nonneg _)]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  simpa only [Function.comp_def,hn,Real.sqrt_zero] using
    (Real.continuous_sqrt.continuousAt.tendsto.comp ht)

/-- Any pointwise limit of real mode generators lifts to compact-time
strong convergence of the retained groups. -/
private theorem wave_continuity {d : ℝ → ι → ℝ} {e : ι → ℝ}
    (h : ∀ i, Tendsto (fun c => d c i) atTop (𝓝 (e i))) (f : ℓ²(ι, ℂ)) (T : ℝ) :
    TendstoUniformlyOn (fun c t => act (d c) t f) (fun t => act e t f) atTop (times T) := by
  rw [uniform_iff]
  apply wave_zero f
  · intro i
    simpa only [lp.coeFn_sub,Pi.sub_apply,act_apply,sub_mul,zero_mul] using
      (phase_close (h i) T).mul_const (f i)
  exact Eventually.of_forall fun z i =>
    (norm_sub_le (act (d z.1) z.2 f i) (act e z.2 f i)).trans_eq
      (by simp only [act_apply,norm_mul,norm_phase,one_mul,two_mul])

private theorem rest_action (m c t : ℝ) (P : ι → ℝ) (f : ℓ²(ι, ℂ)) :
    act (fun i => kinetic m c (P i)) t f =
      phase (-(m*c^2)) t • act (fun i => Real.sqrt (P i + (m*c)^2)) (c*t) f := by
  apply lp.ext
  funext i
  change phase _ _ * f i = phase _ _ * (phase _ _ * f i)
  rw [rest_phase, mul_assoc]

private theorem wave_limit (hm : 0 < m) {P : ι → ℝ} (hp : ∀ i, 0 ≤ P i)
    (f : ℓ²(ι, ℂ)) (T : ℝ) :
    TendstoUniformlyOn (fun c t => act (fun i => kinetic m c (P i)) t f)
      (fun t => act (fun i => quadratic m (P i)) t f) atTop (times T) :=
  wave_continuity (fun i => leading hm (hp i)) f T

end
end Limits.Slow

/-! Strong differentiability and uniqueness on the precise diagonal
generator domain. No time equation is imposed on vectors outside it. -/
namespace Limits.Slow
noncomputable section
open FieldTheory.Vacuum.Evolution Filter Topology
open scoped lp
set_option maxHeartbeats 950000
variable {ι : Type*} {e : ι → ℝ} {f g : ℓ²(ι, ℂ)}

/-- The graph of multiplication by a real frequency. -/
def Graph (e : ι → ℝ) (f g : ℓ²(ι, ℂ)) : Prop := ∀ i, g i = (e i : ℂ) * f i

def Solves (e : ι → ℝ) (ψ : ℝ → ℓ²(ι, ℂ)) : Prop :=
  ∀ t, ∃ v, HasDerivAt ψ v t ∧ Graph e (ψ t) (Complex.I • v)

private theorem mode_slope_bound (ω t h : ℝ) (v : ℂ) (ne : h ≠ 0) :
    ‖h⁻¹ • (phase ω (t+h) * v - phase ω t * v)‖ ≤ ‖(ω : ℂ) * v‖ := by
  have symm (a b : ℝ) : phase a b = phase b a := by unfold phase; rw [mul_comm b a]
  have r := phase_lipschitz (t+h) t ω
  rw [symm (t+h) ω, symm t ω,add_sub_cancel_left] at r
  rw [norm_smul,← sub_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_inv,Real.norm_eq_abs]
  calc
    _ ≤ |h|⁻¹ * ((|ω| * |h|) * ‖v‖) := by gcongr
    _ = _ := by field_simp

private theorem wave_derivative (a : Graph e f g) (t : ℝ) :
    HasDerivAt (fun s => act e s f) (-Complex.I • act e t g) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero,← tendsto_sub_nhds_zero_iff]
  apply wave_zero g
  · intro i
    have h := (mode_derivative (e i) t (f i)).tendsto_slope_zero
    have rhs : -Complex.I * (phase (e i) t * g i) =
        -(e i : ℂ) * Complex.I * (phase (e i) t * f i) := by rw [a i]; ring
    change Tendsto (fun h : ℝ =>
      h⁻¹ • (phase (e i) (t+h) * f i - phase (e i) t * f i) -
        -Complex.I * (phase (e i) t * g i)) _ _
    simp only [rhs]
    exact tendsto_sub_nhds_zero_iff.mpr h
  filter_upwards [self_mem_nhdsWithin] with h ne i
  change ‖h⁻¹ • (phase (e i) (t+h) * f i - phase (e i) t * f i) -
        -Complex.I * (phase (e i) t * g i)‖ ≤ 2 * ‖g i‖
  apply (norm_sub_le _ _).trans
  rw [norm_mul (-Complex.I),norm_neg,Complex.norm_I,norm_mul (phase _ _),
      norm_phase,one_mul,one_mul,two_mul]
  apply add_le_add_left
  rw [a i]
  exact mode_slope_bound _ _ _ _ ne

private theorem wave_solves (a : Graph e f g) : Solves e (fun t => act e t f) := by
  intro t
  refine ⟨_,wave_derivative a t,?_⟩
  rw [smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul]
  intro i
  rw [act_apply,act_apply,a i]
  ring

private theorem solution_unique {ψ : ℝ → ℓ²(ι, ℂ)} (h : Solves e ψ) (t : ℝ) :
    ψ t = act e t (ψ 0) := by
  apply lp.ext
  funext i
  let z (s : ℝ) := phase (-e i) s * ψ s i
  have hz (s : ℝ) : HasDerivAt z 0 s := by
    obtain ⟨v,hv,a⟩ := h s
    let ev := lp.evalCLM ℝ (fun _ : ι => ℂ) 2 i
    have dv : HasDerivAt (fun r => ψ r i) (v i) s := ev.hasFDerivAt.comp_hasDerivAt s hv
    have b : v i = -Complex.I * ((e i : ℂ) * ψ s i) := by
      rw [← a i]
      change v i = -Complex.I * (Complex.I * v i)
      rw [← mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul]
    have k := mode_derivative (-e i) s 1
    simp only [mul_one,Complex.ofReal_neg,neg_neg] at k
    convert k.mul dv using 1
    rw [b]
    ring
  have eq : z t = z 0 :=
    is_const_of_deriv_eq_zero (fun s => (hz s).differentiableAt) (fun s => (hz s).deriv) t 0
  unfold z at eq
  rw [phase_zero,one_mul] at eq
  rw [act_apply,← eq,← mul_assoc,← phase_shift,add_neg_cancel]
  simp [phase]

/-- The full ℓ² differential equation has a strong solution for, and
only for, vectors in the graph domain. Its trajectory is then forced. -/
theorem solution_iff (ψ : ℝ → ℓ²(ι, ℂ)) :
    Solves e ψ ↔ (∃ g, Graph e (ψ 0) g) ∧ ∀ t, ψ t = act e t (ψ 0) := by
  constructor
  · intro h
    obtain ⟨v,_,a⟩ := h 0
    exact ⟨⟨_,a⟩,solution_unique h⟩
  rintro ⟨⟨g,a⟩,eq⟩
  exact (funext eq).symm ▸ wave_solves a

end
end Limits.Slow

namespace Limits.Slow
open Physics FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.Evolution Filter Topology Single
open scoped lp
noncomputable section
/-- For each retained covariance the unique positive mass is √s. After
removing rest energy the positive frequencies of the squared spin block
give Schrödinger evolution on each wave, uniformly for |t| ≤ T. -/
theorem spin_to_slow (z : AllScales) (hz : Consequences z) (H : ℝ) (C : Cov)
    (hc : C ∈ (z.1 H).scalars) :
    ∃! p : Cal × Cal, Equilibrium.Round.readsPair C p ∧ Pairing.Statement p.2.val ∧
      ∀ (f : ℓ²(Mode, ℂ)) (T : ℝ), let m := Real.sqrt p.2.val
        TendstoUniformlyOn (fun (c t : ℝ) => phase (-(m*c^2)) t •
          act (fun k => Real.sqrt (Mass.level k (m*c))) (c*t) f)
          (fun t => act (fun k => omega k ^ 2 / (2*m)) t f) atTop (times T) := by
  obtain ⟨p,⟨hp,hb⟩,unique⟩ := hz.pairing H C hc
  refine ⟨p,⟨hp,hb,?_⟩,fun q hq => unique q ⟨hq.1,hq.2.1⟩⟩
  · intro f T
    have h := wave_limit (Real.sqrt_pos.mpr p.2.property) (P := fun k : Mode => omega k ^ 2)
      (fun _ => sq_nonneg _) f T
    simp only [rest_action] at h
    exact h

end
end Limits.Slow
