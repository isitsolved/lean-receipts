import Localisation_II_Cut_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace
namespace LocalisationII.Scatter.Line

variable {W : ℤ → ℝ} {K : ℝ}

/-! Both comparison states are absolutely continuous. Their measures add exactly. -/
def matchAt (hw : ∀ j, |W j| ≤ K) (z : States) (l : Filter ℝ) (p m : Lattice.Space) : Prop :=
  Tendsto (fun t => dist (right (U (H hw) t z)) (U (Lattice.operator (plusBound hw)) t p)) l (𝓝 0) ∧
  Tendsto (fun t => dist (left (U (H hw) t z)) (U (Lattice.operator (minusBound hw)) t m)) l (𝓝 0)

theorem pair_limit {l : Filter ℝ}
    (ht : ∀ s : ℝ, Tendsto (fun t => t+s) l l)
    {A : States →L[ℂ] States} {B : Lattice.Space →L[ℂ] Lattice.Space}
    (hb : IsSelfAdjoint B) (J : States →L[ℂ] Lattice.Space) (z : States) (p : Lattice.Space)
    (hd : Tendsto (fun t => dist (J (U A t z)) (U B t p)) l (𝓝 0)) (s : ℝ) :
    Tendsto (fun t => ⟪J (U A t z), J (U A (t+s) z)⟫_ℂ) l (𝓝 ⟪p,U B s p⟫_ℂ) := by
  have hl : Tendsto (waveMap A B J z) l (𝓝 p) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine hd.congr' (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [dist_eq_norm,dist_eq_norm, ← U_norm hb (-t), map_sub, ← U_add, neg_add_cancel, U_zero]
    rfl
  apply (hl.inner (𝕜 := ℂ) (((U B s).continuous.tendsto p).comp (hl.comp (ht s)))).congr'
  apply Eventually.of_forall
  intro t
  simp only [Function.comp_apply, waveMap, ← U_add, show s + -(t+s) = -t by ring, U_inner hb]

theorem match_measure (hw : ∀ j, |W j| ≤ K) (z : States) {l : Filter ℝ} [l.NeBot]
    (ht : ∀ s : ℝ, Tendsto (fun t => t+s) l l) {p m : Lattice.Space}
    (h : matchAt hw z l p m) :
    endpointMeasure (self hw) z = Lattice.stateMeasure (plusBound hw) p +
      Lattice.stateMeasure (minusBound hw) m := by
  apply Measure.ext_of_charFun
  funext t
  have hp := pair_limit ht (Lattice.chain (plusBound hw)).selfadj right z p h.1 (-t)
  have hm := pair_limit ht (Lattice.chain (minusBound hw)).selfadj left z m h.2 (-t)
  have hd := hp.add hm
  simp only [← split_inner, U_add (H hw), U_inner (self hw)] at hd
  have hi (μ : Measure ℝ) [IsFiniteMeasure μ] :
      Integrable (fun x : ℝ => Complex.exp ((t:ℂ)*x*Complex.I)) μ := by
    apply (integrable_const (1:ℝ)).mono' (by fun_prop : Continuous
      (fun x : ℝ => Complex.exp ((t:ℂ)*x*Complex.I))).aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  rw [characteristic (self hw), charFun_apply_real, integral_add_measure (hi _) (hi _),
    ← charFun_apply_real, ← charFun_apply_real, Lattice.stateMeasure, Lattice.stateMeasure,
    characteristic, characteristic]
  exact tendsto_nhds_unique tendsto_const_nhds hd

def Scattered (hw : ∀ j, |W j| ≤ K) (z : States) (l : Filter ℝ) : Prop :=
  ∃ p m, matchAt hw z l p m ∧
    Lattice.stateMeasure (plusBound hw) p ≪ volume ∧
    Lattice.stateMeasure (minusBound hw) m ≪ volume ∧
    endpointMeasure (self hw) z = Lattice.stateMeasure (plusBound hw) p +
      Lattice.stateMeasure (minusBound hw) m

theorem scattering (hw : ∀ j, |W j| ≤ K) (z : States)
    (hz : endpointMeasure (self hw) z ≪ volume) :
    Scattered hw z atTop ∧ Scattered hw z atBot := by
  have close {l : Filter ℝ} [l.NeBot] (ht : ∀ s : ℝ, Tendsto (fun t => t+s) l l)
      {p m : Lattice.Space} (h : matchAt hw z l p m) : Scattered hw z l := by
    have he := match_measure hw z ht h
    rw [he] at hz
    exact ⟨p,m,h,(Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)).trans hz,
      (Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)).trans hz,he⟩
  constructor
  · obtain ⟨p,hp⟩ := asymptote (self hw) (Lattice.chain (plusBound hw)).selfadj
      (edge_right hw) hz
    obtain ⟨m,hm⟩ := asymptote (self hw) (Lattice.chain (minusBound hw)).selfadj
      (edge_left hw) hz
    exact close (p := p) (m := m) (fun s => tendsto_atTop_add_const_right _ s tendsto_id) ⟨hp,hm⟩
  · obtain ⟨p,hp⟩ := asymptote_back (self hw) (Lattice.chain (plusBound hw)).selfadj
      (edge_right hw) hz
    obtain ⟨m,hm⟩ := asymptote_back (self hw) (Lattice.chain (minusBound hw)).selfadj
      (edge_left hw) hz
    exact close (p := p) (m := m) (fun s => tendsto_atBot_add_const_right _ s tendsto_id) ⟨hp,hm⟩

end LocalisationII.Scatter.Line
