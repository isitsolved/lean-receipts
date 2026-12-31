import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Physics.Thermal.Spectrum

section
/-! Determine every decreasing, compositional exchange ratio at once.
No continuity assumption and no prescribed exponential. The positive
index is recovered from the ratio at unit frequency. -/
namespace Equilibrium.Heat
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.WeylOccupation
open scoped ComplexOrder Topology
open Filter
local notation "A" => FieldAlgebra
local notation "St" => State FieldAlgebra
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

open FieldTheory.Vacuum.FieldEvolution Single

def Ratio (w : ℝ → ℝ) : Prop :=
  StrictAnti w ∧ ∀ x y, w (x + y) = w x * w y

def boltzmann (b ν : ℝ) : ℝ := Real.exp (-(b*ν))

theorem proportional (f : ℝ →+ ℝ) (hf : StrictMono f) (x : ℝ) : f x = f 1 * x := by
  have hp : 0 < f 1 := (map_zero f) ▸ hf zero_lt_one
  have rat (q : ℚ) : f (q:ℝ) = (q:ℝ) * f 1 := by
    simpa only [Rat.smul_def,mul_one] using map_rat_smul f q (1 : ℝ)
  have h : f x / f 1 = x := by
    apply le_antisymm
    · by_contra! ne
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn ne
      have m := hf hq
      rw [rat] at m
      exact (not_lt.mpr m.le) ((lt_div_iff₀ hp).mp hq')
    · by_contra! ne
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn ne
      have m := hf hq'
      rw [rat] at m
      exact (not_lt.mpr m.le) ((div_lt_iff₀ hp).mp hq)
  exact ((div_eq_iff hp.ne').mp h).trans (mul_comm _ _)

theorem Ratio.at_zero {w : ℝ → ℝ} (h : Ratio w) : w 0 = 1 := by
  obtain ⟨x,hx⟩ : ∃ x, w x ≠ 0 := by
    by_contra! hz
    exact (h.1 zero_lt_one).ne ((hz 1).trans (hz 0).symm)
  exact mul_left_cancel₀ hx (by simpa only [add_zero,mul_one] using (h.2 x 0).symm)

theorem Ratio.pos {w : ℝ → ℝ} (h : Ratio w) (x : ℝ) : 0 < w x := by
  have ne : w (x/2) ≠ 0 := by
    intro he
    have a := h.2 (x/2) (-(x/2))
    rw [add_neg_cancel,h.at_zero,he,zero_mul] at a
    exact one_ne_zero a
  have a := h.2 (x/2) (x/2)
  rw [add_halves] at a
  exact a.symm ▸ mul_self_pos.mpr ne

theorem ratio_iff (w : ℝ → ℝ) :
    Ratio w ↔ ∃! b : ℝ, 0 < b ∧ w = boltzmann b := by
  constructor
  · intro h
    let f : ℝ →+ ℝ := {
      toFun := fun x => -Real.log (w x)
      map_zero' := by rw [h.at_zero,Real.log_one,neg_zero]
      map_add' := fun x y => by
        rw [h.2,Real.log_mul (h.pos x).ne' (h.pos y).ne',neg_add]
    }
    have hf : StrictMono f := fun x y hxy =>
      neg_lt_neg (Real.log_lt_log (h.pos y) (h.1 hxy))
    have hp : 0 < f 1 := (map_zero f) ▸ hf zero_lt_one
    refine ⟨f 1,⟨hp,funext fun x => ?_⟩,fun c hc => ?_⟩
    · rw [boltzmann,← proportional f hf x]
      change w x = Real.exp (- -Real.log (w x))
      rw [neg_neg,Real.exp_log (h.pos x)]
    · change c = -Real.log (w 1)
      rw [hc.2,boltzmann,Real.log_exp,mul_one,neg_neg]
  · rintro ⟨b,⟨hb,rfl⟩,_⟩
    refine ⟨fun x y hxy => Real.exp_lt_exp.mpr (neg_lt_neg
      (mul_lt_mul_of_pos_left hxy hb)),fun x y => ?_⟩
    rw [boltzmann,boltzmann,boltzmann,mul_add,neg_add,Real.exp_add]

def Balanced (α : Flow) (w : ℝ → ℝ) (φ : St) : Prop :=
  Ratio w ∧ φ 1 = 1 ∧ ∀ y ν, Eigen α y ν → ∀ x, φ (x*y) = (w ν : ℂ) * φ (y*x)

theorem classify (w : ℝ → ℝ) (φ : St) :
    Balanced fieldEvolution w φ ↔ ∃! b : ℝ, 0 < b ∧ w = boltzmann b ∧ φ = state b := by
  constructor
  · rintro ⟨hr,hn,hc⟩
    obtain ⟨b,⟨hb,rfl⟩,one⟩ := (ratio_iff w).mp hr
    exact ⟨b,⟨hb,rfl,(equilibrium_iff hb φ).mp ⟨hn,hc⟩⟩,fun c h => one c ⟨h.1,h.2.1⟩⟩
  · rintro ⟨b,⟨hb,rfl,rfl⟩,_⟩
    exact ⟨⟨fun _ _ h => Real.exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_left h hb)),
      fun x y => by rw [boltzmann,boltzmann,boltzmann,mul_add,neg_add,Real.exp_add]⟩,tested hb⟩

end
end Equilibrium.Heat
end

section
/-! Use the rotated coordinate z = a - it so that Re z is the height
of the physical strip. Hadamard interpolation gives uniqueness already
from the lower boundary, as well as uniform control on differences. -/
namespace Equilibrium.Heat
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.WeylOccupation
open scoped ComplexOrder Topology
open Filter
local notation "A" => FieldAlgebra
local notation "St" => State FieldAlgebra
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

open FieldTheory.Vacuum.FieldEvolution Single
open Complex.HadamardThreeLines

abbrev band (b : ℝ) := verticalClosedStrip 0 b
def edge (a t : ℝ) : ℂ := (a : ℂ) - (t : ℂ) * Complex.I
theorem height (a t : ℝ) : (edge a t).re = a := by simp [edge]
theorem edge_of {z : ℂ} {a : ℝ} (h : z.re = a) : edge a (-z.im) = z := by
  rw [edge,Complex.ofReal_neg,neg_mul,sub_neg_eq_add,← h,Complex.re_add_im]

structure Hol (b : ℝ) (f : ℂ → ℂ) : Prop where
  continuous : ContinuousOn f (band b)
  diff : DifferentiableOn ℂ f (verticalStrip 0 b)
  bound : ∃ M : ℝ, ∀ z ∈ band b, ‖f z‖ ≤ M

variable {b : ℝ} {f g : ℂ → ℂ} {z : ℂ}

theorem Hol.bdd (h : Hol b f) : BddAbove ((norm ∘ f) '' band b) := by
  obtain ⟨m,hm⟩ := h.bound
  exact ⟨m,by rintro _ ⟨y,hy,rfl⟩; exact hm y hy⟩

theorem Hol.dc (h : Hol b f) (hb : 0 < b) : DiffContOnCl ℂ f (verticalStrip 0 b) := by
  refine ⟨h.diff,?_⟩
  rw [verticalStrip,Complex.closure_preimage_re,closure_Ioo hb.ne]
  exact h.continuous

theorem Hol.add (h : Hol b f) (k : Hol b g) : Hol b (fun z => f z + g z) := by
  obtain ⟨a,u⟩ := h.bound
  obtain ⟨d,v⟩ := k.bound
  exact ⟨h.continuous.add k.continuous,h.diff.add k.diff,a+d,
    fun y hy => (norm_add_le _ _).trans (add_le_add (u y hy) (v y hy))⟩

theorem Hol.sub (h : Hol b f) (k : Hol b g) : Hol b (fun z => f z - g z) := by
  obtain ⟨a,u⟩ := h.bound
  obtain ⟨d,v⟩ := k.bound
  exact ⟨h.continuous.sub k.continuous,h.diff.sub k.diff,a+d,
    fun y hy => (norm_sub_le _ _).trans (add_le_add (u y hy) (v y hy))⟩

theorem Hol.scale (h : Hol b f) (r : ℂ) : Hol b (fun z => r * f z) := by
  obtain ⟨a,u⟩ := h.bound
  refine ⟨continuousOn_const.mul h.continuous,(differentiableOn_const _).mul h.diff,
    ‖r‖*a,fun y hy => ?_⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (u y hy) (norm_nonneg r)

theorem Hol.det (h : Hol b f) (k : Hol b g) (hb : 0 < b)
    (low : ∀ t : ℝ, f (edge 0 t) = g (edge 0 t)) : Set.EqOn f g (band b) := by
  let u := fun y => f y - g y
  have q : Hol b u := h.sub k
  have e : sSupNormIm u 0 = 0 := by
    refine le_antisymm (csSup_le ?_ ?_) (sSupNormIm_nonneg _ _)
    · exact ⟨_,0,by simp,rfl⟩
    · rintro _ ⟨y,hy,rfl⟩
      have p := low (-y.im)
      rw [edge_of (show y.re = 0 from hy)] at p
      simp [u,p]
  intro y hy
  have a := norm_le_interpStrip_of_mem_verticalClosedStrip hb hy (q.dc hb) q.bdd
  simpa [interpStrip',e,u,sub_eq_zero,show sSupNormIm (fun t => f t - g t) 0 = 0 from e] using a

theorem Hol.max (h : Hol b f) (hb : 0 < b) {R : ℝ} (hR : 0 ≤ R)
    (lo : ∀ t : ℝ, ‖f (edge 0 t)‖ ≤ R) (hi : ∀ t : ℝ, ‖f (edge b t)‖ ≤ R)
    (hz : z ∈ band b) : ‖f z‖ ≤ R := by
  have u := norm_le_interp_of_mem_verticalClosedStrip' (a := R) (b := R)
    hb hz (h.dc hb) h.bdd
    (fun w hw => by simpa only [edge_of (show w.re = 0 from hw)] using lo (-w.im))
    (fun w hw => by simpa only [edge_of (show w.re = b from hw)] using hi (-w.im))
  have hh : z.re ∈ Set.Icc 0 b := hz
  have p := div_nonneg hh.1 hb.le
  have q := sub_nonneg.mpr ((div_le_one hb).mpr hh.2)
  rwa [sub_zero,sub_zero,← Real.rpow_add_of_nonneg hR q p,sub_add_cancel,Real.rpow_one] at u

def wave (ν : ℝ) (z : ℂ) := Complex.exp (z * ν)

theorem wave_hol (b ν : ℝ) : Hol b (wave ν) := by
  refine ⟨by unfold wave; fun_prop,by unfold wave; fun_prop,
    Real.exp (max 0 (b * ν)),fun z hz => ?_⟩
  rw [wave,Complex.norm_exp,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,
    mul_zero,sub_zero,Real.exp_le_exp]
  rcases le_total ν 0 with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos hz.1 h).trans (le_max_left _ _)
  · exact (mul_le_mul_of_nonneg_right hz.2 h).trans (le_max_right _ _)

theorem wave_edge (ν a t : ℝ) :
    wave ν (edge a t) = (Real.exp (a*ν) : ℂ) * Evolution.phase ν t := by
  rw [wave,edge,Evolution.phase,Complex.ofReal_exp,← Complex.exp_add]
  congr 1
  push_cast
  ring

end
end Equilibrium.Heat
end

section
/-! Full bounded analytic Kubo–Martin–Schwinger boundary condition for
arbitrary algebra elements. In z = a - it the two edges are a = 0,b.
The lower edge alone determines a unique function on the entire strip. -/
namespace Equilibrium.Heat
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.WeylOccupation
open scoped ComplexOrder Topology
open Filter
local notation "A" => FieldAlgebra
local notation "St" => State FieldAlgebra
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

open FieldTheory.Vacuum.FieldEvolution Single
open Complex.HadamardThreeLines

structure Boundary (α : Flow) (b : ℝ) (φ : St) (x y : A) (f : ℂ → ℂ) : Prop where
  hol : Hol b f
  bottom : ∀ t, f (edge 0 t) = φ (x * α t y)
  top : ∀ t, f (edge b t) = φ (α t y * x)

def KMS (α : Flow) (b : ℝ) (φ : St) : Prop :=
  φ 1 = 1 ∧ ∀ x y, ∃ f, Boundary α b φ x y f

variable {α : Flow} {b ν : ℝ} {x y y' : A} {φ : St} {f g : ℂ → ℂ}

theorem Boundary.add (h : Boundary α b φ x y f) (k : Boundary α b φ x y' g) :
    Boundary α b φ x (y+y') (fun z => f z + g z) :=
  ⟨h.hol.add k.hol,fun t => by rw [h.bottom,k.bottom,map_add,mul_add,map_add],
    fun t => by rw [h.top,k.top,map_add,add_mul,map_add]⟩

theorem Boundary.smul (h : Boundary α b φ x y f) (r : ℂ) :
    Boundary α b φ x (r • y) (fun z => r * f z) :=
  ⟨h.hol.scale r,fun t => by rw [h.bottom,map_smul,mul_smul_comm,map_smul,smul_eq_mul],
    fun t => by rw [h.top,map_smul,smul_mul_assoc,map_smul,smul_eq_mul]⟩

theorem Boundary.lipschitz (h : Boundary α b φ x y f) (k : Boundary α b φ x y' g)
    (hb : 0 < b) (hn : φ 1 = 1) {z : ℂ} (hz : z ∈ band b) :
    dist (f z) (g z) ≤ ‖x‖ * dist y y' := by
  have bd (w : A) : ‖φ w‖ ≤ ‖w‖ := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using bounded φ hn w
  rw [dist_eq_norm,dist_eq_norm]
  refine (h.hol.sub k.hol).max hb (by positivity) ?_ ?_ hz
  · intro t
    rw [h.bottom,k.bottom,← map_sub,← mul_sub,← map_sub]
    exact (bd _).trans (by simpa only [StarAlgEquiv.norm_map] using norm_mul_le x (α t (y-y')))
  · intro t
    rw [h.top,k.top,← map_sub,← sub_mul,← map_sub,mul_comm ‖x‖]
    exact (bd _).trans (by simpa only [StarAlgEquiv.norm_map] using norm_mul_le (α t (y-y')) x)

theorem eigen_boundary (hb : 0 < b) (h : Eigen α y ν) (φ : St) (x : A) :
    (∃ f, Boundary α b φ x y f) ↔ φ (x*y) = rate b ν * φ (y*x) := by
  have lo (t : ℝ) : φ (x*y) * wave ν (edge 0 t) = φ (x * α t y) := by
    rw [wave_edge,zero_mul,Real.exp_zero,Complex.ofReal_one,one_mul,h t,
      mul_smul_comm,map_smul,smul_eq_mul,mul_comm]
  have inv : (Real.exp (b*ν) : ℂ) * rate b ν = 1 := by
    rw [rate,← Complex.ofReal_mul,← Real.exp_add,add_neg_cancel,Real.exp_zero,Complex.ofReal_one]
  constructor
  · rintro ⟨f,u⟩
    have a := u.hol.det ((wave_hol b ν).scale (φ (x*y))) hb
      (fun t => (u.bottom t).trans (lo t).symm)
    have eq := a (show edge b 0 ∈ band b from by
      change (edge b 0).re ∈ Set.Icc 0 b
      rw [height]
      exact ⟨hb.le,le_rfl⟩)
    change f (edge b 0) = φ (x*y) * wave ν (edge b 0) at eq
    rw [u.top,h 0,Evolution.phase_zero,one_smul,wave_edge,Evolution.phase_zero,mul_one] at eq
    rw [eq,mul_comm (rate b ν),mul_assoc,inv,mul_one]
  · intro e
    refine ⟨_,(wave_hol b ν).scale (φ (x*y)),lo,fun t => ?_⟩
    rw [h t,smul_mul_assoc,map_smul,smul_eq_mul,wave_edge,e]
    calc
      _ = ((Real.exp (b*ν) : ℂ) * rate b ν) *
          (Evolution.phase ν t * φ (y*x)) := by ring
      _ = _ := by rw [inv,one_mul]

theorem kms_implies (hb : 0 < b) (h : KMS α b φ) : SpectralBalance α b φ :=
  ⟨h.1,fun y _ hy x => (eigen_boundary hb hy φ x).mp (h.2 x y)⟩

end
end Equilibrium.Heat
end

section
/-! Analytic continuation of all correlation functions for this same
field. The left observable is arbitrary throughout. Completeness enters
through the uniform estimate on the right observable. -/
namespace Equilibrium.Heat
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.WeylOccupation
open scoped ComplexOrder Topology
open Filter
local notation "A" => FieldAlgebra
local notation "St" => State FieldAlgebra
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

open FieldTheory.Vacuum.FieldEvolution Single
open Complex.HadamardThreeLines

variable {α : Flow} {b : ℝ} {x y : A} {φ : St}

theorem closure_boundary (hb : 0 < b) (hn : φ 1 = 1) {u : ℕ → A}
    (ht : Tendsto u atTop (𝓝 y)) {F : ℕ → ℂ → ℂ}
    (h : ∀ n, Boundary α b φ x (u n) (F n)) :
    ∃ f, Boundary α b φ x y f := by
  have un : UniformCauchySeqOn F atTop (band b) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hp
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq
      (ε / (‖x‖+1)) (by positivity)
    refine ⟨N,fun m hm n hn' z hz => ((h m).lipschitz (h n) hb hn hz).trans_lt ?_⟩
    have t := (lt_div_iff₀ (by positivity : 0 < ‖x‖+1)).mp (hN m hm n hn')
    nlinarith [dist_nonneg (x := u m) (y := u n)]
  let f := fun z => atTop.limUnder (fun n => F n z)
  have conv : TendstoUniformlyOn F f atTop (band b) :=
    un.tendstoUniformlyOn_of_tendsto (fun _ hz => (un.cauchySeq hz).tendsto_limUnder)
  have hol : Hol b f := by
    have sub : verticalStrip 0 b ⊆ band b := Set.preimage_mono Set.Ioo_subset_Icc_self
    refine ⟨conv.continuousOn (Eventually.of_forall fun n => (h n).hol.continuous).frequently,
      (conv.mono sub).tendstoLocallyUniformlyOn.differentiableOn
        (Eventually.of_forall fun n => (h n).hol.diff)
        (isOpen_Ioo.preimage Complex.continuous_re),?_⟩
    obtain ⟨k,hk⟩ := (Metric.tendstoUniformlyOn_iff.mp conv 1 one_pos).exists
    obtain ⟨R,hR⟩ := (h k).hol.bound
    refine ⟨1+R,fun z hz => ?_⟩
    have a := hk z hz
    rw [dist_eq_norm] at a
    exact (norm_le_norm_sub_add (f z) (F k z)).trans (add_le_add a.le (hR z hz))
  have orbit (t : ℝ) : Tendsto (fun n => α t (u n)) atTop (𝓝 (α t y)) :=
    (StarAlgEquiv.isometry (α t)).continuous.continuousAt.tendsto.comp ht
  refine ⟨f,hol,fun t => ?_,fun t => ?_⟩
  · have hz : edge 0 t ∈ band b := by
      change (edge 0 t).re ∈ Set.Icc 0 b
      rw [height]
      exact ⟨le_rfl,hb.le⟩
    exact tendsto_nhds_unique_of_eventuallyEq (conv.tendsto_at hz)
      ((map_continuous φ).continuousAt.tendsto.comp ((orbit t).const_mul x))
      (Eventually.of_forall fun n => (h n).bottom t)
  · have hz : edge b t ∈ band b := by
      change (edge b t).re ∈ Set.Icc 0 b
      rw [height]
      exact ⟨hb.le,le_rfl⟩
    exact tendsto_nhds_unique_of_eventuallyEq (conv.tendsto_at hz)
      ((map_continuous φ).continuousAt.tendsto.comp ((orbit t).mul_const x))
      (Eventually.of_forall fun n => (h n).top t)

theorem kms_of_equilibrium (hb : 0 < b) (h : SpectralBalance fieldEvolution b φ) :
    KMS fieldEvolution b φ := by
  refine ⟨h.1,fun x y => ?_⟩
  have finite (w : A) (hw : w ∈ Submodule.span ℂ (Set.range (word algebraMode))) :
      ∃ f, Boundary fieldEvolution b φ x w f := by
    induction hw using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨ls,rfl⟩ := hz
      obtain ⟨e,he,_⟩ := all_words b ls
      exact (eigen_boundary hb he φ x).mpr (h.2 _ e he x)
    | zero =>
      exact ⟨fun _ => 0,⟨continuousOn_const,differentiableOn_const _,0,
        fun _ _ => (norm_zero : ‖(0:ℂ)‖ = 0).le⟩,by simp,by simp⟩
    | add _ _ _ _ ih ik =>
      obtain ⟨_,a⟩ := ih
      obtain ⟨_,k⟩ := ik
      exact ⟨_,a.add k⟩
    | smul r _ _ ih =>
      obtain ⟨_,a⟩ := ih
      exact ⟨_,a.smul r⟩
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp (mode_words_dense y)
  choose F hF using fun n => finite (u n) (hu n)
  exact closure_boundary hb h.1 ht hF

theorem kms_iff (hb : 0 < b) (φ : St) :
    KMS fieldEvolution b φ ↔ φ = state b :=
  (show KMS fieldEvolution b φ ↔ SpectralBalance fieldEvolution b φ from
    ⟨kms_implies hb,kms_of_equilibrium hb⟩).trans (equilibrium_iff hb φ)

end
end Equilibrium.Heat
end

section
/-! The continuation has no mode readings, no basis and no formula for a
state among its tests. Given a velocity fitting the solution curves, the
vacuum report is equivalent to the cold end of this family. -/
namespace Equilibrium.Heat
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.WeylOccupation
open scoped ComplexOrder Topology
open Filter
local notation "A" => FieldAlgebra
local notation "St" => State FieldAlgebra
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

open FieldTheory.Vacuum.FieldEvolution FieldTheory.Vacuum.ConcreteWeyl FieldTheory.Vacuum.ModeReadings
open Single hiding Report
open Dynamics.SolutionLaw
open FrameBoost FrameBoost.Slice FrameBoost.Transport

abbrev Temp := Set.Ioi (0 : ℝ)

structure Profile where
  flow : Flow
  family : Temp → St

def HeatFlow (F : Velocity) (α : Flow) : Prop :=
  ∀ (x : Spinor) (ν : ℝ), (∀ t, F t x = (-Complex.I) • ((ν : ℂ) • x)) →
    ∀ s, α s (field (embedIsometry x)) = Evolution.phase ν s • field (embedIsometry x)

def Extends (F : Velocity) (φ : St) (p : Profile) : Prop :=
  HeatFlow F p.flow ∧ (∀ b, KMS p.flow b.val (p.family b)) ∧
    ∀ x, Tendsto (fun b => p.family b x) atTop (𝓝 (φ x))

def resolved : Profile := ⟨fieldEvolution,fun b => state b.val⟩

theorem flow_iff {h : Cal} {F : Velocity} (hf : fits (solution h) F) (α : Flow) :
    HeatFlow F α ↔ α = fieldEvolution := by
  rw [(determined h F).mp hf]
  let L : strip → Op := fun _ => dirac
  have hl (t : strip) : SliceTest (L t) (slope t.val) := (instant _ _).mpr rfl
  rw [← carries_iff L hl α]
  constructor
  · intro p x ν he
    exact p x ν (fun t => congrArg ((-Complex.I) • ·) (he t))
  · intro p x ν he
    exact p x ν (fun t => smul_right_injective Spinor
      (neg_ne_zero.mpr Complex.I_ne_zero) (he t))

theorem cold_end (x : A) :
    Tendsto (fun b => resolved.family b x) atTop (𝓝 (completedWeylState x)) :=
  (tendsto_comp_val_Ioi_atTop (a := 0) (f := fun b => state b x)).mpr (cold x)

theorem old_state (φ : St) :
    Equilibrium.reads Set.univ φ ↔ φ = completedWeylState := by
  rw [Equilibrium.original_readings]
  obtain ⟨_,_,uniq⟩ := Dynamics.SignedExtension.original
  have ok : Dynamics.SignedExtension.signed completedWeylState :=
    (Single.ground_iff _).mp Single.ground_state
  exact ⟨fun h => (uniq _ h).trans (uniq _ ok).symm,by rintro rfl; exact ok⟩

theorem extends_iff {h : Cal} {F : Velocity} (hf : fits (solution h) F)
    (φ : St) (p : Profile) :
    Extends F φ p ↔ Equilibrium.reads Set.univ φ ∧ p = resolved := by
  rw [Extends,flow_iff hf,old_state]
  rcases p with ⟨α,w⟩
  constructor
  · rintro ⟨rfl,good,lim⟩
    have eq : w = resolved.family := funext fun b => (kms_iff b.property _).mp (good b)
    subst w
    refine ⟨?_,rfl⟩
    apply DFunLike.ext
    intro x
    exact tendsto_nhds_unique (lim x) (cold_end x)
  · rintro ⟨rfl,eq⟩
    change Profile.mk α w = Profile.mk fieldEvolution (fun b => state b.val) at eq
    obtain ⟨rfl,rfl⟩ := Profile.mk.inj eq
    exact ⟨rfl,fun b => (kms_iff b.property _).mpr rfl,cold_end⟩

end
end Equilibrium.Heat
end

section
/-! Identical first comparisons and exactly the same population. The
alternative final test mentions no basis, sign, energy, spectral projection,
exponential weight, Gibbs formula or preferred temperature. -/

namespace Equilibrium.Heat
noncomputable section
open Single hiding Report
open Dynamics.SolutionLaw FieldTheory.Foundation AtTheRecord
open FieldTheory.Vacuum.ModeReadings
open scoped Matrix BigOperators
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000

variable {S : Type*} (valid : S → Prop) (entails : S → S → Prop)

def comparison (h : Cal) (n : ℕ) (p : Mat × Mat) (C : Cov) (g : Geometry)
    (r : Report) (a : Profile) : Prop :=
  (InferenceOpening.starts valid entails h n p C g.patch ∧
    readCoefficient h C g.coefficient ∧ readPlanes p C g.planes) ∧
  (fits (solution h) r.1 ∧ Extends r.1 r.2.1 a ∧
    ∀ u, r.2.2 u = r.2.1 (field u * star (field u)))

abbrev Candidate := (Cal → Equilibrium.Law) × (Cal → Profile)
def fixedLaw : Candidate := (Equilibrium.selectedLaw,fun _ => resolved)
def answers : Set Candidate :=
  {z | (∀ h, ∃ n p C g r a, comparison valid entails h n p C g r a) ∧
    (∀ h n p C g r a, comparison valid entails h n p C g r a ↔
      (z.1 h).covers n p C g r ∧ a = z.2 h)}

theorem pointwise (h : Cal) (n : ℕ) (p : Mat × Mat) (C : Cov) (g : Geometry)
    (r : Report) (a : Profile) :
    comparison valid entails h n p C g r a ↔
      InferenceOpening.question valid entails h n p C g r ∧ a = resolved := by
  constructor
  · rintro ⟨baseReport,hf,ext,w⟩
    obtain ⟨read,eq⟩ := (extends_iff hf _ _).mp ext
    exact ⟨⟨baseReport,hf,read,w⟩,eq⟩
  · rintro ⟨⟨baseReport,hf,read,w⟩,eq⟩
    exact ⟨baseReport,hf,(extends_iff hf _ _).mpr ⟨read,eq⟩,w⟩

theorem unchanged (h : Cal) (n : ℕ) (p : Mat × Mat) (C : Cov) (g : Geometry)
    (r : Report) :
    InferenceOpening.question valid entails h n p C g r ↔
      ∃! a, comparison valid entails h n p C g r a := by
  simp_rw [pointwise valid entails h n p C g r]
  exact ⟨fun q => ⟨resolved,⟨q,rfl⟩,fun _ e => e.2⟩,fun ⟨_,e,_⟩ => e.1⟩

theorem graph (z : Candidate) :
    z ∈ answers valid entails ↔
      z.1 ∈ Equilibrium.answersTo (InferenceOpening.question valid entails) ∧
      z.2 = (fun _ => resolved) := by
  constructor
  · rintro ⟨ok,precise⟩
    have single (h : Cal) : z.2 h = resolved := by
      obtain ⟨n,p,C,g,r,a,pass⟩ := ok h
      exact ((precise h n p C g r a).mp pass).2.symm.trans
        ((pointwise valid entails h n p C g r a).mp pass).2
    refine ⟨⟨fun h => ?_,fun h n p C g r => ?_⟩,funext single⟩
    · obtain ⟨n,p,C,g,r,a,pass⟩ := ok h
      exact ⟨n,p,C,g,r,((pointwise valid entails h n p C g r a).mp pass).1⟩
    · have eq := (pointwise valid entails h n p C g r resolved).symm.trans
        (precise h n p C g r resolved)
      simpa only [single,and_true] using eq
  · rintro ⟨⟨ok,precise⟩,eq⟩
    refine ⟨fun h => ?_,fun h n p C g r a => ?_⟩
    · obtain ⟨n,p,C,g,r,q⟩ := ok h
      exact ⟨n,p,C,g,r,resolved,(pointwise valid entails h n p C g r _).mpr ⟨q,rfl⟩⟩
    · rw [eq,pointwise,precise]

/-- No inference makes the zero displacement indistinguishable from
a nonzero difference of labels. Every matrix fixes zero. -/
theorem necessary {k : ℕ} {M : Matrix (Fin (k+3)) (Fin (k+3)) ℝ}
    (ok : Complete (InferenceOpening.profile (InferenceOpening.patterns valid entails (k+3)))
      (fun x => M *ᵥ x)) : MU valid entails := by
  classical
  by_contra none
  let a : Fin (k+3) := ⟨0,by omega⟩
  let b : Fin (k+3) := ⟨1,by omega⟩
  have ne : a ≠ b := fun h => Nat.noConfusion (congrArg Fin.val h)
  let v := BinaryComparison.label a - BinaryComparison.label b
  have nonzero : v ≠ 0 := by
    intro e
    have bad := congrFun e a
    simp [v,BinaryComparison.label,ne] at bad
  let A := InferenceOpening.patterns valid entails (k+3)
  have eq : InferenceOpening.profile A v = InferenceOpening.profile A 0 := by
    funext i
    unfold InferenceOpening.profile InferenceOpening.score
    congr 1
    apply Finset.sum_congr rfl
    intro f hf
    obtain ⟨x,y,T,sound,bits⟩ := (Finset.mem_filter.mp hf).2
    have h (j : Fin (k+3)) : Dynamics.Opening.sign f j = -1 :=
      ite_eq_right (fun t => none ⟨x,y,sound j x y ((bits j).mp t)⟩)
    simp only [h,mul_neg_one,Finset.sum_neg_distrib,Finset.sum_add_distrib,Pi.zero_apply]
    simp [v,BinaryComparison.label,Finset.sum_sub_distrib]
  exact nonzero (((ok 0 v).mp ⟨v,eq,rfl⟩).elim id (fun h => h.trans (Matrix.mulVec_zero _)))

theorem trigger {z : Candidate} (hz : z ∈ answers valid entails) : MU valid entails := by
  obtain ⟨_,_,_,_,_,_,⟨⟨_,_,_,_,⟨sf,_⟩,_⟩,_⟩,_⟩ := hz.1 ⟨1,zero_lt_one⟩
  exact necessary valid entails sf.2

theorem exact_class (z : Candidate) :
    z ∈ answers valid entails ↔ MU valid entails ∧ z = fixedLaw := by
  constructor
  · intro hz
    have m := trigger valid entails hz
    obtain ⟨baseReport,eq⟩ := (graph valid entails z).mp hz
    rw [InferenceOpening.determination valid entails m,Set.mem_singleton_iff] at baseReport
    exact ⟨m,Prod.ext baseReport eq⟩
  · rintro ⟨m,rfl⟩
    rw [graph,InferenceOpening.determination valid entails m]
    exact ⟨rfl,rfl⟩

end
end Equilibrium.Heat
end
