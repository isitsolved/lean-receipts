import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Physics.Thermal.Equilibrium

section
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

def localH (s : Finset Mode) : A := ∑ i ∈ s, (gap i : ℂ) • number i

theorem local_star (s : Finset Mode) : star (localH s) = localH s := by
  rw [localH,star_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [star_smul,(number_proj i).isSelfAdjoint.star_eq,Complex.star_def,Complex.conj_ofReal]

def Local (s : Finset Mode) (y : A) (ν : ℝ) : Prop :=
  Eigen fieldEvolution y ν ∧ localH s * y - y * localH s = (-(ν:ℂ)) • y

variable {s : Finset Mode} {x y : A} {u v : ℝ}

theorem lower_local {i : Mode} (h : i ∈ s) : Local s (lower i) (gap i) := by
  refine ⟨lower_spectrum i,?_⟩
  have n : number i * lower i = 0 := by rw [number,mul_assoc,square,mul_zero]
  have m : lower i * number i = lower i := by
    rw [number,← mul_assoc,eq_sub_of_add_eq (mixed i),sub_mul,one_mul,n,sub_zero]
  rw [localH,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem i h]
  · rw [smul_mul_assoc,mul_smul_comm,n,m,smul_zero,zero_sub,neg_smul]
  · intro j _ hj
    have a : Commute (lower i) (number j) := other hj.symm true
    rw [smul_mul_assoc,mul_smul_comm,a.eq,sub_self]

theorem Local.adjoint (h : Local s y v) : Local s (star y) (-v) := by
  refine ⟨spectral_star h.1,?_⟩
  have e := congrArg star h.2
  rw [star_sub,star_mul,star_mul,local_star,star_smul,star_neg,
    Complex.star_def,Complex.conj_ofReal,neg_smul] at e
  rw [Complex.ofReal_neg,neg_neg,← neg_sub, e,neg_neg]

theorem Local.product (a : Local s x u) (b : Local s y v) : Local s (x*y) (u+v) := by
  refine ⟨spectral_mul a.1 b.1,?_⟩
  calc
    _ = (localH s * x - x * localH s)*y + x*(localH s*y-y*localH s) := by
      simp only [sub_mul,mul_sub,mul_assoc]
      abel
    _ = _ := by rw [a.2,b.2,smul_mul_assoc,mul_smul_comm,← add_smul,Complex.ofReal_add,neg_add]

def supported (s : Finset Mode) (l : List (Bool × Mode)) := ∀ k ∈ l, k.2 ∈ s
def observables (s : Finset Mode) : Submodule ℂ A :=
  Submodule.span ℂ {x | ∃ l, supported s l ∧ x = word lower l}

theorem word_local {l : List (Bool × Mode)} (h : supported s l) :
    ∃ ν, Local s (word lower l) ν := by
  induction l with
  | nil =>
    exact ⟨0,by intro t; simp [word,Evolution.phase],by simp [word]⟩
  | cons k l ih =>
    obtain ⟨ν,hν⟩ := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    have hk := lower_local (h k (List.mem_cons_self ..))
    obtain ⟨b,i⟩ := k
    cases b
    · exact ⟨_,hk.product hν⟩
    · exact ⟨_,hk.adjoint.product hν⟩

theorem Local.motion (h : Local s y v) (t : ℝ) :
    HasDerivAt (fun r => fieldEvolution r y)
      (Complex.I • (localH s * fieldEvolution t y - fieldEvolution t y * localH s)) t := by
  have ph : HasDerivAt (Evolution.phase v)
      ((-(v:ℂ) * Complex.I) * Evolution.phase v t) t := by
    simpa only [mul_one] using Evolution.mode_derivative v t 1
  rw [h.1 t,mul_smul_comm,smul_mul_assoc,← smul_sub,h.2,funext h.1]
  convert ph.smul_const y using 1
  simp only [smul_smul]
  congr 1
  ring

theorem heisenberg {α : Flow} {h : Cal} {F : Velocity} (hf : fits (solution h) F)
    (ha : HeatFlow F α) (hx : x ∈ observables s) (t : ℝ) :
    HasDerivAt (fun r => α r x)
      (Complex.I • (localH s * α t x - α t x * localH s)) t := by
  rw [(flow_iff hf α).mp ha]
  unfold observables at hx
  induction hx using Submodule.span_induction with
  | mem x hm =>
    obtain ⟨l,hl,rfl⟩ := hm
    obtain ⟨_,a⟩ := word_local hl
    exact a.motion t
  | zero => simpa using hasDerivAt_const t (0 : A)
  | add x y _ _ a b =>
    simp only [map_add,mul_add,add_mul,add_sub_add_comm,smul_add]
    exact a.add b
  | smul r y _ a =>
    simp only [map_smul,mul_smul_comm,smul_mul_assoc,← smul_sub]
    rw [smul_comm Complex.I r]
    exact a.const_smul r

end
end Equilibrium.Heat
end

section
/-! Exact derivative of conjugation by bounded pulses on the determined
algebra. At first order the response of the integrated pulse is a causal
commutator integral for every input function. -/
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

open NormedSpace MeasureTheory

theorem continuous_orbit (x : A) : Continuous (fun t => fieldEvolution t x) := by
  have finite (z : A) (hz : z ∈ Submodule.span ℂ (Set.range (word algebraMode))) :
      Continuous (fun t => fieldEvolution t z) := by
    induction hz using Submodule.span_induction with
    | mem z h =>
      obtain ⟨l,rfl⟩ := h
      obtain ⟨v,hv,_⟩ := all_words 0 l
      rw [funext hv]
      unfold Evolution.phase
      fun_prop
    | zero => simp only [map_zero]; exact continuous_const
    | add _ _ _ _ h k => simp only [map_add]; exact h.add k
    | smul r _ _ h => simp only [map_smul]; exact (continuous_const (y:=r)).smul h
  obtain ⟨u,hu,t⟩ := mem_closure_iff_seq_limit.mp (mode_words_dense x)
  have cv : TendstoUniformly (fun n r => fieldEvolution r (u n))
      (fun r => fieldEvolution r x) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro d hd
    filter_upwards [Metric.tendsto_nhds.mp t d hd] with n hn
    intro r
    rw [(StarAlgEquiv.isometry (fieldEvolution r)).dist_eq,dist_comm]
    exact hn
  exact cv.continuous (Eventually.of_forall fun n => finite _ (hu n)).frequently

def pulse (B X : A) (s : ℝ) : A :=
  exp (s • (Complex.I • B)) * X * exp (s • (-(Complex.I • B)))

theorem derivative_pulse (B X : A) :
    HasDerivAt (pulse B X) (Complex.I • (B*X-X*B)) 0 := by
  have h := ((hasDerivAt_exp_smul_const (Complex.I • B) (0:ℝ)).mul_const X).mul
    (hasDerivAt_exp_smul_const (-(Complex.I • B)) (0:ℝ))
  simp only [zero_smul,exp_zero,one_mul,mul_one,mul_neg,smul_mul_assoc,mul_smul_comm,
    ← sub_eq_add_neg,← smul_sub] at h
  exact h

def commForm (φ : St) (X : A) : A →L[ℂ] ℂ where
  toFun B := φ (B*X-X*B)
  map_add' B C := by rw [add_mul,mul_add,add_sub_add_comm,map_add]
  map_smul' c B := by
    rw [smul_mul_assoc,mul_smul_comm,← smul_sub,map_smul]
    rfl
  cont := (map_continuous φ).comp ((continuous_id.mul continuous_const).sub
    (continuous_const.mul continuous_id))

theorem observed (φ : St) (B X : A) : HasDerivAt (fun s => φ (pulse B X s))
    (Complex.I * commForm φ X B) 0 := by
  let r : A →L[ℂ] ℂ := ⟨φ.toLinearMap,map_continuous φ⟩
  have d := (r.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0:ℝ) (derivative_pulse B X)
  change HasDerivAt (fun s => φ (pulse B X s)) (φ (Complex.I • (B * X - X * B))) 0 at d
  rw [map_smul,smul_eq_mul] at d
  exact d

def impulse (α : Flow) (Z : A) (f : ℝ → ℝ) (t : ℝ) : A :=
  ∫ s in (0:ℝ)..t, (f s : ℂ) • α s Z

def kernel (α : Flow) (φ : St) (Z X : A) (t : ℝ) : ℂ :=
  φ (Z * α t X - α t X * Z)

theorem stationary_kernel {φ : St} (fix : ∀ t x, φ (fieldEvolution t x) = φ x)
    (X Z : A) (s t : ℝ) :
    commForm φ (fieldEvolution t X) (fieldEvolution s Z) =
    kernel fieldEvolution φ Z X (t-s) := by
  unfold kernel
  rw [← fix s (Z * _ - _ * Z),map_sub,map_mul,map_mul,← fieldEvolution_add,
    add_sub_cancel]
  rfl

theorem response {φ : St} (fix : ∀ t x, φ (fieldEvolution t x) = φ x)
    (Z X : A) {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun s => φ (pulse (impulse fieldEvolution Z f t) (fieldEvolution t X) s))
      (Complex.I * ∫ u in (0:ℝ)..t, (f u : ℂ) * kernel fieldEvolution φ Z X (t-u)) 0 := by
  have hi : IntervalIntegrable (fun s => (f s : ℂ) • fieldEvolution s Z) volume 0 t :=
    ((Complex.continuous_ofReal.comp hf).smul (continuous_orbit Z)).intervalIntegrable _ _
  have d := observed φ (impulse fieldEvolution Z f t) (fieldEvolution t X)
  unfold impulse at d ⊢
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ hi] at d
  simp only [map_smul,smul_eq_mul,stationary_kernel fix] at d
  exact d

end
end Equilibrium.Heat
end

section
/-! Consequences of the one determination, including the exact information
about the inference system retained by the set of answers. The case test,
the answer set and the main theorem are unchanged. -/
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

open FieldTheory.Foundation Equilibrium.ThermalTable MeasureTheory

variable {S : Type*} (valid : S → Prop) (entails : S → S → Prop)

/-- Expand the entire comparison, including systems with no step. -/
theorem case_iff (h : Cal) (n : ℕ) (p : Mat × Mat) (C : Cov)
    (g : Geometry) (r : Report) (a : Profile) :
    comparison valid entails h n p C g r a ↔
      MU valid entails ∧ (Equilibrium.selectedLaw h).covers n p C g r ∧ a = resolved := by
  have at_mu (m : MU valid entails) : fixedLaw ∈ answers valid entails :=
    (Equilibrium.thermalDetermination valid entails m).1.symm ▸ Set.mem_singleton fixedLaw
  constructor
  · intro q
    obtain ⟨_,_,_,_,⟨sf,_⟩,_⟩ := q.1.1
    have m := necessary valid entails sf.2
    exact ⟨m,((at_mu m).2 h n p C g r a).mp q⟩
  · rintro ⟨m,k⟩
    exact ((at_mu m).2 h n p C g r a).mpr k

end
end Equilibrium.Heat
end
