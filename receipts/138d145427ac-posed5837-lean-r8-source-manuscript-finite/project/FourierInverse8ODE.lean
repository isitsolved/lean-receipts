import FourierInverse8Coeff
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! §9. A differential identity that loses one factor of z−1 at a time. -/
noncomputable section
open Real Filter Topology MeasureTheory AddCircle
open scoped ComplexConjugate
namespace Trinomial.LogMultiplier
local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩

def ω : ℂ := 2 * π * Complex.I

lemma ω_ne : ω ≠ 0 := by
  unfold ω
  exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_pos.ne'))
    Complex.I_ne_zero

def layer (H : ℕ) (y : ℝ) (x : Tor) : ℂ :=
  (phase x - 1)^H * ((distSq (phase x) ^ y : ℝ):ℂ)

lemma layer_cont (H : ℕ) {y : ℝ} (hy : 0 ≤ y) : Continuous (layer H y) := by
  have hc : Continuous (fun x => distSq (phase x) ^ y) :=
    Continuous.rpow_const (by unfold distSq phase;fun_prop) (fun _ => Or.inr hy)
  exact (show Continuous (fun x => (phase x - 1)^H) by unfold phase;fun_prop).mul
    (Complex.continuous_ofReal.comp hc)

lemma phase_neq {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) : phase (t:Tor) ≠ 1 := by
  intro h
  rw [phase,fourier_one,Circle.coe_eq_one] at h
  have hz : (t:Tor) = 0 := injective_toCircle one_ne_zero (by simpa using h)
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff _).mp hz
  rw [zsmul_eq_mul,mul_one] at hn
  have hp : (0:ℤ) < n := by exact_mod_cast (show (0:ℝ) < n by linarith [ht.1])
  have hq : n < (1:ℤ) := by exact_mod_cast (show (n:ℝ) < 1 by linarith [ht.2])
  omega

lemma character_deriv (n : ℤ) (t : ℝ) :
    HasDerivAt (fun r : ℝ => fourier n (r:Tor)) (ω * n * fourier n (t:Tor)) t := by
  simpa [ω] using hasDerivAt_fourier 1 n t

lemma phase_deriv (t : ℝ) :
    HasDerivAt (fun r : ℝ => phase (r:Tor)) (ω * phase (t:Tor)) t := by
  simpa [phase] using character_deriv 1 t

lemma distSq_deriv (t : ℝ) :
    ∃ u : ℝ, HasDerivAt (fun r : ℝ => distSq (phase (r:Tor))) u t ∧
      (phase (t:Tor)-1)*(u:ℂ) = ω * (phase (t:Tor)+1)*distSq (phase (t:Tor)) := by
  let z := phase (t:Tor)
  let c := fourier (-1) (t:Tor)
  have id (x : Tor) : (distSq (phase x):ℂ) = (1-phase x)*(1-fourier (-1) x) := by
    rw [distSq,← Complex.normSq_eq_norm_sq,←Complex.mul_conj,map_sub,map_one,
      fourier_neg,phase]
  have hc : z*c = 1 := by
    unfold z c phase;rw [←fourier_add,add_neg_cancel,fourier_zero]
  have hh := ((phase_deriv t).const_sub 1).norm_sq
  refine ⟨_,hh,?_⟩
  have h1 := hh.ofReal_comp
  change HasDerivAt (fun r : ℝ => (distSq (phase (r:Tor)):ℂ)) _ t at h1
  simp_rw [id] at h1
  have h2 := ((phase_deriv t).const_sub 1).mul ((character_deriv (-1) t).const_sub 1)
  rw [h1.unique h2,id]
  change (z-1)*(-(ω*z)*(1-c)+(1-z)*(-(ω*((-1:ℤ):ℂ)*c))) = ω*(z+1)*((1-z)*(1-c))
  push_cast
  linear_combination -ω*(z-1)*hc

lemma layer_deriv (H : ℕ) (y : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (fun r : ℝ => layer (H+1) y (r:Tor))
      (ω * (((H:ℂ)+1+y)*phase (t:Tor) + y) * layer H y (t:Tor)) t := by
  let z := phase (t:Tor)
  let d := distSq z
  have hd : d ≠ 0 := (pow_ne_zero 2
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm (phase_neq ht)))))
  obtain ⟨u,hu,he⟩ := distSq_deriv t
  have h := (((phase_deriv t).sub_const 1).pow (H+1)).mul
    (hu.rpow_const (p:=y) (Or.inl hd)).ofReal_comp
  have eq : (((H+1:ℕ):ℂ) * (z-1)^H * (ω*z)) * ((d^y:ℝ):ℂ) +
      (z-1)^(H+1) * ((u*y*d^(y-1):ℝ):ℂ) =
      ω * (((H:ℂ)+1+y)*z + y) * ((z-1)^H * ((d^y:ℝ):ℂ)) := by
    change (z-1)*(u:ℂ) = ω*(z+1)*d at he
    rw [Real.rpow_sub_one hd]
    push_cast
    rw [pow_succ]
    have hd' : (d:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
    field_simp
    linear_combination (z-1)^H*(y:ℂ)*((d^y:ℝ):ℂ)*he
  exact eq ▸ h

#print axioms layer_deriv
end Trinomial.LogMultiplier
