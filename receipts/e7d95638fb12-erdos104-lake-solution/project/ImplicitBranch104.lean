import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Tactic

open Filter
open scoped Topology ContDiff

namespace Erdos104M0

theorem invertible_real (l : ℝ →L[ℝ] ℝ) (h : l 1 ≠ 0) : l.IsInvertible := by
  let inv : ℝ →L[ℝ] ℝ := (l 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have id (x : ℝ) : l x = x * l 1 := by
    calc
      l x = l (x • (1 : ℝ)) := by simp
      _ = x*l 1 := l.map_smul x 1
  apply ContinuousLinearMap.IsInvertible.of_inverse (g:=inv)
  · apply ContinuousLinearMap.ext
    intro x
    change l ((l 1)⁻¹*x) = x
    rw [id ((l 1)⁻¹*x)]
    field_simp
  · apply ContinuousLinearMap.ext
    intro x
    change (l 1)⁻¹ * l x = x
    rw [id x]
    field_simp

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A single regular scalar equation gives a branch through the specified
sample. Every identity reduced to that equation after clearing denominators
holds on that same branch, rather than on independently chosen branches. -/
theorem branch {n : ℕ∞ω} (P : E × ℝ → ℝ) (u : E × ℝ)
    (hp : ContDiffAt ℝ n P u) (hn : n ≠ 0) (hbase : P u = 0)
    (hu : (fderiv ℝ P u ∘L ContinuousLinearMap.inr ℝ E ℝ) 1 ≠ 0)
    (s : Finset I) (eq den quot : I → E × ℝ → ℝ)
    (hden : ∀ i ∈ s, ContinuousAt (den i) u ∧ den i u ≠ 0)
    (hid : ∀ i ∈ s, ∀ᶠ z in 𝓝 u, den i z * eq i z = quot i z * P z) :
    ∃ ψ : E → ℝ, ψ u.1 = u.2 ∧ ContDiffAt ℝ n ψ u.1 ∧
      (∀ᶠ x in 𝓝 u.1, P (x,ψ x) = 0) ∧
      (∀ᶠ x in 𝓝 u.1, ∀ i ∈ s, eq i (x,ψ x) = 0) := by
  have hInv := invertible_real _ hu
  let ψ := hp.implicitFunction hn hInv
  have hψ : ψ u.1 = u.2 := hp.implicitFunction_apply_self hn hInv
  have hs : ContDiffAt ℝ n ψ u.1 := hp.contDiffAt_implicitFunction hn hInv
  have hP : ∀ᶠ x in 𝓝 u.1, P (x,ψ x)=0 :=
    (hp.eventually_apply_implicitFunction hn hInv).mono (fun _ ex => ex.trans hbase)
  refine ⟨ψ,hψ,hs,hP,?_⟩
  have hTo : Tendsto (fun x => (x,ψ x)) (𝓝 u.1) (𝓝 u) := by
    have hh := (continuousAt_id.prodMk hs.continuousAt :
      ContinuousAt (fun x => (x,ψ x)) u.1).tendsto
    change Tendsto (fun x => (x,ψ x)) (𝓝 u.1) (𝓝 (u.1,ψ u.1)) at hh
    rwa [hψ, Prod.eta] at hh
  have hone : ∀ i ∈ s, ∀ᶠ x in 𝓝 u.1, eq i (x,ψ x) = 0 := by
    intro i hi
    have ht := hTo.eventually (hid i hi)
    have hda : ∀ᶠ z in 𝓝 u, den i z ≠ 0 := (hden i hi).1.eventually_ne (hden i hi).2
    filter_upwards [ht,hP,hTo.eventually hda] with x he hx hd
    rw [hx,mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_left hd
  exact (Filter.eventually_all_finset s).2 hone

#print axioms branch
end Erdos104M0
