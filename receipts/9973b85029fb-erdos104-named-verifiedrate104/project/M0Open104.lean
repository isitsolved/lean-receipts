import M0Germ104
import ImplicitBranch104
import Mathlib.Algebra.MvPolynomial.Cardinal
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# M0: density in each open box and the analytic vertical derivative
Private draft. The implicit-function theorem is the recovered branch lemma.
-/

open Filter Polynomial
open scoped Topology ContDiff

noncomputable section
namespace Erdos104M0.RealLift

variable {ι : Type} [Fintype ι]

theorem rational_dense :
    Dense {t : ι → ℝ | AlgebraicIndependent ℚ t} := by
  let : Countable (Params ι) := Cardinal.mk_le_aleph0_iff.mp
    (MvPolynomial.cardinalMk_le_max.trans
      (sup_le (sup_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  let N := {p : Params ι // p ≠ 0}
  let q : N → MvPolynomial ι ℝ := fun p => p.1.map (algebraMap ℚ ℝ)
  let U : N → Set (ι → ℝ) := fun p => {t | MvPolynomial.eval t (q p) ≠ 0}
  have ho (p : N) : IsOpen (U p) :=
    isOpen_ne_fun (MvPolynomial.continuous_eval (q p)) continuous_const
  have hd (p : N) : Dense (U p) := by
    apply dense_iff_inter_open.mpr
    rintro S hS ⟨x, hx⟩
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hS x hx
    rw [ball_pi x hr] at hsub
    by_contra hn
    have zero : q p = 0 := by
      refine MvPolynomial.funext_set (fun i => Metric.ball (x i) r)
        (fun i => infinite_of_mem_nhds (x i) (Metric.ball_mem_nhds _ hr)) ?_
      intro y hy
      rw [map_zero]
      by_contra hy'
      exact hn ⟨y, hsub hy, hy'⟩
    apply p.2
    apply MvPolynomial.map_injective (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective
    rw [map_zero]
    exact zero
  refine (dense_iInter_of_isOpen ho hd).mono ?_
  intro t ht
  refine algebraicIndependent_iff.mpr ?_
  intro p hp
  by_contra hne
  have hq : MvPolynomial.eval t (p.map (algebraMap ℚ ℝ)) ≠ 0 :=
    Set.mem_iInter.mp ht ⟨p, hne⟩
  apply hq
  rw [MvPolynomial.eval_map]
  exact hp

theorem analytic_value (p : Params ι) (t : ι → ℝ) :
    AnalyticAt ℝ (fun x => value x p) t := by
  exact AnalyticAt.aeval_mvPolynomial (f := fun x : ι → ℝ => x)
    (fun i => (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).analyticAt t) p

theorem analytic_run (p : (Params ι)[X]) (z : Box ι) : AnalyticAt ℝ (run p) z := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      change AnalyticAt ℝ (fun v : Box ι => (p + q).eval₂ (value v.1) v.2) z
      simp only [Polynomial.eval₂_add]
      exact hp.add hq
  | monomial n a =>
      change AnalyticAt ℝ (fun v : Box ι =>
        (Polynomial.monomial n a).eval₂ (value v.1) v.2) z
      simp only [Polynomial.eval₂_monomial]
      exact ((analytic_value a z.1).comp
        ((ContinuousLinearMap.fst ℝ (ι → ℝ) ℝ).analyticAt z)).mul
          (((ContinuousLinearMap.snd ℝ (ι → ℝ) ℝ).analyticAt z).pow n)

/-- The formal derivative test pulled from the germ really is the analytic
simple-root test for the same function of all the real parameters. -/
theorem vertical (p : (Params ι)[X]) (z : Box ι) :
    (fderiv ℝ (run p) z ∘L ContinuousLinearMap.inr ℝ (ι → ℝ) ℝ) 1 =
      run p.derivative z := by
  let line : ℝ → Box ι := fun y => (z.1, y)
  have hl : HasDerivAt line (0, (1 : ℝ)) z.2 :=
    (hasDerivAt_const (x := z.2) (c := z.1)).prodMk (hasDerivAt_id' z.2)
  have h₁ : HasDerivAt (run p ∘ line) (fderiv ℝ (run p) z (0, 1)) z.2 :=
    (analytic_run p z).differentiableAt.hasFDerivAt.comp_hasDerivAt
      (f := line) z.2 hl
  have h₂ : HasDerivAt (run p ∘ line) (run p.derivative z) z.2 := by
    simpa only [Function.comp_def, line, run, Polynomial.eval₂_eq_eval_map,
      Polynomial.derivative_map] using (p.map (value z.1)).hasDerivAt z.2
  exact h₁.unique h₂

/-- Here s is empty: identities will all follow from density of embeddings.
The output is a simple-root branch, including real analyticity at the base. -/
theorem real_root (P : (Params ι)[X]) (z : Box ι) (h : run P z = 0)
    (hs : run P.derivative z ≠ 0) :
    ∃ ψ : (ι → ℝ) → ℝ, ψ z.1 = z.2 ∧ AnalyticAt ℝ ψ z.1 ∧
      ∀ᶠ t in 𝓝 z.1, run P (t, ψ t) = 0 := by
  have ha : ContDiffAt ℝ ω (run P) z := (analytic_run P z).contDiffAt
  have hu : (fderiv ℝ (run P) z ∘L ContinuousLinearMap.inr ℝ (ι → ℝ) ℝ) 1 ≠ 0 :=
    (vertical P z).trans_ne hs
  obtain ⟨ψ, hψ, hω, he, _⟩ := Erdos104M0.branch (run P) z ha (by simp) h hu
    (∅ : Finset Unit) (fun _ _ => 0) (fun _ _ => 1) (fun _ _ => 0)
    (by simp) (by simp)
  exact ⟨ψ, hψ, hω.analyticAt, he⟩

end Erdos104M0.RealLift
