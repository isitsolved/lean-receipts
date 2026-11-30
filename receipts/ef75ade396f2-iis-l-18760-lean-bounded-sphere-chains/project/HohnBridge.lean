import HohnAnnihilate
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace HohnChains
open Finset Filter Topology

def liftRow (a : FrameSpace) : Fin 4 → ℝ := fun k => a k

private theorem cast_span {I : Type*} [Fintype I] {f : I → FrameSpace} {v : FrameSpace}
    (h : v∈Submodule.span ℚ (Set.range f)) :
    liftRow v ∈ Submodule.span ℝ (Set.range fun i => liftRow (f i)) := by
  classical
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp h
  apply (Submodule.mem_span_range_iff_exists_fun ℝ).mpr
  refine ⟨fun i => (c i:ℝ),?_⟩
  ext k
  have hh := congrFun hc k
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hh ⊢
  simp only [liftRow]
  exact_mod_cast hh

/-- A real row in every scalar-extended selector span annihilates exactly the
rational tests supplied by the rational common span. A rational linear map
from the reals detects any nonzero real test value. -/
theorem real_common_span_annihilates {I : Type*} [Fintype I] (A : I → Fin 4 → FrameSpace)
    (z : Fin 4 → ℝ) (x : FrameSpace)
    (ann : ∀v∈commonSelectorSpan A, (∑ k, v k*x k) = 0)
    (mem : ∀s : I → Fin 4, z∈Submodule.span ℝ (Set.range fun i => liftRow (A i (s i)))) :
    (∑ k, (x k:ℝ)*z k)=0 := by
  classical
  apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
  intro φ
  have mul (q : ℚ) (a : ℝ) : φ ((q:ℝ)*a) = q*φ a := by
    simpa [Rat.smul_def] using φ.map_smul q a
  have member : (fun k => φ (z k)) ∈ commonSelectorSpan A := by
    apply (Submodule.mem_iInf _).mpr
    intro s
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (mem s)
    apply (Submodule.mem_span_range_iff_exists_fun ℚ).mpr
    refine ⟨fun i => φ (c i),?_⟩
    ext k
    have ev := congrFun hc k
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,liftRow] at ev ⊢
    rw [←ev,map_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_comm (c i),mul,mul_comm]
  have v := ann _ member
  rw [map_sum]
  simp only [mul]
  simpa only [mul_comm] using v

private theorem tendsto_choose {g : ℕ → Fin 4 → Fin 4 → ℝ} {z : Fin 4 → ℝ}
    (h : ∀ i k, Tendsto (fun n => g n i k) atTop (𝓝 (z k))) (j : ℕ → Fin 4) :
    Tendsto (fun n => g n (j n)) atTop (𝓝 z) := by
  apply tendsto_pi_nhds.mpr
  intro k
  rw [Filter.tendsto_def]
  intro S hS
  have hh : ∀ i, ∀ᶠ n in atTop, g n i k ∈ S := fun i => (h i k) hS
  filter_upwards [Filter.eventually_all.mpr hh] with n hn
  exact hn (j n)

/-- Every common real projective limit is orthogonal to a seed annihilating
the common rational span of one witnessing finite prefix. -/
theorem projective_limit_annihilates (F : ℕ → Fin 4 → FrameSpace) (N : ℕ)
    (hit : ∀s : Fin N → Fin 4, ∃ U : Submodule ℚ FrameSpace,
      U ≤ Submodule.span ℚ (Set.range fun i : Fin N => F i (s i)) ∧ ∀ j, ∃ t, F j t ∈ U)
    (ns : ℕ → ℕ) (scale : ℕ → Fin 4 → ℝ) (z : Fin 4 → ℝ) (x : FrameSpace)
    (conv : ∀ i k, Tendsto (fun n => scale n i*(F (ns n) i k:ℝ)) atTop (𝓝 (z k)))
    (ann : ∀v∈commonSelectorSpan (fun i : Fin N => F i), (∑ k, v k*x k) = 0) :
    (∑ k, (x k:ℝ)*z k)=0 := by
  classical
  apply real_common_span_annihilates (fun i : Fin N => F i) z x ann
  intro s
  obtain ⟨U,hU,hits⟩ := hit s
  choose c hc using hits
  let P := Submodule.span ℝ (Set.range fun i : Fin N => liftRow (F i (s i)))
  let g (n : ℕ) (i : Fin 4) := (scale n i) • liftRow (F (ns n) i)
  have lim : Tendsto (fun n => g n (c (ns n))) atTop (𝓝 z) :=
    tendsto_choose (g:=g) (fun i k => by simpa [g,liftRow] using conv i k) _
  apply P.closed_of_finiteDimensional.mem_of_tendsto lim
  exact Eventually.of_forall fun n => P.smul_mem (scale n _) (cast_span (hU (hc (ns n))))

#print axioms projective_limit_annihilates
end HohnChains
