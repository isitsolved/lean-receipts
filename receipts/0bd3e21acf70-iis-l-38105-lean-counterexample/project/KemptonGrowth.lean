import KemptonTrees

namespace Kempton
open MeasureTheory Filter
open scoped Topology

def after (j : ℕ) := 2 * block j + 2
def beforeNext (j : ℕ) := 2 * block (j+1) + 1

private def child (j : ℕ) (u : Fin (block j) → Bool) :
    Ball bursts zeroSeq (after j) :=
  ⟨[code (block j) u], ⟨⟨⟨rfl,j,u,rfl⟩,trivial⟩,by simp [weight,code,after]⟩⟩

private theorem child_injective (j : ℕ) : Function.Injective (child j) := by
  intro u v he
  have e : code (block j) u = code (block j) v := by
    have := congrArg Subtype.val he
    simpa [child] using this
  funext ⟨i,hi⟩
  let k := block j
  have h := congrArg (fun w => prepend w zeroSeq (k+1+i)) e
  have hk : i < k := hi
  simpa [prepend, code, ←show k = block j from rfl, show k+1+i < 2*k+1 by omega,
    show ¬k+1+i < k by omega, show k+1+i ≠ k by omega] using h

theorem highCount (j : ℕ) : 2 ^ block j ≤ Nat.card (Ball bursts zeroSeq (after j)) := by
  simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective _ (child_injective j)

theorem lowCount (j : ℕ) :
    Nat.card (Ball bursts zeroSeq (beforeNext j)) ≤ 2 ^ (2 * block j + 2) := by
  let m := 2 * block j + 1
  have hb : ∀ w ∈ bursts zeroSeq, w.1 < beforeNext j → w.1 ≤ m := by
    rintro _ ⟨_,i,u,rfl⟩ hw
    change 2*block i+1 < 2*block (j+1)+1 at hw
    have hi : i ≤ j := by
      by_contra! h
      have : block (j+1) ≤ block i := block_mono.monotone h
      omega
    have : block i ≤ block j := block_mono.monotone hi
    change 2*block i+1 ≤ 2*block j+1
    omega
  have h := Nat.card_le_card_of_injective _ (compress_injective hb)
  simp only [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin] at h
  apply h.trans
  change 2^m + 1 ≤ 2^(m+1)
  rw [pow_succ 2 m]
  have : 0 < 2^m := by positivity
  omega

theorem highGrowth (j : ℕ) : Real.log 2 / 4 ≤ growth bursts zeroSeq (after j) := by
  have h : (2:ℝ)^block j ≤ (Nat.card (Ball bursts zeroSeq (after j)) : ℝ) := by
    exact_mod_cast highCount j
  have hlog := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at hlog
  have hk : 1 ≤ (block j : ℝ) := by exact_mod_cast block_pos j
  have hconst : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  unfold growth
  apply (le_div_iff₀ (by unfold after; positivity)).mpr
  simp only [after, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at *
  nlinarith [mul_nonneg (sub_nonneg.mpr hk) hconst]

theorem lowGrowth (j : ℕ) : growth bursts zeroSeq (beforeNext j) ≤ Real.log 2 / 8 := by
  have h : (Nat.card (Ball bursts zeroSeq (beforeNext j)) : ℝ) ≤ (2:ℝ)^(2*block j+2) := by
    exact_mod_cast lowCount j
  have hc : 0 < Nat.card (Ball bursts zeroSeq (beforeNext j)) := by
    have hn : 0 < beforeNext j := by unfold beforeNext; omega
    letI : Nonempty (Ball bursts zeroSeq (beforeNext j)) := ⟨⟨[],trivial,hn⟩⟩
    exact Nat.card_pos
  have hlog := Real.log_le_log (by exact_mod_cast hc) h
  rw [Real.log_pow] at hlog
  have hk : 1 ≤ (block j : ℝ) := by exact_mod_cast block_pos j
  have hconst : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hnext : block (j+1) = 16 * block j := by simp [block,pow_succ,Nat.mul_comm]
  unfold growth
  apply (div_le_iff₀ (by unfold beforeNext; positivity)).mpr
  simp only [beforeNext, hnext, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at *
  nlinarith [mul_nonneg (sub_nonneg.mpr hk) hconst]

theorem no_limit : ¬ ∃ L : ℝ, Tendsto (growth bursts zeroSeq) atTop (𝓝 L) := by
  rintro ⟨L,hL⟩
  have ht₁ : Tendsto after atTop atTop :=
    tendsto_atTop_mono (fun j => by
      have hj := Nat.lt_pow_self (n := j) (a := 16) (by decide)
      change j ≤ 2 * 16^j + 2; omega) tendsto_id
  have ht₂ : Tendsto beforeNext atTop atTop :=
    tendsto_atTop_mono (fun j => by
      have hj := Nat.lt_pow_self (n := j+1) (a := 16) (by decide)
      change j ≤ 2 * 16^(j+1) + 1; omega) tendsto_id
  have hhi := ge_of_tendsto (hL.comp ht₁) (.of_forall highGrowth)
  have hlo := le_of_tendsto (hL.comp ht₂) (.of_forall lowGrowth)
  have : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

/-- A continuous countable family of mutually disjoint binary cylinders, and a
shift-invariant probability measure under which almost-everywhere convergence fails. -/
theorem counterexample : ∃ (F : Family) (μ : Measure Seq), Admissible F ∧
    IsProbabilityMeasure μ ∧ MeasurePreserving shift μ μ ∧
    ¬ (∀ᵐ a ∂μ, ∃ L : ℝ, Tendsto (growth F a) atTop (𝓝 L)) := by
  refine ⟨bursts,Measure.dirac zeroSeq,admissible,inferInstance,?_,?_⟩
  · have hs : Measurable shift := measurable_pi_lambda _ fun i => measurable_pi_apply (i+1)
    exact ⟨hs, Measure.map_dirac hs zeroSeq⟩
  · simpa [Filter.Eventually, ae_dirac_eq] using no_limit

#print axioms counterexample
end Kempton
