import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

open Filter
open scoped Topology

namespace HarmonicGroups

/-- Endpoints of successive minimal blocks reaching the positive threshold.
The harmonic numbers are increasing, so testing the immediately preceding
endpoint is equivalent to testing every earlier candidate endpoint. -/
structure IsGreedy (R : ℝ) (s : ℕ → ℕ) : Prop where
  start : s 0 = 0
  strict : StrictMono s
  reached : ∀ n, R ≤ (harmonic (s (n+1)) : ℝ) - harmonic (s n)
  before : ∀ n, (harmonic (s (n+1)-1) : ℝ) - harmonic (s n) < R

private theorem harmonic_real_mono : Monotone (fun t : ℕ => (harmonic t : ℝ)) := by
  apply monotone_nat_of_le_succ
  intro n
  simp [harmonic_succ, Rat.cast_add, Rat.cast_inv]
  positivity

private theorem harmonic_unbounded (r : ℝ) (a : ℕ) :
    ∃ t : ℕ, r ≤ (harmonic t : ℝ) - harmonic a := by
  have ht : Tendsto (fun n : ℕ => Real.log (↑(n+1) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  obtain ⟨t, bound⟩ := (ht.eventually_ge_atTop (r+(harmonic a : ℝ))).exists
  refine ⟨t, ?_⟩
  linarith [log_add_one_le_harmonic t]

noncomputable def next (r : ℝ) (a : ℕ) : ℕ := by
  classical
  exact Nat.find (harmonic_unbounded r a)

private theorem next_reached (r : ℝ) (a : ℕ) : r ≤ (harmonic (next r a) : ℝ) - harmonic a := by
  classical
  exact Nat.find_spec (harmonic_unbounded r a)

private theorem next_le {r : ℝ} {a t : ℕ}
    (h : r ≤ (harmonic t : ℝ) - harmonic a) : next r a ≤ t := by
  classical
  exact Nat.find_min' (harmonic_unbounded r a) h

private theorem lt_next {r : ℝ} (hr : 0 < r) (a : ℕ) : a < next r a := by
  by_contra! h
  have := harmonic_real_mono h
  linarith [next_reached r a]

noncomputable def greedy (r : ℝ) (_hr : 0 < r) : ℕ → ℕ
  | 0 => 0
  | n+1 => next r (greedy r _hr n)

theorem greedy_spec (r : ℝ) (hr : 0 < r) : IsGreedy r (greedy r hr) where
  start := rfl
  strict := strictMono_nat_of_lt_succ (fun n => lt_next hr (greedy r hr n))
  reached n := next_reached _ _
  before n := by
    let a := greedy r hr n
    change (harmonic (next r a - 1) : ℝ) - harmonic a < r
    by_contra! h
    have hle := next_le h
    have hlt := lt_next hr a
    omega

theorem greedy_unique {r : ℝ} {hr : 0 < r} {s : ℕ → ℕ} (hs : IsGreedy r s) :
    s = greedy r hr := by
  funext n
  induction n with
  | zero => exact hs.start
  | succ n ih =>
    change s (n+1) = next r (greedy r hr n)
    rw [← ih]
    apply le_antisymm
    · by_contra! h
      have hle : next r (s n) ≤ s (n+1) - 1 := by omega
      have sm := harmonic_real_mono hle
      linarith [next_reached r (s n), hs.before n]
    · exact next_le (hs.reached n)

/-- Conjecture 1 of OEIS A245800. The ratio is that of the block lengths. -/
theorem ratio_tendsto {R : ℝ} (hR : 0 < R) {s : ℕ → ℕ} (hs : IsGreedy R s) :
    Tendsto (fun n => ((s (n+2) - s (n+1) : ℕ) : ℝ) / ((s (n+1) - s n : ℕ) : ℝ))
      atTop (𝓝 (Real.exp R)) := by
  let h (n : ℕ) : ℝ := harmonic (s n)
  let l (n : ℕ) := Real.log (s n)
  have s_top : Tendsto s atTop atTop := hs.strict.tendsto_atTop
  have s1_top : Tendsto (fun n => s (n+1)) atTop atTop :=
    s_top.comp (tendsto_add_atTop_nat 1)
  have inv0 : Tendsto (fun n => (s (n+1) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp s1_top)
  have hs1 (n : ℕ) : 0 < s (n+1) := by
    have := hs.strict (show 0 < n+1 by omega)
    omega
  have hstep (n : ℕ) : h (n+1) = (harmonic (s (n+1) - 1) : ℝ) + (s (n+1) : ℝ)⁻¹ := by
    unfold h
    obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero (hs1 n).ne'
    rw [ht]
    simp [harmonic_succ]
  have hdiff : Tendsto (fun n => h (n+1) - h n) atTop (𝓝 R) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun n => R + (s (n+1) : ℝ)⁻¹) atTop (𝓝 R) by
        simpa using tendsto_const_nhds.add inv0)
      (Eventually.of_forall hs.reached)
    apply Eventually.of_forall
    intro n
    have := hs.before n
    change (harmonic (s (n+1) - 1) : ℝ) - h n < R at this
    linarith [hstep n]
  have e0 : Tendsto (fun n => h n - l n) atTop (𝓝 Real.eulerMascheroniConstant) :=
    Real.tendsto_harmonic_sub_log.comp s_top
  have e1 : Tendsto (fun n => h (n+1) - l (n+1)) atTop (𝓝 Real.eulerMascheroniConstant) :=
    Real.tendsto_harmonic_sub_log.comp s1_top
  have ld : Tendsto (fun n => l (n+1) - l n) atTop (𝓝 R) := by
    convert hdiff.sub (e1.sub e0) using 2 <;> ring
  let q (n : ℕ) : ℝ := (s (n+1) : ℝ) / s n
  have qr : Tendsto q atTop (𝓝 (Real.exp R)) := by
    apply (Real.continuous_exp.continuousAt.tendsto.comp ld).congr'
    filter_upwards [s_top.eventually_ge_atTop 1] with n hn
    dsimp [l,q]
    rw [Real.exp_sub, Real.exp_log (by exact_mod_cast hs1 n), Real.exp_log (by exact_mod_cast hn)]
  have q1 : Tendsto (fun n => q (n+1)) atTop (𝓝 (Real.exp R)) := qr.comp (tendsto_add_atTop_nat 1)
  have pos : 0 < Real.exp R - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hR)
  have lim := (qr.mul (q1.sub (tendsto_const_nhds (x := (1:ℝ))))).div
    (qr.sub (tendsto_const_nhds (x := (1:ℝ)))) pos.ne'
  rw [mul_div_cancel_right₀ _ pos.ne'] at lim
  apply lim.congr'
  filter_upwards [s_top.eventually_ge_atTop 1] with n hn
  change (q n * (q (n+1) - 1) / (q n - 1)) = _
  rw [Nat.cast_sub (hs.strict.monotone (by omega : n+1 ≤ n+2)),
    Nat.cast_sub (hs.strict.monotone (by omega : n ≤ n+1))]
  dsimp [q]
  have ha : (s n : ℝ) ≠ 0 := by exact_mod_cast (show s n ≠ 0 by omega)
  have hb : (s (n+1) : ℝ) ≠ 0 := by exact_mod_cast (hs1 n).ne'
  have hba : (s (n+1) : ℝ) ≠ s n := by exact_mod_cast (hs.strict (Nat.lt_succ_self n)).ne'
  field_simp [ha,hb,sub_ne_zero.mpr hba]

#print axioms ratio_tendsto
end HarmonicGroups
