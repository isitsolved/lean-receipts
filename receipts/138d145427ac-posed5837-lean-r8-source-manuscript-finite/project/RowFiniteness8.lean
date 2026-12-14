import RowFull8
import RowScales8
import RationalTail8Both

/-! Closing the contradiction. Only the §7 arithmetic inequality
is left as an input of this module. It is stated on actual pairs,
with no local extensions, valuations, labels or trace assumptions. -/
noncomputable section
open Polynomial Real Filter Trinomial.PeriodTwelve.RankEight Trinomial.RationalTail
namespace Trinomial.FiniteApplication

theorem window_bound :
    ∃ C : ℝ, ∀ z : TraceWindow, Ready z → log (Mlog z.N) ≤ C := by
  by_contra! h
  choose Z hZ hlog using (fun i : ℕ => h i)
  have hx (i : ℕ) : (i:ℝ) ≤ log (Mlog (Z i).N) := (hlog i).le
  have hdec := (ready_scales hZ hx).ct (Eventually.of_forall fun i => (hZ i).rank)
  have hb : 1 ≤ exp 1 := one_le_exp_iff.mpr (by norm_num)
  obtain ⟨i,hi,hm⟩ := ((hdec (exp 1) hb).and (eventually_ge_atTop 202)).exists
  have hM : 1 ≤ Mlog (Z i).N := by linarith [(hZ i).big]
  have h1 : 1 ≤ (Z i).H := by have := (Z i).hH;omega
  have hp := poly_at_H hM (hZ i).scale 202 ((show ((202:ℕ):ℝ) ≤ i by exact_mod_cast hm).trans (hx i))
  have hpp := hp.trans (pow_le_pow_right₀ hb (le_self_pow₀ h1 (by decide : (4:ℕ) ≠ 0)))
  have hc := mul_nonneg (Z i).hc.le (Z i).ht
  rw [abs_of_nonneg hc,mul_comm] at hi
  exact (hZ i).lower.not_ge ((mul_le_mul_of_nonneg_left hpp hc).trans hi)

theorem late_bound :
    ∃ d : ℕ, ∀ N : ℕ, d < N → Late N ∧ 100000000 ≤ Mlog N ∧
      ∀ z : TraceWindow, z.N = N → ¬Ready z := by
  obtain ⟨C,hC⟩ := window_bound
  let c := (1/(1920*exp 1))^2
  have hc : 0 < c := by unfold c;positivity
  let D := max (rankThreshold/c) C
  obtain ⟨d,hd⟩ := exists_nat_gt (exp (exp D))
  refine ⟨d,?_⟩
  intro N hn
  have hv : (d:ℝ) < N := by exact_mod_cast hn
  have hN : (0:ℝ) < N := by linarith [Nat.cast_nonneg (α:=ℝ) d]
  have hm : exp D < Mlog N :=
    (lt_log_iff_exp_lt (by positivity : (0:ℝ) < 2*N)).mpr (by linarith)
  have hp : 0 < Mlog N := (exp_pos _).trans hm
  have hx : D < log (Mlog N) := (lt_log_iff_exp_lt hp).mpr hm
  have ht : Late N := by
    change rankThreshold < c*log (Mlog N)
    rw [mul_comm,← div_lt_iff₀ hc]
    exact lt_of_le_of_lt (le_max_left _ _) hx
  refine ⟨ht,big_of_log hp (log_threshold ht),?_⟩
  intro z hz h
  have hl := hC z h
  rw [hz] at hl
  exact hx.not_ge (hl.trans (le_max_right _ _))

/-- All nonexceptional reducible tuples above the cutoff would have
to violate §7 for every actual pair furnished by the local argument. -/
theorem eventually_below_seven :
    ∃ d : ℕ, ∀ p s N k, d < N → (p,s,N,k) ∈ remaining →
      2*k < N ∧ 100000000 ≤ Mlog N ∧ HasRows p s N k ∧
      ∀ A B L E H u v, ¬p ∣ L → RowPair p s N k A B L E H u v → ¬Seven p N H := by
  obtain ⟨a,ha⟩ := late_bound
  obtain ⟨b,hb⟩ := slope_cutoff 2
  refine ⟨max a b,?_⟩
  intro p s N k hn hr
  have hs : 2*k < N := by
    by_contra! h
    have := hb p s N k hr (by omega)
    omega
  obtain ⟨ht,hm,hw⟩ := ha N (by omega)
  refine ⟨hs,hm,rows_exist hr hs.le,?_⟩
  intro A B L E H u v hl f h7
  obtain ⟨W,δ,j,g⟩ := f.shorter hr hl
  obtain ⟨z,hz,h⟩ := g.ready hr h7 ht
  exact hw z hz h

def arithmetic_bound : Prop :=
  ∀ {p s N k}, (p,s,N,k) ∈ remaining → 2*k < N → 100000000 ≤ Mlog N →
    ∃ A B L E H u v, ¬p ∣ L ∧ RowPair p s N k A B L E H u v ∧ Seven p N H

theorem finite_of_seven (h : arithmetic_bound) : remaining.Finite := by
  obtain ⟨d,hd⟩ := eventually_below_seven
  apply degree_criterion.mpr
  refine ⟨d,?_⟩
  intro p s N k hr
  by_contra! hn
  obtain ⟨hs,hm,_,hx⟩ := hd p s N k hn hr
  obtain ⟨A,B,L,E,H,u,v,hl,f,h7⟩ := h hr hs hm
  exact hx A B L E H u v hl f h7

#print axioms window_bound
#print axioms eventually_below_seven
#print axioms finite_of_seven
end Trinomial.FiniteApplication
