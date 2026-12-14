import NoCircle
import Mathlib.NumberTheory.MahlerMeasure

/-! §2. Northcott's theorem for the integral factor that is a unit at one.
A recurring factor fixes the radius by its constant term. Away from
the critical circle a single root determines the exponent uniquely. -/
noncomputable section
open Polynomial Filter Real
open scoped NNReal Topology
namespace Trinomial.FiniteApplication
variable {p N k p' N' k' : ℕ} {s s' : ℤ} {A : ℤ[X]} {R : ℝ}

lemma radius_lt_two (hr : (p,s,N,k) ∈ remaining) (hR : 1 < R)
    (he : R^N = (p:ℝ)^k) : R < 2 := by
  have hn : 0 < N := hr.2.2.1
  apply (pow_lt_pow_iff_left₀ (by linarith : 0 ≤ R) (by norm_num) hn.ne').mp
  rw [he]
  exact_mod_cast (height_bounds hr).2

lemma mahler_at_zero (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A) :
    (cpoly A).mahlerMeasure = ((A.eval 0).natAbs:ℝ) := by
  have hm : (cpoly A).Monic := ha.monic.map _
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots,hm.leadingCoeff,norm_one,one_mul,
    prod_norm A ha.monic]
  congr 1
  apply Multiset.map_congr rfl
  intro z hz
  rw [max_eq_right (open_annulus hr (side_eq ha hz)).1.le]
  simp

lemma mahler_bound (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A)
    (hu : (A.eval 1).natAbs = 1) {B : ℕ} (hb : A.natDegree ≤ B) :
    (cpoly A).mahlerMeasure ≤ ((2:ℝ≥0)^B:ℝ≥0) := by
  obtain ⟨R,hR,he⟩ := scale_exists hr
  have h0 : 0 < R := by linarith
  rw [mahler_at_zero hr ha,radius_constant hr ha hu h0 he]
  push_cast
  exact (pow_le_pow_left₀ h0.le (radius_lt_two hr hR he).le _).trans
    (pow_le_pow_right₀ (by norm_num) hb)

lemma unique_exponent (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A)
    (hu : (A.eval 1).natAbs = 1)
    (hr' : (p',s',N',k') ∈ remaining) (ha' : Side p' s' N' k' A)
    : N = N' := by
  obtain ⟨R,hR,he⟩ := scale_exists hr
  obtain ⟨T,hT,ht⟩ := scale_exists hr'
  have h0 : 0 < R := by linarith
  have h1 : 0 < T := by linarith
  have heq : R = T := (pow_left_inj₀ h0.le h1.le ha.pos.ne').mp
    ((radius_constant hr ha hu h0 he).symm.trans (radius_constant hr' ha' hu h1 ht))
  subst T
  obtain ⟨z,hz,_⟩ := nearby ha 1 hu
  have hz0 : 0 < ‖z‖ := lt_trans zero_lt_one (open_annulus hr (side_eq ha hz)).1
  have hnorm := norm_eq hr.2.1 (side_eq ha hz)
  have hnorm' := norm_eq hr'.2.1 (side_eq ha' hz)
  have hne : ‖z-1‖ ≠ 0 := by
    intro h
    rw [h,mul_zero,← he] at hnorm
    exact (pow_pos h0 N).ne hnorm
  apply pow_right_injective₀ (div_pos hz0 h0)
    (fun h => no_circle hr ha hR he hz ((div_eq_one_iff_eq h0.ne').mp h))
  apply mul_right_cancel₀ hne
  dsimp only
  rw [div_pow,div_pow,div_mul_eq_mul_div,div_mul_eq_mul_div,hnorm,hnorm',← he,← ht,
    div_self (pow_pos h0 N).ne',div_self (pow_pos h0 N').ne']

lemma growth_ratio :
    Tendsto (fun x : ℝ => (6 + log 2 + log x)/√x) atTop (𝓝 0) := by
  have ht := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).tendsto_div_nhds_zero
  simpa only [add_div,sqrt_eq_rpow,zero_add] using
    (tendsto_sqrt_atTop.const_div_atTop (6+log 2)).add ht


def allowedDegrees (A : ℤ[X]) : Set ℕ :=
  {N | ∃ (p : ℕ) (s : ℤ) (k : ℕ), (p,s,N,k) ∈ remaining ∧
        Side p s N k A ∧ (A.eval 1).natAbs = 1}

section
theorem allowedDegrees_subsingleton (A : ℤ[X]) : (allowedDegrees A).Subsingleton := by
  rintro N ⟨p,s,k,hr,ha,hu⟩ N' ⟨p',s',k',hr',ha',_⟩
  exact unique_exponent hr ha hu hr' ha'

/-- For bounded factor degree, the trinomial exponent is bounded uniformly
over all primes, both signs, and all prime-power exponents. -/
theorem bounded_exponents (B : ℕ) :
    ∃ M : ℕ, ∀ {p N k : ℕ} {s : ℤ} {A : ℤ[X]}, (p,s,N,k) ∈ remaining →
      Side p s N k A → (A.eval 1).natAbs = 1 → A.natDegree ≤ B → N ≤ M := by
  have h := (finite_mahlerMeasure_le B (2^B)).biUnion (t:=allowedDegrees)
    (fun A _ => (allowedDegrees_subsingleton A).finite)
  obtain ⟨M,hM⟩ := h.bddAbove
  refine ⟨M,?_⟩
  intro p N k s A hr ha hu hb
  exact hM (Set.mem_iUnion₂.mpr ⟨A,⟨hb,mahler_bound hr ha hu hb⟩,p,s,k,hr,ha,hu⟩)

variable {ι : Type*} {l : Filter ι}
    {P D K : ι → ℕ} {S : ι → ℤ} {F : ι → ℤ[X]} {T : ι → ℝ}

theorem degree_escape (hr : ∀ i, (P i,S i,D i,K i) ∈ remaining)
    (ha : ∀ i, Side (P i) (S i) (D i) (K i) (F i))
    (hu : ∀ i, ((F i).eval 1).natAbs = 1) (ht : Tendsto D l atTop) :
    Tendsto (fun i => (F i).natDegree) l atTop := by
  apply tendsto_atTop.mpr
  intro b
  obtain ⟨M,hM⟩ := bounded_exponents b
  filter_upwards [ht.eventually (eventually_gt_atTop M)] with i hi
  exact (lt_of_not_ge (fun h => hi.not_ge (hM (hr i) (ha i) (hu i) h))).le

theorem log_radius_tendsto (hr : ∀ i, (P i,S i,D i,K i) ∈ remaining)
    (ht : Tendsto D l atTop)
    (hR : ∀ i, 1 < T i) (he : ∀ i, T i^D i = (P i:ℝ)^K i) :
    Tendsto (fun i => log (T i)) l (𝓝 0) := by
  choose F ha hu using fun i => unit_at_one (hr i)
  have hdeg : Tendsto (fun i => ((F i).natDegree : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp (degree_escape hr ha hu ht)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (growth_ratio.comp hdeg) (fun i => log_nonneg (hR i).le) ?_
  intro i
  have hp : 0 < ((F i).natDegree:ℝ) := by exact_mod_cast (ha i).pos
  have h := radius_energy (hr i) (ha i) (hu i) (hR i) (he i)
  rw [log_mul (by norm_num) hp.ne',← add_assoc,mul_comm] at h
  exact (le_div_iff₀ (sqrt_pos.mpr hp)).mpr h


/-- The slope in the local analysis tends to zero even if the prime varies. -/
theorem slope_tendsto (hr : ∀ i, (P i,S i,D i,K i) ∈ remaining)
    (ht : Tendsto D l atTop) :
    Tendsto (fun i => (K i:ℝ)/(D i:ℝ)) l (𝓝 0) := by
  choose T hR he using fun i => scale_exists (hr i)
  have hl := (log_radius_tendsto hr ht hR he).div_const (log 2)
  rw [zero_div] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    (fun i => by positivity) ?_
  intro i
  have hn : 0 < D i := (hr i).2.2.1
  have hp : 2 ≤ P i := (show (P i).Prime from (hr i).1).two_le
  have heq := congrArg log (he i)
  rw [log_pow,log_pow,mul_comm _ (log (T i))] at heq
  rw [div_le_div_iff₀ (by exact_mod_cast hn : (0:ℝ) < D i)
    (log_pos (by norm_num : (1:ℝ) < 2)),heq]
  exact mul_le_mul_of_nonneg_left (log_le_log (by norm_num) (by exact_mod_cast hp))
    (by positivity)

theorem eventually_window (hr : ∀ i, (P i,S i,D i,K i) ∈ remaining)
    (ht : Tendsto D l atTop) (J : ℕ) : ∀ᶠ i in l, K i * J < D i := by
  have h := (slope_tendsto hr ht).eventually_lt_const
    (by positivity : (0:ℝ) < 1 / ((J:ℝ) + 1))
  filter_upwards [h] with i hi
  have hn : 0 < D i := (hr i).2.2.1
  rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul] at hi
  have hh : K i * (J+1) < D i := by exact_mod_cast hi
  rw [Nat.mul_succ] at hh
  omega

theorem reduced_degree_tendsto (hr : ∀ i, (P i,S i,D i,K i) ∈ remaining)
    (ht : Tendsto D l atTop) :
    Tendsto (fun i => D i / Nat.gcd (D i) (K i)) l atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_window hr ht b] with i hi
  have hk : 0 < K i := (hr i).2.2.2.1
  have hg := Nat.le_of_dvd hk (Nat.gcd_dvd_right (D i) (K i))
  exact (Nat.le_div_iff_mul_le (Nat.gcd_pos_of_pos_right _ hk)).mpr (by
    rw [mul_comm]
    exact (Nat.mul_le_mul_right b hg).trans hi.le)

/-- The trace lemma on the entire sequence without an extra nondivisibility
hypothesis. This conclusion applies uniformly to all unit-at-one factors. -/
theorem eventually_trace_nonzero (hr : ∀ i, (P i,S i,D i,K i) ∈ remaining)
    (ht : Tendsto D l atTop) :
    ∀ᶠ i in l, ∀ A : ℤ[X], Side (P i) (S i) (D i) (K i) A →
      (A.eval 1).natAbs = 1 → powerTrace (cpoly A).roots 1 ≠ 0 := by
  filter_upwards [eventually_window hr ht 2] with i hi
  intro A ha hu
  apply trace_nonzero (hr i) ha hu
  rw [mul_comm]
  exact fun h => hi.not_ge (Nat.le_of_dvd (Nat.mul_pos (hr i).2.2.2.1 (by decide)) h)

theorem eventually_reciprocal_integer (hr : ∀ i, (P i,S i,D i,K i) ∈ remaining)
    (ht : Tendsto D l atTop) (J : ℕ) :
    ∀ᶠ i in l, ∀ A : ℤ[X], Side (P i) (S i) (D i) (K i) A →
      ∀ n ≤ J, ∃ a : ℤ, inverseTrace (cpoly A).roots n = (a:ℂ) := by
  filter_upwards [eventually_window hr ht J] with i hi
  intro A ha n hn
  exact reciprocal_integer (hr i) ha ((Nat.mul_le_mul_left _ hn).trans_lt hi)

end

/-- An unconditional finiteness theorem for every fixed lower threshold
on k/N. No upper bound on the prime or either exponent is assumed. -/
theorem slope_cutoff (J : ℕ) :
    ∃ M : ℕ, ∀ p s N k, (p,s,N,k) ∈ remaining → N ≤ k*J → N ≤ M := by
  by_contra! h
  choose P S D K hr hb hg using h
  have ht : Tendsto D atTop atTop := tendsto_atTop.mpr fun b =>
    (eventually_ge_atTop b).mono fun i hi => hi.trans (hg i).le
  obtain ⟨i,hi⟩ := (eventually_window hr ht J).exists
  exact hi.not_ge (hb i)

theorem finite_slope (J : ℕ) :
    {x ∈ remaining | x.2.2.1 ≤ x.2.2.2 * J}.Finite := by
  obtain ⟨B,h⟩ := slope_cutoff J
  apply ((Set.finite_Iic (2^B:ℕ)).prod
    ((Set.finite_Icc (-1:ℤ) 1).prod ((Set.finite_Iic B).prod (Set.finite_Iic B)))).subset
  rintro ⟨p,s,N,k⟩ ⟨hr,hj⟩
  obtain ⟨hk,hp⟩ := box hr
  have hs : s = 1 ∨ s = -1 := hr.2.1
  have hN := h _ _ _ _ hr hj
  exact ⟨hp.le.trans (Nat.pow_le_pow_right (by decide) hN),⟨by change -1 ≤ s; omega,by change s ≤ 1; omega⟩,hN,by
    change k ≤ B; omega⟩

lemma slope_of_reduced {J : ℕ} (hk : 0 < k) (he : N/Nat.gcd N k ≤ J) : N ≤ k*J := by
  have h := Nat.mul_le_mul (Nat.le_of_dvd hk (Nat.gcd_dvd_right N k)) he
  rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left N k)] at h

theorem finite_reduced (J : ℕ) :
    {x ∈ remaining | x.2.2.1 / Nat.gcd x.2.2.1 x.2.2.2 ≤ J}.Finite := by
  apply (finite_slope J).subset
  rintro ⟨p,s,N,k⟩ ⟨hr,he⟩
  exact ⟨hr,slope_of_reduced hr.2.2.2.1 he⟩

theorem finite_original_slope (J : ℕ) :
    {x ∈ counterexamples | x.2.1 ≤ x.2.2 * J}.Finite := by
  apply ((finite_slope J).image (fun x => (x.1,x.2.2.1/2,x.2.2.2/2))).subset
  rintro ⟨p,m,k⟩ ⟨hr,hj⟩
  refine ⟨(p,1,2*m,2*k),⟨((mem_iff p m k).mp hr).2,?_⟩,by simp⟩
  change 2*m ≤ 2*k*J
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ hj

theorem finite_original_reduced (J : ℕ) :
    {x ∈ counterexamples | x.2.1 / Nat.gcd x.2.1 x.2.2 ≤ J}.Finite := by
  apply (finite_original_slope J).subset
  rintro ⟨p,m,k⟩ ⟨hr,he⟩
  exact ⟨hr,slope_of_reduced hr.2.2.2.1 he⟩

theorem finite_even_slope (J : ℕ) :
    {x ∈ evenCounterexamples | x.2.2.1 ≤ x.2.2.2 * J}.Finite := by
  obtain ⟨B,hB⟩ := slope_cutoff J
  have h := Set.finite_Iic B
  apply ((Set.finite_Iic (2^B : ℕ)).prod (h.prod (h.prod h))).subset
  rintro ⟨p,d,m,k⟩ ⟨hr,hj⟩
  have hd : 0 < d := hr.2.2.1
  have hm : 0 < m := hr.2.2.2.1
  have htri := ((mem_iff _ _ _).mp (scaled_bad hr)).2
  have hdm := hB _ _ _ _ htri (by
    rw [mul_assoc,mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hj))
  obtain ⟨hdk,hp⟩ := box htri
  have hdm' : d*m ≤ B := by omega
  have hdk' : d*k ≤ B := by omega
  exact ⟨hp.le.trans (Nat.pow_le_pow_right (by decide) hdm),
    (Nat.le_mul_of_pos_right d hm).trans hdm',(Nat.le_mul_of_pos_left m hd).trans hdm',
    (Nat.le_mul_of_pos_left k hd).trans hdk'⟩

#print axioms bounded_exponents
#print axioms log_radius_tendsto
#print axioms slope_tendsto
#print axioms reduced_degree_tendsto
#print axioms eventually_trace_nonzero
#print axioms eventually_reciprocal_integer
#print axioms finite_slope
#print axioms finite_reduced
#print axioms finite_original_reduced
#print axioms finite_even_slope
end Trinomial.FiniteApplication
