import Twice

noncomputable section
open Polynomial
namespace Trinomial.Large

private lemma norm_multiset_prod (s : Multiset ℂ) :
    ‖s.prod‖ = (s.map (fun z : ℂ => ‖z‖)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih => simp [ih]

private lemma one_lt_multiset_prod (s : Multiset ℝ) (hne : s ≠ 0)
    (h : ∀ x ∈ s, 1 < x) : 1 < s.prod := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hne
  | cons a t ih =>
    have ha : 1 < a := h a (Multiset.mem_cons_self a t)
    by_cases ht : t = 0
    · subst ht; simpa using ha
    · have ht_prod : 1 < t.prod := ih ht (fun x hx => h x (Multiset.mem_cons_of_mem hx))
      rw [Multiset.prod_cons]
      nlinarith

private lemma prime_dvd_of_mul_eq_pow {p k a b : ℕ} (hp : Nat.Prime p)
    (ha : 2 ≤ a) (hprod : a * b = p ^ k) : p ∣ a := by
  have hne1 : a ≠ 1 := by omega
  let q := a.minFac
  have hq_prime : Nat.Prime q := Nat.minFac_prime hne1
  have hq_dvd_a : q ∣ a := Nat.minFac_dvd a
  have hq_dvd_pk : q ∣ p ^ k := hprod ▸ dvd_mul_of_dvd_left hq_dvd_a b
  have hq_dvd_p : q ∣ p := hq_prime.dvd_of_dvd_pow hq_dvd_pk
  rcases hp.eq_one_or_self_of_dvd q hq_dvd_p with hq1 | hqp
  · exact absurd hq1 hq_prime.ne_one
  · rwa [← hqp]

/-- An expanding monic integer polynomial with prime-power constant term
and linear coefficient prime to that prime is irreducible over ℚ. -/
theorem irreducible_of_expanding_roots (FZ : ℤ[X]) (p k : ℕ)
    (hFZ_monic : FZ.Monic) (hFZ_deg : 1 ≤ FZ.natDegree)
    (hp : Nat.Prime p) (hconst : (FZ.eval 0).natAbs = p^k)
    (hder : ¬ (p:ℤ) ∣ FZ.derivative.eval 0)
    (hroots : ∀ z : ℂ, (FZ.map (Int.castRingHom ℂ)).eval z = 0 → 1 < ‖z‖) :
    Irreducible (FZ.map (Int.castRingHom ℚ)) := by
  by_contra hred
  obtain ⟨A, B, hAm, hBm, hAd, hBd, hFAB⟩ :=
    exists_monic_int_factors_of_not_irreducible hFZ_monic hFZ_deg hred
  have factor_const_ge_two : ∀ G : ℤ[X], G.Monic → 1 ≤ G.natDegree → G ∣ FZ →
      2 ≤ (G.eval 0).natAbs := by
    intro G hGm hGd hGdvd
    let GC : ℂ[X] := G.map (Int.castRingHom ℂ)
    have hGCm : GC.Monic := hGm.map _
    have hGCs : GC.Splits := IsAlgClosed.splits GC
    have hGC_deg : GC.natDegree = G.natDegree := hGm.natDegree_map _
    have hcard : GC.roots.card = G.natDegree := by
      rw [← hGCs.natDegree_eq_card_roots, hGC_deg]
    have hne : (GC.roots.map (fun z : ℂ => ‖(0 : ℂ) - z‖)) ≠ 0 := by
      intro h0
      have hc := congrArg Multiset.card h0
      simp only [Multiset.card_map, Multiset.card_zero, hcard] at hc
      omega
    have hall : ∀ x ∈ GC.roots.map (fun z : ℂ => ‖(0 : ℂ) - z‖), 1 < x := by
      intro x hx
      rcases Multiset.mem_map.mp hx with ⟨z, hz_mem, rfl⟩
      rw [zero_sub, norm_neg]
      have hz_root_G : GC.IsRoot z := (mem_roots hGCm.ne_zero).mp hz_mem
      have hdvdC : GC ∣ FZ.map (Int.castRingHom ℂ) := map_dvd (Int.castRingHom ℂ) hGdvd
      rcases hdvdC with ⟨H, hH⟩
      have hz_eval : (FZ.map (Int.castRingHom ℂ)).eval z = 0 := by
        rw [hH, eval_mul, hz_root_G.eq_zero, zero_mul]
      exact hroots z hz_eval
    have hprod_gt : 1 < (GC.roots.map (fun z : ℂ => ‖(0 : ℂ) - z‖)).prod :=
      one_lt_multiset_prod _ hne hall
    have hevalC : ((G.eval 0 : ℤ) : ℂ) = GC.eval 0 := by
      simp [GC, eval_map, eval₂_at_zero, ← coeff_zero_eq_eval_zero]
    have hnorm_eval : ‖((G.eval 0 : ℤ) : ℂ)‖ =
        (GC.roots.map (fun z : ℂ => ‖(0 : ℂ) - z‖)).prod := by
      rw [hevalC, hGCs.eval_eq_prod_roots_of_monic hGCm 0, norm_multiset_prod, Multiset.map_map]
      rfl
    have hreal : (1 : ℝ) < ‖((G.eval 0 : ℤ) : ℂ)‖ := by rwa [hnorm_eval]
    rw [Complex.norm_intCast] at hreal
    have habs_int : (1 : ℤ) < |G.eval 0| := by exact_mod_cast hreal
    have hnat : 1 < (G.eval 0).natAbs := by
      have : ((G.eval 0).natAbs : ℤ) = |G.eval 0| := Int.natCast_natAbs (G.eval 0)
      omega
    omega
  have hA_ge : 2 ≤ (A.eval 0).natAbs :=
    factor_const_ge_two A hAm hAd ⟨B, hFAB⟩
  have hB_ge : 2 ≤ (B.eval 0).natAbs :=
    factor_const_ge_two B hBm hBd ⟨A, by rw [hFAB, mul_comm]⟩
  have hnat_prod : (A.eval 0).natAbs * (B.eval 0).natAbs = p ^ k := by
    rw [← hconst,hFAB,eval_mul,Int.natAbs_mul]
  have hpA_nat : p ∣ (A.eval 0).natAbs := prime_dvd_of_mul_eq_pow hp hA_ge hnat_prod
  have hpB_nat : p ∣ (B.eval 0).natAbs :=
    prime_dvd_of_mul_eq_pow hp hB_ge (by rw [mul_comm]; exact hnat_prod)
  have hpA : (p : ℤ) ∣ A.eval 0 := Int.natCast_dvd.mpr hpA_nat
  have hpB : (p : ℤ) ∣ B.eval 0 := Int.natCast_dvd.mpr hpB_nat
  have hderiv_AB : FZ.derivative.eval 0 =
      A.derivative.eval 0 * B.eval 0 + A.eval 0 * B.derivative.eval 0 := by
    rw [hFAB, derivative_mul, eval_add, eval_mul, eval_mul]
  apply hder
  rw [hderiv_AB]
  exact dvd_add (dvd_mul_of_dvd_right hpB _) (dvd_mul_of_dvd_left hpA _)

lemma root_norm_gt_one {d m : ℕ} {a : ℤ} (hb : 2^m < a.natAbs)
    {z : ℂ} (hz : z * (z^d + 1)^m = a) : 1 < ‖z‖ := by
  by_contra! hle
  have h1 : ‖z^d + 1‖ ≤ 2 := by
    calc ‖z^d + 1‖ ≤ ‖z^d‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
         _ = ‖z‖^d + 1 := by simp [norm_pow]
         _ ≤ 1^d + 1 := add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) hle _) _
         _ = 2 := by norm_num
  have hpow := pow_le_pow_left₀ (norm_nonneg _) h1 m
  have hs : ‖(a : ℂ)‖ ≤ (2 : ℝ)^m := by
    rw [← hz,norm_mul,norm_pow]
    exact (mul_le_mul hle hpow (pow_nonneg (norm_nonneg _) _) zero_le_one).trans_eq (one_mul _)
  have ht : (2 : ℤ)^m < |a| := by rw [← Int.natCast_natAbs]; exact_mod_cast hb
  rw [Complex.norm_intCast] at hs
  exact ht.not_ge (by exact_mod_cast hs)

/-- Uniform in the inner degree, the sign of the constant, and the prime. -/
theorem irreducible_binomial_power (d m p k : ℕ) (a : ℤ)
    (hd : 0 < d) (hp : Nat.Prime p) (ha : a.natAbs = p^k) (hb : 2^m < p^k) :
    Irreducible (X * (X^d + 1)^m - C (a : ℚ) : ℚ[X]) := by
  let F : ℤ[X] := X * (X^d + 1)^m - C a
  have hbase : (X^d + 1 : ℤ[X]).Monic := by
    simpa using (monic_X_pow_add_C (1 : ℤ) (n := d) hd.ne')
  have hmul : (X * (X^d + 1)^m : ℤ[X]).natDegree = d*m+1 := by
    have hdeg : (X^d + 1 : ℤ[X]).natDegree = d := by
      simpa only [map_one] using (natDegree_X_pow_add_C (r := (1 : ℤ)) (n := d))
    rw [natDegree_mul X_ne_zero (hbase.pow m).ne_zero,natDegree_X,natDegree_pow,hdeg,
      mul_comm m d,add_comm]
  have hm : F.Monic := by
    apply ((monic_X (R := ℤ)).mul (hbase.pow m)).sub_of_left
    apply lt_of_not_ge
    intro he
    have := natDegree_le_natDegree he
    rw [natDegree_C,hmul] at this
    omega
  have hdeg : 1 ≤ F.natDegree := by unfold F; rw [natDegree_sub_C,hmul]; omega
  have hmap : F.map (Int.castRingHom ℚ) = X * (X^d + 1)^m - C (a : ℚ) := by simp [F]
  rw [← hmap]
  apply irreducible_of_expanding_roots F p k hm hdeg hp
  · simp [F,ha]
  · have he : F.derivative.eval 0 = 1 := by
      unfold F
      rw [derivative_sub,derivative_C,sub_zero,derivative_mul,derivative_X,one_mul]
      simp [zero_pow hd.ne']
    rw [he]
    exact fun h => hp.not_dvd_one (Int.ofNat_dvd.mp h)
  · intro z hz
    have he : z * (z^d + 1)^m = a := by simpa [F,sub_eq_zero] using hz
    exact root_norm_gt_one (ha.symm ▸ hb) he

/-- With the same threshold, transfer to the consecutive-exponent trinomial. -/
theorem irreducible_trinomial (d m p k : ℕ) (a : ℤ)
    (hd : 0 < d) (hp : Nat.Prime p) (ha : a.natAbs = p^k) (hb : 2^m < p^k) :
    Irreducible (X^(d*m+1) - X^(d*m) - C ((a : ℚ)^d) : ℚ[X]) := by
  have hn : a ≠ 0 := by
    intro h
    rw [h,Int.natAbs_zero] at ha
    exact (pow_ne_zero k hp.ne_zero) ha.symm
  exact (reduction d hd.ne' m (a:ℚ) (by exact_mod_cast hn)).mp
    (irreducible_binomial_power d m p k a hd hp ha hb)

#print axioms irreducible_of_expanding_roots
#print axioms irreducible_binomial_power
#print axioms irreducible_trinomial
end Trinomial.Large
