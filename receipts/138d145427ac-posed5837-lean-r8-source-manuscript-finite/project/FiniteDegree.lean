import FiniteScales

/-! §§2–3. The norm identity and the reduced degree, for a factor chosen
at 1. Multiplying the defining equations avoids having to select a place over p. -/
noncomputable section
open Polynomial
namespace Trinomial.FiniteApplication
variable {p N k : ℕ} {s : ℤ} {A : ℤ[X]}

theorem norm_product (h : Side p s N k A) (hs : s = 1 ∨ s = -1) :
    (A.eval 0).natAbs^N * (A.eval 1).natAbs = (p^k)^A.natDegree := by
  suffices (((A.eval 0).natAbs:ℝ)^N * ((A.eval 1).natAbs:ℝ) =
      ((p:ℝ)^k)^A.natDegree) by exact_mod_cast this
  rw [prod_norm A h.monic 0,prod_norm A h.monic 1,← Multiset.prod_map_pow,
    ← Multiset.prod_map_mul]
  have hm : (cpoly A).roots.map (fun z => ‖((0:ℤ):ℂ) - z‖^N * ‖((1:ℤ):ℂ) - z‖) =
      (cpoly A).roots.map (fun _ => (p:ℝ)^k) := by
    refine Multiset.map_congr rfl (fun z hz => ?_)
    rw [Int.cast_zero,zero_sub,norm_neg,Int.cast_one,norm_sub_rev]
    exact norm_eq hs (side_eq h hz)
  rw [hm,Multiset.map_const',Multiset.prod_replicate,roots_size A h.monic]

lemma const_divides (h : Side p s N k A) (hs : s = 1 ∨ s = -1) (hn : 0 < N) :
    (A.eval 0).natAbs ∣ p^k := by
  obtain ⟨B,hb⟩ := h.dvd
  rw [← constant_eval (p:=p) (k:=k) hn hs,hb,eval_mul,Int.natAbs_mul]
  exact dvd_mul_right _ _

theorem strict_degree (hr : (p,s,N,k) ∈ remaining) (h : Side p s N k A)
    (hu : (A.eval 1).natAbs = 1) : A.natDegree < N := by
  have hdeg := h.small
  by_contra! hn
  have he := le_antisymm hdeg hn
  have heq := norm_product h hr.2.1
  rw [hu,mul_one,he] at heq
  have hN : 0 < N := hr.2.2.1
  have h0 : (A.eval 0).natAbs = p^k := Nat.pow_left_injective hN.ne' heq
  obtain ⟨B,hb⟩ := h.dvd
  obtain ⟨hm,hd⟩ := triZ_data p s N k
  rw [hb] at hm hd
  have hbm := h.monic.of_mul_monic_left hm
  rw [natDegree_mul h.monic.ne_zero hbm.ne_zero,he] at hd
  have hB : Side p s N k B := ⟨hbm,by omega,by omega,⟨A,hb.trans (mul_comm A B)⟩⟩
  have ht := constant_eval (p:=p) (k:=k) hN hr.2.1
  rw [hb,eval_mul,Int.natAbs_mul,h0] at ht
  have hv : (B.eval 0).natAbs = 1 :=
    Nat.eq_of_mul_eq_mul_left (pow_pos (show p.Prime from hr.1).pos k) (by rwa [mul_one])
  obtain ⟨z,hz,hw⟩ := nearby hB 0 hv
  rw [Int.cast_zero,sub_zero] at hw
  exact (open_annulus hr (side_eq hB hz)).1.not_ge hw

theorem block_count (hr : (p,s,N,k) ∈ remaining) (h : Side p s N k A)
    (hu : (A.eval 1).natAbs = 1) :
    ∃ u : ℕ, 0 < u ∧ u < N.gcd k ∧ A.natDegree = (N / N.gcd k)*u ∧
      (A.eval 0).natAbs = (p^(k / N.gcd k))^u := by
  have hp : p.Prime := hr.1
  have hn : 0 < N := hr.2.2.1
  have hd := Nat.gcd_pos_of_pos_left k hn
  obtain ⟨a,_,ha⟩ := (Nat.dvd_prime_pow hp).mp (const_divides h hr.2.1 hn)
  have hv := norm_product h hr.2.1
  rw [hu,mul_one,ha,← pow_mul,← pow_mul] at hv
  have he : a*N = k*A.natDegree := Nat.pow_right_injective hp.two_le hv
  let e := N / N.gcd k
  let b := k / N.gcd k
  have h1 : e*N.gcd k = N := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have h2 : b*N.gcd k = k := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hep : 0 < e := Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left _ _)) hd
  have hx : a*e = b*A.natDegree := by
    apply Nat.mul_right_cancel hd
    rw [mul_assoc,h1,mul_right_comm b,h2,he]
  have hcop : e.Coprime b := Nat.coprime_div_gcd_div_gcd hd
  obtain ⟨u,hu'⟩ := hcop.dvd_of_dvd_mul_left (show e ∣ b*A.natDegree by
    rw [← hx];exact dvd_mul_left _ _)
  have hh : a = b*u := by
    apply Nat.mul_right_cancel hep
    rw [hx,hu',mul_assoc b,mul_comm u]
  have hp' := h.pos
  have hs := strict_degree hr h hu
  refine ⟨u,Nat.pos_of_ne_zero (by intro h0;rw [hu',h0,mul_zero] at hp';omega),?_,hu',?_⟩
  · by_contra! hle
    have hge := Nat.mul_le_mul_left e hle
    rw [h1,← hu'] at hge
    omega
  · rw [ha,hh,pow_mul]

theorem monomial_mod (hr : (p,s,N,k) ∈ remaining) (h : Side p s N k A)
    (hu : (A.eval 1).natAbs = 1) :
    A.map (Int.castRingHom (ZMod p)) = X^A.natDegree := by
  have hp : p.Prime := hr.1
  let : Fact p.Prime := ⟨hp⟩
  let f := Int.castRingHom (ZMod p)
  obtain ⟨B,hb⟩ := h.dvd
  have hk : 0 < k := hr.2.2.2.1
  have hm : A.map f * B.map f = X^N*(X-C 1) := by
    rw [← Polynomial.map_mul,← hb,triZ,Polynomial.map_sub,Polynomial.map_sub,
      Polynomial.map_pow,Polynomial.map_pow,map_X,map_C]
    simp [f,zero_pow hk.ne',pow_succ,mul_sub]
  have ha : ¬ (X-C 1) ∣ A.map f := by
    intro hh
    have he := (dvd_iff_isRoot.mp hh).eq_zero
    have he' : f (A.eval 1) = 0 := by rw [← eval_map_apply,map_one];exact he
    have hu' : A.eval 1 = 1 ∨ A.eval 1 = -1 := by omega
    rcases hu' with h1|h1 <;> simp [h1] at he'
  obtain ⟨D,hD⟩ := ((prime_X_sub_C (1:ZMod p)).dvd_or_dvd
    (show (X-C 1) ∣ A.map f * B.map f by rw [hm];exact dvd_mul_left _ _)).resolve_left ha
  have hd : A.map f ∣ X^N := by
    refine ⟨D,?_⟩
    apply mul_right_cancel₀ (prime_X_sub_C (1:ZMod p)).ne_zero
    rw [← hm,hD]; ring
  obtain ⟨i,_,hi⟩ := (dvd_prime_pow prime_X N).mp hd
  have he := eq_of_monic_of_associated (h.monic.map f) (monic_X_pow _) hi
  have he' := congrArg natDegree he
  rw [h.monic.natDegree_map,natDegree_X_pow] at he'
  exact he.trans (by rw [he'])

theorem gcd_nontrivial (hr : (p,s,N,k) ∈ remaining) : 2 ≤ N.gcd k := by
  obtain ⟨A,h,hu⟩ := unit_at_one hr
  obtain ⟨u,hu',hul,_⟩ := block_count hr h hu
  omega

#print axioms norm_product
#print axioms strict_degree
#print axioms block_count
#print axioms monomial_mod
#print axioms gcd_nontrivial
end Trinomial.FiniteApplication
