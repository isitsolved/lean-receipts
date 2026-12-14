import ScaledEnergy
import GeneralInverse

/-! §3. Reciprocal pairs in the scaled trinomial force N ∣ 2k. -/
noncomputable section
open Polynomial
namespace Trinomial.Scaled

lemma pair_power {z R σ : ℂ} {N : ℕ} (hz : z ≠ 0) (hr : R ≠ 0) (hs : σ^2 = 1)
    (hf : R*z^(N+1)-z^N-σ = 0) (hi : R*(z⁻¹)^(N+1)-(z⁻¹)^N-σ = 0) :
    z^(N+2) = σ ∧ R = z+z⁻¹ := by
  have h : R-z-σ*z^(N+1) = 0 := by
    rw [inv_pow,inv_pow,pow_succ] at hi
    rw [pow_succ]
    field_simp at hi
    linear_combination hi
  have he : (z^(N+2)-σ)*(σ*z^N+1) = 0 := by
    rw [pow_succ z (N+1),pow_succ] at *
    linear_combination hf - (z^N*z)*h - z^N*hs
  have h0 : σ*z^N+1 ≠ 0 := by
    intro hh
    apply mul_ne_zero hr (pow_ne_zero (N+1) hz)
    linear_combination hf + σ*hh - z^N*hs
  have hu := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right h0)
  refine ⟨hu,?_⟩
  apply mul_right_cancel₀ hz
  rw [add_mul,inv_mul_cancel₀ hz]
  rw [pow_succ z (N+1)] at hu
  linear_combination z*h + σ*hu + hs

lemma scale_dvd {z R σ : ℂ} {N k p : ℕ} (hp : p.Prime) (hn : 0 < N)
    (hz : z ≠ 0) (hr : R ≠ 0) (hs : σ^2 = 1) (ht : R^N = (p:ℂ)^k)
    (hf : R*z^(N+1)-z^N-σ = 0) (hi : R*(z⁻¹)^(N+1)-(z⁻¹)^N-σ = 0) :
    N ∣ 2*k := by
  obtain ⟨hu,hR⟩ := pair_power hz hr hs hf hi
  have hw : (z^2)^(N+2) = 1 := by rw [← pow_mul,mul_comm,pow_mul,hu,hs]
  have he : ((1+z^2)*(1+(z^2)⁻¹))^N = (p:ℂ)^(2*k) := by
    have hc : (1+z^2)*(1+(z^2)⁻¹) = R^2 := by rw [hR];field_simp;ring
    rw [hc,← pow_mul,mul_comm 2 N,pow_mul,ht,← pow_mul,mul_comm k]
  obtain ⟨r,hr'⟩ := norm_form_rational (by omega) hn hw ((p:ℚ)^(2*k)) (by simpa using he)
  rw [hr'] at he
  have heq : r^N = (p:ℚ)^(2*k) := by exact_mod_cast he
  have : Fact p.Prime := ⟨hp⟩
  have hv := congrArg (padicValRat p) heq
  rw [padicValRat.pow,padicValRat.pow,padicValRat.self hp.one_lt,mul_one] at hv
  have hd : (N:ℤ) ∣ ((2*k:ℕ):ℤ) := ⟨padicValRat p r,hv.symm⟩
  exact_mod_cast hd

lemma forbidden {R σ : ℝ} {N k p : ℕ} (hp : p.Prime) (hn : 0 < N)
    (hnd : ¬ N ∣ 2*k) (hr : R ≠ 0) (hs : σ^2 = 1) (ht : R^N = (p:ℝ)^k)
    {A B : ℝ[X]} (ha : 0 < A.natDegree) (hc : A.coeff 0 ^ 2 = 1)
    (hf : A*B = sparse R σ N) (hrec : C (A.coeff 0)*A.reverse = A) : False := by
  let j := algebraMap ℝ ℂ
  have hd : (A.map j).degree ≠ 0 := degree_ne_of_natDegree_ne (by
    rw [natDegree_map_eq_of_injective j.injective];exact ha.ne')
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root (A.map j) hd
  have hx : eval₂ j z A = 0 := by rw [eval₂_eq_eval_map];exact hz.eq_zero
  have hn0 : A.coeff 0 ≠ 0 := by intro h;rw [h] at hc;norm_num at hc
  have hz0 : z ≠ 0 := by
    intro h
    rw [h,eval₂_at_zero] at hx
    exact hn0 (j.injective (hx.trans (map_zero j).symm))
  let : Invertible z := invertibleOfNonzero hz0
  have hy : eval₂ j z⁻¹ A.reverse = 0 := by
    rw [← invOf_eq_inv]; exact (eval₂_reverse_eq_zero_iff j z A).mpr hx
  have hy' : eval₂ j z⁻¹ A = 0 := by
    rw [← hrec,eval₂_mul,hy,mul_zero]
  have aux (w : ℂ) (hw : eval₂ j w A = 0) :
      (R:ℂ)*w^(N+1)-w^N-(σ:ℂ) = 0 := by
    have h0 : eval₂ j w (sparse R σ N) = 0 := by rw [← hf,eval₂_mul,hw,zero_mul]
    simp only [sparse,eval₂_sub,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X] at h0
    exact h0
  exact hnd (scale_dvd hp hn hz0 (by exact_mod_cast hr : (R:ℂ) ≠ 0)
    (by exact_mod_cast hs : (σ:ℂ)^2 = 1) (by exact_mod_cast ht) (aux z hx) (aux _ hy'))

#print axioms scale_dvd
#print axioms forbidden
end Trinomial.Scaled
