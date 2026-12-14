import TraceIntegral
import ScaledPair

/-! §3. The trace nonvanishing lemma for the actual polynomial. The
reciprocal trace integrality and the entire rescaling are proved here or in
the imports. The finite condition N ∤ 2k replaces the limit e → ∞. -/
noncomputable section
open Polynomial Trinomial.Scaled
namespace Trinomial.FiniteApplication
variable {p N k : ℕ} {s : ℤ} {A : ℤ[X]}
set_option maxHeartbeats 800000

def rescale (A : ℤ[X]) (R : ℝ) (a : ℕ) : ℝ[X] :=
  C ((R^a)⁻¹) * (A.map (Int.castRingHom ℝ)).comp (C R*X)

lemma rescale_coeff (A : ℤ[X]) (R : ℝ) (a i : ℕ) :
    (rescale A R a).coeff i = (R^a)⁻¹ * ((A.coeff i:ℝ)*R^i) := by
  rw [rescale,coeff_C_mul,comp_C_mul_X_coeff,coeff_map]
  rfl

lemma rescale_deg (A : ℤ[X]) (hm : A.Monic) (R : ℝ) (hr : 0 < R) (a : ℕ) :
    (rescale A R a).natDegree = A.natDegree := by
  rw [rescale,natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr (by positivity)),
    natDegree_comp,natDegree_C_mul_X _ hr.ne',mul_one,hm.natDegree_map]

lemma rescale_eq {R : ℝ} (hr : 0 < R) (hR : R^N = (p:ℝ)^k) {B : ℤ[X]}
    (hf : triZ p s N k = A*B) {a : ℕ} (ha : a ≤ N) :
    rescale A R a * rescale B R (N-a) = sparse R s N := by
  have h0 : (R^N) ≠ 0 := by positivity
  unfold rescale
  rw [mul_mul_mul_comm,← C_mul,← mul_inv,← pow_add,Nat.add_sub_of_le ha,
    ← mul_comp,← Polynomial.map_mul,← hf,triZ,Polynomial.map_sub,Polynomial.map_sub,
    Polynomial.map_pow,Polynomial.map_pow,map_X,map_C,sub_comp,sub_comp,pow_comp,pow_comp,
    X_comp,C_comp]
  have eq : (Int.castRingHom ℝ) (s*(p:ℤ)^k) = (s:ℝ)*R^N := by rw [hR];simp
  have hu : C ((R^N)⁻¹)*C (R^N) = (1:ℝ[X]) := by rw [← C_mul,inv_mul_cancel₀ h0,C_1]
  rw [eq,mul_pow,mul_pow,← C_pow,← C_pow,pow_succ R,map_mul,map_mul,sparse]
  linear_combination (C R * X^(N+1) - X^N - C (s:ℝ)) * hu

lemma radius_constant (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A)
    (hu : (A.eval 1).natAbs = 1) {R : ℝ} (hR : 0 < R) (hh : R^N = (p:ℝ)^k) :
    ((A.eval 0).natAbs:ℝ) = R^A.natDegree := by
  have ht := norm_product ha hr.2.1
  rw [hu,mul_one] at ht
  have hn : 0 < N := hr.2.2.1
  apply (pow_left_inj₀ (by positivity) (by positivity) hn.ne').mp
  rw [← pow_mul R,mul_comm A.natDegree,pow_mul,hh]
  exact_mod_cast ht

theorem next_nonzero (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A)
    (hu : (A.eval 1).natAbs = 1) (hnd : ¬ N ∣ 2*k) :
    A.coeff (A.natDegree-1) ≠ 0 := by
  intro hzero
  obtain ⟨R,hR,hh⟩ := scale_exists hr
  have hr0 : 0 < R := by linarith
  have hrad := radius_constant hr ha hu hr0 hh
  have hd := strict_degree hr ha hu
  have hp := ha.pos
  have hn : 2 ≤ N := by omega
  obtain ⟨B,hB⟩ := ha.dvd
  have hbm := ha.monic.of_mul_monic_left (hB ▸ (triZ_data p s N k).1 :
    (A*B).Monic)
  have hdB := (triZ_data p s N k).2
  rw [hB,natDegree_mul ha.monic.ne_zero hbm.ne_zero] at hdB
  let P := rescale A R A.natDegree
  let Q := rescale B R (N-A.natDegree)
  have hP : P.natDegree = A.natDegree := rescale_deg A ha.monic R hr0 _
  have hQ : Q.natDegree = B.natDegree := rescale_deg B hbm R hr0 _
  have hf : P*Q = sparse R s N := rescale_eq hr0 hh hB hd.le
  have hc : P.coeff 0 ^ 2 = 1 := by
    have hw : |(A.coeff 0:ℝ)| = R^A.natDegree := by
      rw [coeff_zero_eq_eval_zero,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast,hrad]
    unfold P
    rw [rescale_coeff,pow_zero,mul_one,← sq_abs,abs_mul,abs_of_pos (by positivity : 0 < (R^A.natDegree)⁻¹),
      hw,inv_mul_cancel₀ (by positivity),one_pow]
  have hm : P.coeff A.natDegree = 1 := by
    unfold P
    rw [rescale_coeff,ha.monic.coeff_natDegree,Int.cast_one,one_mul,inv_mul_cancel₀ (by positivity)]
  have ht : P.coeff (A.natDegree-1) = 0 := by simp [P,rescale_coeff,hzero]
  obtain ⟨T,hT⟩ := first_inverse hr ha
  have hslope : P.coeff 1 = -R*T*P.coeff 0 := by
    unfold P
    rw [rescale_coeff,rescale_coeff,hT,Int.cast_mul,Int.cast_neg];ring
  have hs : s = 1 ∨ s = -1 := hr.2.1
  have hs' : (s:ℝ)^2 = 1 := by rcases hs with rfl|rfl <;> norm_num
  have he := rigidity hn hR hs' P Q A.natDegree B.natDegree hp (by omega)
    hP hQ.le hdB hc hm hf ht T hslope
  exact forbidden hr.1 (by omega) hnd hr0.ne' hs' hh (by rw [hP];exact hp) hc hf he

theorem trace_nonzero (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A)
    (hu : (A.eval 1).natAbs = 1) (hnd : ¬ N ∣ 2*k) :
    powerTrace (cpoly A).roots 1 ≠ 0 := by
  intro h
  simp [powerTrace] at h
  have ht := (IsAlgClosed.splits (cpoly A)).nextCoeff_eq_neg_sum_roots_of_monic
    (ha.monic.map (Int.castRingHom ℂ))
  have hd : (cpoly A).natDegree = A.natDegree := ha.monic.natDegree_map _
  rw [h,neg_zero,nextCoeff_of_natDegree_pos (by rw [hd];exact ha.pos),hd,cpoly,coeff_map] at ht
  change (A.coeff (A.natDegree-1):ℂ) = 0 at ht
  exact next_nonzero hr ha hu hnd (by exact_mod_cast ht)

#print axioms radius_constant
#print axioms next_nonzero
#print axioms trace_nonzero
end Trinomial.FiniteApplication
