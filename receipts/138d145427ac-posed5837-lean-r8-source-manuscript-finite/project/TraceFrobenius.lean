import FiniteDegree
import Mathlib.NumberTheory.Chebyshev

/-! §6. Congruences of both traces at all primes different from the
residual prime p. The denominator is cleared explicitly before reduction. -/
noncomputable section
open Polynomial
namespace Trinomial.FiniteApplication

lemma frobenius_dvd {R : Type*} [CommRing R] (Z : Multiset R)
    {l : ℕ} (hl : l.Prime) :
    (l:R) ∣ (Z.map (fun z => z^l)).sum - Z.sum^l := by
  let I := Ideal.span ({(l:R)} : Set R)
  let f := Ideal.Quotient.mk I
  rw [← Ideal.mem_span_singleton,← Ideal.Quotient.eq_zero_iff_mem]
  change f _ = 0
  rcases subsingleton_or_nontrivial (R ⧸ I) with h|h
  · exact Subsingleton.elim _ _
  let : Fact l.Prime := ⟨hl⟩
  let : CharP (R ⧸ I) l := (CharP.charP_iff_prime_eq_zero hl).mpr (by
    rw [← map_natCast f l]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)))
  rw [map_sub,map_pow,map_multiset_sum,map_multiset_sum,multiset_sum_pow_char,
    Multiset.map_map,Multiset.map_map]
  simp only [Function.comp_def,map_pow,sub_self]

lemma integer_descent {z : ℤ} {l : ℕ} (hl : 0 < l)
    (h : ∃ y : ℂ, IsIntegral ℤ y ∧ (z:ℂ) = l*y) : (l:ℤ) ∣ z := by
  obtain ⟨y,hy,he⟩ := h
  have hn : (l:ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have hi : IsIntegral ℤ ((z:ℚ)/l) := by
    apply (isIntegral_algebraMap_iff (B := ℂ) (algebraMap ℚ ℂ).injective).mp
    rw [map_div₀,map_intCast,map_natCast,he,mul_div_cancel_left₀ _ hn]
    exact hy
  obtain ⟨t,ht⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  have ht' : (t:ℚ) = z/(l:ℚ) := ht
  have eq := (eq_div_iff (by exact_mod_cast hl.ne' : (l:ℚ) ≠ 0)).mp ht'
  refine ⟨t,?_⟩
  rw [mul_comm]
  exact_mod_cast eq.symm

lemma integral_trace_prime (Z : Multiset ℂ) (hZ : ∀ z ∈ Z, IsIntegral ℤ z)
    {l : ℕ} (hl : l.Prime) {x y : ℤ} (hx : Z.sum = (x:ℂ))
    (hy : (Z.map (fun z => z^l)).sum = (y:ℂ)) :
    (l:ℤ) ∣ y - x := by
  have HD : ∃ u : ℂ, IsIntegral ℤ u ∧
      (Z.map (fun z => z^l)).sum - Z.sum^l = (l:ℂ)*u := by
    let O := integralClosure ℤ ℂ
    let f : O →+* ℂ := O.val.toRingHom
    have hw : ∃ W : Multiset O, W.map f = Z := by
      clear hx hy
      induction Z using Multiset.induction_on with
      | empty => exact ⟨0,rfl⟩
      | cons a Z ih =>
        obtain ⟨W,hW⟩ := ih (fun z hz => hZ z (Multiset.mem_cons_of_mem hz))
        exact ⟨(⟨a,hZ a (Multiset.mem_cons_self _ _)⟩ : O) ::ₘ W,by
          rw [Multiset.map_cons,hW];rfl⟩
    obtain ⟨W,hw⟩ := hw
    obtain ⟨u,hu⟩ := frobenius_dvd W hl
    refine ⟨f u,u.2,?_⟩
    rw [← hw]
    have ht := congrArg f hu
    rw [map_sub,map_multiset_sum,map_pow,map_multiset_sum,map_mul,map_natCast,
      Multiset.map_map] at ht
    rw [Multiset.map_map]
    simpa only [Function.comp_def,map_pow] using ht
  have hdiv : (l:ℤ) ∣ y - x^l := by
    apply integer_descent hl.pos
    simpa only [hx,hy,Int.cast_sub,Int.cast_pow] using HD
  have hfer := (Int.ModEq.pow_prime_eq_self hl x).dvd
  simpa using dvd_sub hdiv hfer

lemma scaled_trace_prime (Z : Multiset ℂ) (b : ℕ)
    (hZ : ∀ z ∈ Z, IsIntegral ℤ ((b:ℂ)*z)) {l : ℕ} (hl : l.Prime) (hb : l.Coprime b)
    {x y : ℤ} (hx : Z.sum = (x:ℂ)) (hy : (Z.map (fun z => z^l)).sum = (y:ℂ)) :
    (l:ℤ) ∣ y - x := by
  let W := Z.map (fun z => (b:ℂ)*z)
  have hi : ∀ z ∈ W, IsIntegral ℤ z := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := Multiset.mem_map.mp hz
    exact hZ v hv
  have h1 : W.sum = (((b:ℤ)*x:ℤ):ℂ) := by
    unfold W
    rw [Multiset.sum_map_mul_left];simp [hx]
  have h2 : (W.map (fun z => z^l)).sum = (((b:ℤ)^l*y:ℤ):ℂ) := by
    unfold W
    rw [Multiset.map_map]
    simp only [Function.comp_def,mul_pow,Int.cast_mul,Int.cast_pow,Int.cast_natCast]
    rw [Multiset.sum_map_mul_left,hy]
  have hdiv := integral_trace_prime W hi hl h1 h2
  have hfer := (Int.ModEq.pow_prime_eq_self hl (b:ℤ)).dvd
  have hsub : (l:ℤ) ∣ (b:ℤ)*(y-x) := by
    rw [show (b:ℤ)*(y-x) = ((b:ℤ)^l*y - b*x) + (y*(b-(b:ℤ)^l)) by ring]
    exact dvd_add hdiv (dvd_mul_of_dvd_right hfer y)
  rw [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast] at hsub
  exact Int.natCast_dvd.mpr (hb.dvd_of_dvd_mul_left hsub)

def powerTrace (Z : Multiset ℂ) (n : ℕ) := (Z.map (fun z => z^n)).sum
def inverseTrace (Z : Multiset ℂ) (n : ℕ) := (Z.map (fun z => z⁻¹^n)).sum

lemma integral_root {A : ℤ[X]} (hm : A.Monic) {z : ℂ} (hz : z ∈ (cpoly A).roots) :
    IsIntegral ℤ z := by
  refine ⟨A,hm,?_⟩
  rw [eval₂_eq_eval_map]
  exact ((mem_roots (hm.map (Int.castRingHom ℂ)).ne_zero).mp hz).eq_zero

theorem difference_at_prime {p N k l : ℕ} {s : ℤ} {A : ℤ[X]}
    (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A)
    (hl : l.Prime) (hne : l ≠ p) {S T : ℕ → ℤ}
    (hS : ∀ i ∈ ({1,l} : Finset ℕ), powerTrace (cpoly A).roots i = (S i:ℂ))
    (hT : ∀ i ∈ ({1,l} : Finset ℕ), inverseTrace (cpoly A).roots i = (T i:ℂ)) :
    (l:ℤ) ∣ (S l-T l) - (S 1-T 1) := by
  have h1 := hS 1 (by simp)
  have h2 := hT 1 (by simp)
  simp [powerTrace] at h1
  simp [inverseTrace] at h2
  have hs := integral_trace_prime _ (fun _ hz => integral_root ha.monic hz) hl h1 (hS l (by simp))
  let Z := (cpoly A).roots.map (fun z => z⁻¹)
  have hc := ((Nat.coprime_primes hl (show p.Prime from hr.1)).mpr hne).pow_right k
  have ht : (l:ℤ) ∣ T l - T 1 := by
    apply scaled_trace_prime Z (p^k) _ hl hc h2
    · unfold Z
      rw [Multiset.map_map]
      exact hT l (by simp)
    · intro w hw
      obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hw
      have hi := integral_root ha.monic hz
      have hn : z ≠ 0 := by
        have hh := (open_annulus hr (side_eq ha hz)).1
        intro h0;rw [h0,norm_zero] at hh;norm_num at hh
      have hN : 0 < N := hr.2.2.1
      have sh : s = 1 ∨ s = -1 := hr.2.1
      have hs2 : (s:ℂ)*(s:ℂ) = 1 := by rcases sh with rfl|rfl <;> norm_num
      have eq : ((p^k:ℕ):ℂ)*z⁻¹ = (s:ℂ)*z^(N-1)*(z-1) := by
        have hh := side_eq ha hz
        rw [← Nat.sub_add_cancel hN, pow_succ] at hh
        rw [Nat.cast_pow]
        apply mul_right_cancel₀ hn
        rw [mul_assoc,inv_mul_cancel₀ hn]
        linear_combination -(s:ℂ)*hh - (p:ℂ)^k*hs2
      rw [eq]
      exact ((isIntegral_intCast s).mul (hi.pow _)).mul (hi.sub isIntegral_one)
  rw [show S l-T l-(S 1-T 1) = (S l-S 1)-(T l-T 1) by ring]
  exact dvd_sub hs ht

#print axioms integral_trace_prime
#print axioms scaled_trace_prime
#print axioms difference_at_prime
end Trinomial.FiniteApplication
