import SupportGroup8Transform

/-! §7. A polynomial with integral scaled coefficients that vanishes
on the transformed roots. At a signed residue root only the first
row survives. -/
noncomputable section
open Polynomial Finset Trinomial.LabelSupport Trinomial.RowDerivative
namespace Trinomial.FiniteApplication
variable {p H E L N k u v Q : ℕ} {s : ℤ} {A B A₁ B₁ : ℤ[X]}

def rowLift (Q E u L : ℕ) (s : ℤ) (A : ℤ[X]) : ℤ[X] :=
  ∑ i ∈ range (E*(u+1)), C (scaledCoeff Q E u A i) *
    (1 + C s * X^L)^(i%E) * X^(u-i/E)

lemma rowLift_eval (hreg : regular Q E u A) (he : 0 < E)
    {z y : ℂ} (hz : 1+(s:ℂ)*y^L = z) (hy : y*z^E = (Q:ℂ)) :
    (rowLift Q E u L s A).eval₂ (Int.castRingHom ℂ) y * z^(E*u) =
      A.eval₂ (Int.castRingHom ℂ) z := by
  rw [rowLift,eval₂_finsetSum,Finset.sum_mul,eval₂_eq_sum_range' _ hreg.1]
  apply sum_congr rfl
  intro i hi
  have hj : i/E ≤ u := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul he).mpr
    (by rw [mul_comm]; exact mem_range.mp hi))
  simp only [eval₂_mul,eval₂_pow,eval₂_add,eval₂_one,eval₂_X,eval₂_C,
    Int.coe_castRingHom,hz]
  rw [scaled_eq hreg i,Int.cast_mul,Int.cast_pow,Int.cast_natCast,← hy,mul_pow,← pow_mul]
  have hsum : E*(u-i/E) + i = E*u + i%E := by
    have harr := Nat.div_add_mod i E
    have hmul := Nat.mul_le_mul_left E hj
    rw [Nat.mul_sub]
    omega
  calc
    _ = (scaledCoeff Q E u A i : ℂ) * y^(u-i/E) * z^(E*u+i%E) := by rw [pow_add]; ring
    _ = _ := by rw [← hsum,pow_add]; ring

theorem rowLift_dvd (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A)
    (hN : N=L*E) (hk : k=L*H) (hreg : regular (p^H) E u A)
    (hm : A₁.Monic) (hroots : (cpoly A₁).roots = yRoots A (p^H) E)
    (hn : (yRoots A (p^H) E).Nodup) : A₁ ∣ rowLift (p^H) E u L s A := by
  apply divides_from_complex_roots hm (by rwa [hroots])
  intro t ht
  rw [hroots] at ht
  obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp ht
  have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one (open_annulus hr (side_eq ha hz)).1)
  have he : 0 < E := Nat.pos_of_mul_pos_left ((show 0 < N from hr.2.2.1).trans_eq hN)
  have hx : 1 + (s:ℂ) * (auxY (p^H) E z)^L = z := by
    rw [← (auxY_formula hr ha hN hk hz).2.2];ring
  apply mul_right_cancel₀ (pow_ne_zero (E*u) hz0)
  rw [zero_mul]
  exact (rowLift_eval hreg he hx (auxY_formula hr ha hN hk hz).2.1).trans (by
    rw [← eval_map]
    exact (mem_roots (ha.monic.map (Int.castRingHom ℂ)).ne_zero).mp hz)

variable {K : Type*} [Field K]

theorem rowLift_first (φ : ZMod Q →+* K) (he : 0 < E)
    {t : K} (ht : 1+(s:K)*t^L = 0) (ht0 : t ≠ 0) :
    (rowLift Q E u L s A).eval₂ (Int.castRingHom K) t =
    t^u * (row Q E u 0 A).eval₂ φ t⁻¹ := by
  rw [rowLift,eval₂_finsetSum,row,eval₂_finsetSum,Finset.mul_sum]
  simp only [eval₂_mul,eval₂_add,eval₂_pow,eval₂_C,eval₂_one,eval₂_X,Int.coe_castRingHom,
    ht,eval₂_monomial,add_zero,map_intCast]
  rw [← sum_filter_of_ne (p:=fun i => i%E = 0) (by
    intro i _ hi
    by_contra h
    exact hi (by rw [zero_pow h,mul_zero,zero_mul]))]
  symm
  apply sum_bij (fun i _ => E*i)
  · intro i hi
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hi) he),
      Nat.mul_mod_right _ _⟩
  · intro a _ b _ h
    exact Nat.mul_left_cancel he h
  · intro i hi
    obtain ⟨hi,hz⟩ := mem_filter.mp hi
    exact ⟨i/E,mem_range.mpr ((Nat.div_lt_iff_lt_mul he).mpr (by rw [mul_comm]; exact mem_range.mp hi)),
      Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hz)⟩
  · intro i hi
    have hi' : i ≤ u := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [Nat.mul_mod_right,Nat.mul_div_cancel_left _ he,pow_zero,mul_one,
      pow_sub₀ _ ht0 hi',inv_pow]
    ring

#print axioms rowLift_dvd
#print axioms rowLift_first
end Trinomial.FiniteApplication
