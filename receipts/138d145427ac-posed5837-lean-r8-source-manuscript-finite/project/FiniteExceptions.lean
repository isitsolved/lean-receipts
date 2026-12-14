import FiniteApplication

/-! §1. The explicit exceptional set really does consist of reducible trinomials.
The order-four condition is proved over ℚ[X] by a divisibility identity. -/
noncomputable section
open Polynomial
namespace Trinomial.FiniteApplication

def tri (p : ℕ) (s : ℤ) (N k : ℕ) : ℚ[X] :=
  X^(N+1) - X^N - C ((s:ℚ)*(p:ℚ)^k)

def triZ (p : ℕ) (s : ℤ) (N k : ℕ) : ℤ[X] :=
  X^(N+1) - X^N - C (s*(p:ℤ)^k)

@[simp] lemma triZ_rat (p s N k) : (triZ p s N k).map (Int.castRingHom ℚ) = tri p s N k := by
  simp [triZ,tri]

@[simp] lemma tri_degree (p s N k) : (tri p s N k).natDegree = N + 1 := by
  unfold tri
  rw [natDegree_sub_C, natDegree_sub_eq_left_of_natDegree_lt (by simp),natDegree_X_pow]

lemma triZ_data (p s N k) :
    (triZ p s N k).Monic ∧ (triZ p s N k).natDegree = N+1 := by
  have hl : (X^N : ℤ[X]).natDegree < (X^(N+1) : ℤ[X]).natDegree := by simp
  have ht : (X^(N+1) - X^N : ℤ[X]).natDegree = N+1 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt hl,natDegree_X_pow]
  unfold triZ
  refine ⟨((monic_X_pow _).sub_of_left ?_).sub_of_left ?_, by rw [natDegree_sub_C,ht]⟩
  · exact lt_of_not_ge fun h => hl.not_ge (natDegree_le_natDegree h)
  · apply lt_of_not_ge
    intro h
    have := natDegree_le_natDegree h
    rw [ht,natDegree_C] at this
    omega

lemma two_quad {s : ℤ} {k : ℕ}
    (h : (s = 1 ∧ (k+1)%4 = 0) ∨ (s = -1 ∧ (k+1)%4 = 2)) :
    (X^2-2*X+2 : ℚ[X]) ∣ tri 2 s (2*k) k := by
  let Q : ℚ[X] := X^2-2*X+2
  let z : ℚ[X] := X-1
  have h1 : Q ∣ X^2 - 2*z := dvd_of_eq (by unfold Q z; ring)
  have h2 : Q ∣ z^2 + 1 := dvd_of_eq (by unfold Q z; ring)
  have h4 : Q ∣ z^4 - 1 := ⟨z^2-1,by unfold Q z; ring⟩
  have h4k : Q ∣ z^(4*((k+1)/4)) - 1 := by
    rw [pow_mul]
    simpa using h4.trans (sub_dvd_pow_sub_pow (z^4) 1 ((k+1)/4))
  have hz : Q ∣ z^(k+1) - C (s:ℚ) := by
    rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩
    · simpa only [Int.cast_one,map_one,show 4*((k+1)/4) = k+1 by omega] using h4k
    · rw [show k+1 = 4*((k+1)/4)+2 by omega,pow_add,Int.cast_neg,Int.cast_one,map_neg,map_one]
      convert dvd_add (dvd_mul_of_dvd_right h4k (z^2)) h2 using 1
      ring
  have ht := dvd_add (dvd_mul_of_dvd_left (h1.trans (sub_dvd_pow_sub_pow _ _ k)) z)
    (dvd_mul_of_dvd_right hz (2^k))
  change Q ∣ _
  convert ht using 1
  unfold tri z
  rw [map_mul,map_pow,Nat.cast_ofNat,map_ofNat,mul_pow,← pow_mul,pow_succ,pow_succ (X-1)]
  ring

private lemma proper_factor {A F : ℚ[X]} (hd : 0 < A.natDegree)
    (hlt : A.natDegree < F.natDegree) (ha : A ∣ F) : ¬ Irreducible F := by
  intro hi
  rcases hi.dvd_iff.mp ha with h|h
  · exact hd.ne' (natDegree_eq_zero_of_isUnit h)
  · exact hlt.not_ge (natDegree_le_of_dvd h.dvd (fun h => by rw [h,natDegree_zero] at hd; omega))

private lemma quad_deg (a : ℚ) : (X^2 - C a * X + C a : ℚ[X]).natDegree = 2 := by
  have hh : (C a * X : ℚ[X]).natDegree < (X^2 : ℚ[X]).natDegree :=
    lt_of_le_of_lt natDegree_mul_le (by simp)
  rw [natDegree_add_C,natDegree_sub_eq_left_of_natDegree_lt hh,natDegree_X_pow]

theorem exceptional_reducible {p N k : ℕ} {s : ℤ} (hN : 0 < N) (h : exceptional p s N k) :
    ¬ Irreducible (tri p s N k) := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩
  · intro hi
    apply hi.not_isRoot_of_natDegree_ne_one (by rw [tri_degree];omega) (x:=(-1:ℚ))
    simp only [IsRoot.def,tri,eval_sub,eval_pow,eval_X,eval_C,Int.cast_pow,Int.cast_neg,
      Int.cast_one,Nat.cast_ofNat,pow_one]
    rw [pow_succ]
    ring
  · intro hi
    apply hi.not_isRoot_of_natDegree_ne_one (by rw [tri_degree];omega) (x:=(2:ℚ))
    simp only [IsRoot.def,tri,eval_sub,eval_pow,eval_X,eval_C,Int.cast_one,Nat.cast_ofNat]
    rw [pow_succ]
    ring
  · have hd : (X^2-2*X+2 : ℚ[X]).natDegree = 2 := by simpa only [map_ofNat] using quad_deg 2
    exact proper_factor (by rw [hd];decide) (by rw [hd,tri_degree];omega) (two_quad h)
  · have hd : (X^2-3*X+3 : ℚ[X]).natDegree = 2 := by simpa only [map_ofNat] using quad_deg 3
    refine proper_factor (A := X^2-3*X+3) (by rw [hd];decide) (by rw [hd,tri_degree];omega) ?_
    rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
    · simpa [tri,map_ofNat] using quadratic_factor k (by omega)
    · simpa [tri,map_ofNat] using quadratic_factor_plus k (by omega)

#print axioms triZ_data
#print axioms two_quad
#print axioms exceptional_reducible
end Trinomial.FiniteApplication
