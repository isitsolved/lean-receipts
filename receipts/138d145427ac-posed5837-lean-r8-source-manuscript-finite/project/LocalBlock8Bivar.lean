import LocalBlock8Linear

/-! Shape of the translated Newton polygon over the two-variable ring. -/
noncomputable section
open Polynomial Finset
namespace Trinomial.LocalBlock8
variable {p a P H D N m : ℕ} {K : Type*} [Field K]
  [hp : Fact p.Prime] [CharP K p] {Y : K[X]} {z c d : K}
  {U V : K[X][X]}

lemma lifted_shape (heq : P = p^a) (hn : N=P*D)
    (hm : H ≤ m) (hc : slopeUnit z D P * c = z^N)
    (hy : C c * X^H * Y - (Y - C z)^P = C d * X^m)
    (hdiv : X^(2*H) ∣ U*V - (-(C X + Y.map C)^N + C (C (z^N)) +
      X^H*(C X + Y.map C)^(N+1))) :
    ∃ W S T : K[X][X], U*V =
      C (X^P)*W + C X*(X^H*S) + C (C (slopeUnit z D P*d))*X^m + X^(2*H)*T := by
  let Y' : K[X][X] := Y.map C
  have hsub : C (X^P) ∣ (C X+Y')^N - Y'^N := by
    rw [hn,pow_mul,pow_mul]
    have h := sub_dvd_pow_sub_pow ((C X+Y')^P) (Y'^P) D
    have he : (C X+Y')^P - Y'^P = C (X^P) := by
      rw [heq,add_pow_char_pow,add_sub_cancel_right,C_pow]
    rwa [he] at h
  have hsub' : C X ∣ (C X+Y')^(N+1) - Y'^(N+1) := by
    have h := sub_dvd_pow_sub_pow (C X+Y') Y' (N+1)
    rwa [add_sub_cancel_right] at h
  obtain ⟨W,hW⟩ := hsub
  obtain ⟨S,hS⟩ := hsub'
  obtain ⟨T,hT⟩ := hdiv
  obtain ⟨R,hR⟩ := translated_value heq hn hm hc hy
  have hr := congrArg (Polynomial.mapRingHom (C : K →+* K[X])) hR
  have mC (b : K) : Polynomial.mapRingHom (C : K →+* K[X]) (C b) = C (C b) := map_C C
  have mX : Polynomial.mapRingHom (C : K →+* K[X]) X = X := map_X C
  simp only [map_add (Polynomial.mapRingHom (C : K →+* K[X])),
    map_mul (Polynomial.mapRingHom (C : K →+* K[X])),
    map_pow (Polynomial.mapRingHom (C : K →+* K[X])),
    map_neg (Polynomial.mapRingHom (C : K →+* K[X])), mC, mX] at hr
  change -(Y.map C)^N + C (C (z^N)) + X^H*(Y.map C)^(N+1) =
    C (C (slopeUnit z D P*d))*X^m + X^(2*H)*R.map C at hr
  refine ⟨-W,S,R.map C + T,?_⟩
  unfold Y' at hW hS
  linear_combination hT + hr - hW + X^H * hS

lemma lifted_initial (hH : 0 < H) (hy : Y.coeff 0 = z)
    (hdiv : X^(2*H) ∣ U*V - (-(C X + Y.map C)^N + C (C (z^N)) +
      X^H*(C X + Y.map C)^(N+1))) :
    U.coeff 0 * V.coeff 0 = -(X + C z)^N + C (z^N) := by
  have ht := X_pow_dvd_iff.mp hdiv 0 (by omega)
  rw [coeff_sub, sub_eq_zero, coeff_zero_eq_eval_zero, eval_mul,
    ← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero] at ht
  rw [ht, coeff_zero_eq_eval_zero]
  have hy' : (Y.map (C : K →+* K[X])).eval 0 = C z := by
    rw [← coeff_zero_eq_eval_zero, coeff_map, hy]
  simp only [eval_add, eval_neg, eval_pow, eval_mul, eval_C, eval_X, hy',
    zero_pow hH.ne', zero_mul, add_zero]

lemma edge_bound {k r : ℕ} (hH : 0 < H) (_hP : 0 < P) (hm : H ≤ m)
    (hmp : m*(P-1) < H*P) (hlt : m*r + P*k < P*m) :
    r+1 ≤ P ∧ (H ≤ k → r = 0) := by
  have hm0 := hH.trans_le hm
  rw [Nat.mul_comm P m] at hlt
  refine ⟨Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.le_add_right _ _) hlt),?_⟩
  intro hk
  by_contra hn
  have hr := Nat.mul_le_mul_left m (Nat.pos_of_ne_zero hn)
  have hh := Nat.mul_le_mul_left P hk
  rw [Nat.mul_sub, Nat.mul_one, Nat.mul_comm H P] at hmp
  omega

lemma edge_gap {k r : ℕ} {W S T : K[X][X]} {b : K}
    (hH : 0 < H) (hP : 0 < P) (hm : H ≤ m) (hm2 : m < 2*H)
    (hmp : m*(P-1) < H*P) (hlt : m*r + P*k < P*m) (hk : k < m)
    (hshape : U*V = C (X^P)*W + C X*(X^H*S) + C (C b)*X^m + X^(2*H)*T) :
    X^(r+1) ∣ ∑ a ∈ antidiagonal k, U.coeff a.1 * V.coeff a.2 := by
  obtain ⟨hr,hk'⟩ := edge_bound hH hP hm hmp hlt
  rw [← coeff_mul, hshape, coeff_add, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul,
    coeff_C_mul, coeff_X_pow, if_neg hk.ne, mul_zero, add_zero, coeff_X_pow_mul' T,
    if_neg (by omega), add_zero]
  apply dvd_add
  · exact dvd_mul_of_dvd_left (pow_dvd_pow _ hr) _
  · by_cases hh : H ≤ k
    · rw [hk' hh, zero_add, pow_one]
      exact dvd_mul_right _ _
    rw [coeff_X_pow_mul', if_neg hh, mul_zero]
    exact dvd_zero _

lemma edge_end {W S T : K[X][X]} {b : K} (hb : b ≠ 0) (hP : 0 < P) (hm2 : m < 2*H)
    (hshape : U*V = C (X^P)*W + C X*(X^H*S) + C (C b)*X^m + X^(2*H)*T) :
    ¬ X ∣ ∑ a ∈ antidiagonal m, U.coeff a.1 * V.coeff a.2 := by
  rw [← coeff_mul, hshape, coeff_add, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul,
    coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one, coeff_X_pow_mul' T,
    if_neg (not_le.mpr hm2), add_zero]
  have hx := dvd_add (dvd_mul_of_dvd_left (dvd_pow_self (X : K[X]) hP.ne') (W.coeff m))
    (dvd_mul_right X ((X^H*S).coeff m))
  rw [dvd_add_right hx, X_dvd_iff, coeff_C, if_pos rfl]
  exact hb


/-- A common specialised zero would give a factorization on the translated
edge. Its primitive slope forces the entire multiplicity onto one side. -/
lemma curve_obstruction [IsAlgClosed K] {h : ℕ}
    (ha : 0 < a) (hn : N=p^a*D) (hpd : ¬p ∣ D) (hh : 0 < h) (hz : z ≠ 0)
    (hlift : ∀ (g : ℕ), 0 < g → ∀ Y : K[X], Y.coeff 0=z →
      ∃ U V : K[X][X], X ∣ U.coeff 0 ∧ X ∣ V.coeff 0 ∧
        X^(2*(g*h)) ∣ U*V - (-(C X + Y.map C)^N + C (C (z^N)) +
          X^(g*h)*(C X + Y.map C)^(N+1))) : False := by
  let P := p^a
  have heq : P = p^a := rfl
  have hP : 0 < P := pow_pos hp.out.pos _
  have hu : slopeUnit z D P ≠ 0 := mul_ne_zero (mt (CharP.cast_eq_zero_iff K p D).mp hpd)
    (pow_ne_zero _ (pow_ne_zero _ hz))
  let c := z^N / slopeUnit z D P
  have hc : c ≠ 0 := div_ne_zero (pow_ne_zero _ hz) hu
  have hc' : slopeUnit z D P * c = z^N := mul_div_cancel₀ _ hu
  obtain ⟨g,hg,Y,d,m,hy,hd,hm,hm2,hmp,hpm,hy'⟩ := approximation_exists ha heq hh hz hc
  obtain ⟨U,V,hux,hvx,hdiv⟩ := hlift g hg Y hy
  have hH := Nat.mul_pos hg hh
  obtain ⟨W,S,T,hshape⟩ := lifted_shape heq hn hm hc' hy' hdiv
  have hinit := lifted_initial hH hy hdiv
  obtain ⟨hneq,hmul⟩ := top_multiplicity heq hn hu
  rw [← hinit] at hneq hmul
  exact no_common_prime_curve prime_X hP
    ((hp.out.coprime_iff_not_dvd.mpr hpm).pow_left a) hneq hmul
    (fun k r hk hlt => edge_gap hH hP hm hm2 hmp hlt hk hshape)
    (edge_end (mul_ne_zero hu hd) hP hm2 hshape) hux hvx

#print axioms curve_obstruction
end Trinomial.LocalBlock8
