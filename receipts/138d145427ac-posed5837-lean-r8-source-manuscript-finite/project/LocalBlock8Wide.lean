import LocalBlock8Bivar

/-! §3. For odd p the translated Newton edge occurs strictly before
3H/2. It is enough to know the product modulo X^(g*e) when 3h ≤ 2e.
We compute the edge on the exact target, then transfer only the
coefficients through that edge to the proposed factorization. -/
noncomputable section
open Polynomial Finset
namespace Trinomial.LocalBlock8
variable {p a P H D N m : ℕ} {K : Type*} [Field K]
  [hp : Fact p.Prime] [CharP K p] {z : K}

lemma odd_edge_lt {t : ℕ} (hP : 3 ≤ P) (hmp : m*(P-1) < H*P)
    (ht : 3*H ≤ 2*t) : m < t := by
  by_cases h : m < H
  · omega
  have hel := Nat.mul_le_mul_right P (Nat.le_of_not_gt h)
  have hm := Nat.mul_le_mul_left (m-H) hP
  rw [Nat.sub_mul m H P] at hm
  rw [Nat.mul_sub,Nat.mul_one] at hmp
  omega

lemma curve_obstruction_wide [IsAlgClosed K] {h e : ℕ}
    (ha : 0 < a) (hn : N=p^a*D) (hpd : ¬p ∣ D) (hh : 0 < h)
    (hp3 : 3 ≤ p) (he : 3*h ≤ 2*e) (hz : z ≠ 0)
    (hlift : ∀ (g : ℕ), 0 < g → ∀ Y : K[X], Y.coeff 0=z →
      ∃ U V : K[X][X], X ∣ U.coeff 0 ∧ X ∣ V.coeff 0 ∧
        X^(g*e) ∣ U*V - (-(C X + Y.map C)^N + C (C (z^N)) +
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
  have hP3 : 3 ≤ P := hp3.trans (Nat.le_self_pow ha.ne' p)
  have hmge : m < g*e := odd_edge_lt hP3 hmp (by
    rw [mul_left_comm 3 g h,mul_left_comm 2 g e]
    exact Nat.mul_le_mul_left g he)
  let R : K[X][X] := -(C X + Y.map C)^N + C (C (z^N)) +
    X^(g*h)*(C X + Y.map C)^(N+1)
  have hcoeff (k : ℕ) (hk : k ≤ m) : (U*V).coeff k = ((1:K[X][X])*R).coeff k := by
    rw [one_mul]
    have ht := X_pow_dvd_iff.mp hdiv k (lt_of_le_of_lt hk hmge)
    rw [coeff_sub,sub_eq_zero] at ht
    exact ht
  have hexact : X^(2*(g*h)) ∣ (1:K[X][X])*R - R := by simp
  obtain ⟨W,S,T,hshape⟩ := lifted_shape heq hn hm hc' hy' hexact
  have hinit := lifted_initial hH hy hexact
  have hzero := hcoeff 0 (Nat.zero_le _)
  simp only [← constantCoeff_apply,_root_.map_mul] at hzero
  simp only [constantCoeff_apply] at hzero
  obtain ⟨hneq,hmul⟩ := top_multiplicity heq hn hu
  rw [← hinit,← hzero] at hneq hmul
  refine no_common_prime_curve prime_X hP
    ((hp.out.coprime_iff_not_dvd.mpr hpm).pow_left a) hneq hmul ?_ ?_ hux hvx
  · intro k r hk hlt
    rw [← coeff_mul,hcoeff k hk.le,coeff_mul]
    exact edge_gap hH hP hm hm2 hmp hlt hk hshape
  · rw [← coeff_mul,hcoeff m le_rfl,coeff_mul]
    exact edge_end (mul_ne_zero hu hd) hP hm2 hshape

#print axioms curve_obstruction_wide
end Trinomial.LocalBlock8


