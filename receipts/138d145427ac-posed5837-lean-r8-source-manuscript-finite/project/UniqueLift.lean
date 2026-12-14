import GeneralCoprime

/-!
Uniqueness of a lifted coprime factorization of a polynomial over ℤ.
There is no assumption of monicity or a degree bound on the second factor.
The argument needs no existence theorem for lifts.
-/

noncomputable section
open Polynomial
namespace Trinomial.Lifting

variable {p a : ℕ} [Fact p.Prime] {A B R S : ℤ[X]}

private lemma lift_next {U V : ℤ[X]} (ha : A.Monic) (hr : R.Monic)
    (har : A.map (red p) = R.map (red p)) (hbs : B.map (red p) = S.map (red p))
    (hc : IsCoprime (A.map (red p)) (B.map (red p)))
    (hu : A-R = C ((p:ℤ)^a)*U) (hv : B-S = C ((p:ℤ)^a)*V)
    (hp : C ((p:ℤ)^(a+1)) ∣ A*B - R*S) : C (p:ℤ) ∣ U ∧ C (p:ℤ) ∣ V := by
  have hpa := pow_ne_zero a (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  obtain ⟨W,hw⟩ := hp
  rw [pow_succ,map_mul] at hw
  have eq : U*S + A*V = C (p:ℤ)*W := by
    apply mul_left_cancel₀ (C_ne_zero.mpr hpa)
    linear_combination hw - S*hu - A*hv
  have eqp := congrArg (Polynomial.map (red p)) eq
  simp only [Polynomial.map_add, Polynomial.map_mul, map_C, red_p, C_0,zero_mul,← hbs] at eqp
  have hd : A.map (red p) ∣ U.map (red p) :=
    hc.dvd_of_dvd_mul_right ((dvd_add_left (dvd_mul_right _ _)).mp
      (show A.map (red p) ∣ U.map (red p) * B.map (red p) + A.map (red p)*V.map (red p)
        from eqp.symm ▸ dvd_zero _))
  have hzero : U.map (red p) = 0 := by
    by_contra hn
    have hdeg : A.degree = R.degree := by
      rw [← ha.degree_map (red p),← hr.degree_map (red p),har]
    have hlt := degree_sub_lt_left hdeg ha.ne_zero (ha.leadingCoeff.trans hr.leadingCoeff.symm)
    rw [hu,degree_C_mul hpa] at hlt
    have hle := degree_le_of_dvd hd hn
    rw [ha.degree_map] at hle
    exact hlt.not_ge (hle.trans degree_map_le)
  rw [hzero,zero_mul,zero_add] at eqp
  exact ⟨ker_red hzero,ker_red ((mul_eq_zero.mp eqp).resolve_left (ha.map _).ne_zero)⟩

/-- Both factors are unique modulo p^a among lifts with fixed reductions,
provided the first factors are monic and the reductions are coprime. -/
theorem unique_factor_lift_pair (ha : A.Monic) (hr : R.Monic)
    (har : A.map (red p) = R.map (red p)) (hbs : B.map (red p) = S.map (red p))
    (hc : IsCoprime (A.map (red p)) (B.map (red p)))
    (hp : C ((p:ℤ)^a) ∣ A*B - R*S) :
    C ((p:ℤ)^a) ∣ A-R ∧ C ((p:ℤ)^a) ∣ B-S := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hprev : C ((p:ℤ)^a) ∣ A*B - R*S :=
      dvd_trans (show C ((p:ℤ)^a) ∣ C ((p:ℤ)^(a+1)) by
        rw [pow_succ,map_mul]; exact dvd_mul_right _ _) hp
    obtain ⟨⟨U,hu⟩,⟨V,hv⟩⟩ := ih hprev
    obtain ⟨⟨U',hu'⟩,⟨V',hv'⟩⟩ := lift_next ha hr har hbs hc hu hv hp
    rw [pow_succ,map_mul,hu,hv,hu',hv',← mul_assoc,← mul_assoc]
    exact ⟨dvd_mul_right _ _,dvd_mul_right _ _⟩

theorem unique_factor_lift (ha : A.Monic) (hr : R.Monic)
    (har : A.map (red p) = R.map (red p)) (hbs : B.map (red p) = S.map (red p))
    (hc : IsCoprime (A.map (red p)) (B.map (red p)))
    (hp : C ((p:ℤ)^a) ∣ A*B - R*S) : C ((p:ℤ)^a) ∣ A-R :=
  (unique_factor_lift_pair ha hr har hbs hc hp).1

#print axioms unique_factor_lift_pair
#print axioms unique_factor_lift
end Trinomial.Lifting
