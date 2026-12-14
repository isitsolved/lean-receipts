import LocalBlock8Gap

/-!
# Coefficient integrality for the small-root factors

For p not dividing d the contracted residue polynomial has coprime
factors. This also applies to wild slopes (p dividing e). It implies the
integrality of each coefficient in every residue class modulo e, without
passing to a splitting field.
-/

noncomputable section
open Polynomial
namespace Trinomial.LocalBlock8

variable {p e h i j u v d w x y : ℕ} {s : ℤ} {A B F : ℤ[X]}

lemma weight_constant [hp : Fact p.Prime] (e : ℕ)
    (hA0 : (A.coeff 0).natAbs = p^(h*u)) :
    A.coeff 0 ≠ 0 ∧ wt p e h 0 (A.coeff 0) = e*(h*u) := by
  constructor
  · intro hz
    rw [hz, Int.natAbs_zero] at hA0
    exact (pow_ne_zero _ hp.out.ne_zero) hA0.symm
  · unfold wt
    change h*0 + e*padicValNat p (A.coeff 0).natAbs = _
    simp [hA0]

lemma trinomial [hp : Fact p.Prime] (hs : s=1 ∨ s= -1)
    (he : 0 < e) (hh : 0 < h) (hd : 0 < d)
    (hf : F = X^(e*d+1)-X^(e*d)-C (s*(p:ℤ)^(h*d))) :
    Lower p e h (e*(h*d)) F ∧
    form p e h (e*(h*d)) F = -X^(e*d) - C (s : ZMod p) ∧
    ∀ k, ¬ Good e h k → form p e h (e*(h*d)+k) F = 0 := by
  have hn := Nat.mul_pos he hd
  have hv : padicValInt p (-(s*(p:ℤ)^(h*d))) = h*d := by
    change padicValNat p (-(s*(p:ℤ)^(h*d))).natAbs = h*d
    rcases hs with rfl | rfl <;> simp
  have hw0 : wt p e h 0 (-(s*(p:ℤ)^(h*d))) = e*(h*d) := by simp [wt, hv]
  have hw1 : wt p e h (e*d) (-1) = e*(h*d) := by
    have ha : padicValInt p (-1) = 0 := by change padicValNat p (-1:ℤ).natAbs = 0; simp
    rw [wt, ha]
    ring
  have hw2 : wt p e h (e*d+1) 1 = e*(h*d)+h := by
    rw [wt, padicValInt.one]
    ring
  have coeff_F (i : ℕ) : F.coeff i =
      (if i = e*d+1 then 1 else 0) - (if i = e*d then 1 else 0) -
        (if i=0 then s*(p:ℤ)^(h*d) else 0) := by
    rw [hf, coeff_sub, coeff_sub, coeff_C, coeff_X_pow, coeff_X_pow]
  have hc0 : F.coeff 0 = -(s*(p:ℤ)^(h*d)) := by
    simp [coeff_F, Ne.symm hn.ne']
  have hc1 : F.coeff (e*d) = -1 := by
    simp [coeff_F, hn.ne']
  have hc2 : F.coeff (e*d+1) = 1 := by
    simp [coeff_F]
  have hrest (i : ℕ) (h0 : i ≠ 0) (h1 : i ≠ e*d) (h2 : i ≠ e*d+1) : F.coeff i = 0 := by
    simp [coeff_F, h0, h1, h2]
  have hweights (i : ℕ) (hi : F.coeff i ≠ 0) :
      wt p e h i (F.coeff i) = e*(h*d) ∨ wt p e h i (F.coeff i) = e*(h*d)+h := by
    by_cases h0 : i = 0
    · exact Or.inl (by rw [h0, hc0, hw0])
    by_cases h1 : i = e*d
    · exact Or.inl (by rw [h1, hc1, hw1])
    by_cases h2 : i = e*d+1
    · exact Or.inr (by rw [h2, hc2, hw2])
    exact (hi (hrest i h0 h1 h2)).elim
  refine ⟨fun i hi => by have := hweights i hi; omega, ?_, ?_⟩
  · ext i
    rw [coeff_form, coeff_sub, coeff_neg, coeff_X_pow, coeff_C]
    by_cases h0 : i = 0
    · rw [h0, hc0, part, if_pos hw0, digit, hv, ← neg_mul,
        Int.mul_ediv_cancel _ (ppow_ne _)]
      simp [Ne.symm hn.ne']
    by_cases h1 : i = e*d
    · rw [h1, hc1, part, if_pos hw1]
      have ha : padicValInt p (-1) = 0 := by change padicValNat p (-1:ℤ).natAbs = 0; simp
      simp [digit, ha, hn.ne']
    by_cases h2 : i = e*d+1
    · rw [if_neg h1, if_neg h0, h2, hc2, part, hw2, if_neg (by omega)]
      simp
    simp [hrest i h0 h1 h2, h0, h1]
  · intro k hk
    by_contra hn
    obtain ⟨i,hi,hi'⟩ := coeff_nonzero_of_form_ne hn
    apply hk
    rcases hweights i hi with hiw | hiw
    · rw [show k = 0 by omega]
      exact good_zero
    · exact ⟨1,0,by simp; omega⟩

lemma expand_contract_form [Fact p.Prime] (he : 0 < e) (hcop : e.Coprime h) :
    expand (ZMod p) e (contract e (form p e h (e*x) A)) = form p e h (e*x) A := by
  ext i
  rw [coeff_expand he]
  by_cases hd : e ∣ i
  · rw [if_pos hd, coeff_contract he.ne', Nat.div_mul_cancel hd]
  rw [if_neg hd, coeff_form]
  symm
  by_contra hn
  have hw := (part_ne_iff.mp hn).2
  unfold wt at hw
  have hm : h*i % e = 0 := by
    simpa only [Nat.add_mul_mod_self_left, Nat.mul_mod_right] using
      congrArg (fun n => n % e) hw
  exact hd (hcop.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero hm))

lemma form_coprime [Fact p.Prime] (he : 0 < e) (hcop : e.Coprime h) (ht : ¬ p ∣ d)
    (hs : s=1 ∨ s= -1)
    (hfg : form p e h (e*x) A * form p e h (e*y) B = -X^(e*d) - C (s : ZMod p)) :
    IsCoprime (form p e h (e*x) A) (form p e h (e*y) B) := by
  let P := form p e h (e*x) A
  let Q := form p e h (e*y) B
  have hx : expand (ZMod p) e (contract e P) = P := expand_contract_form he hcop
  have hy : expand (ZMod p) e (contract e Q) = Q := expand_contract_form he hcop
  have hPQ : -(contract e P) * contract e Q = X^d - C (-(s : ZMod p)) := by
    apply expand_injective he
    rw [map_mul, map_neg, hx, hy, map_sub, map_pow, expand_X, expand_C, ← pow_mul,
      neg_mul, show P*Q = _ from hfg, map_neg]
    ring
  have hdz : (d : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff d p).mp ht
  have hsz : -(s : ZMod p) ≠ 0 := by rcases hs with rfl | rfl <;> simp
  have hsep : (-(contract e P) * contract e Q).Separable := by
    rw [hPQ]
    exact separable_X_pow_sub_C _ hdz hsz
  have hc := ((IsCoprime.neg_left_iff _ _).mp hsep.isCoprime).map
    (expand (ZMod p) e).toRingHom
  change IsCoprime (expand (ZMod p) e (contract e P)) (expand (ZMod p) e (contract e Q)) at hc
  rwa [hx,hy] at hc

/-- The coefficient bound requires only that the leading term of A lies on
the initial edge. No degree or leading coefficient assumption on B is needed. -/
theorem divisibility_of_constant_terms {p d e h u v : ℕ} {s : ℤ} {A B : ℤ[X]}
    (hp : p.Prime) (hs : s=1 ∨ s= -1) (he : 0 < e) (hh : 0 < h)
    (hcop : e.Coprime h) (ht : ¬ p ∣ d) (hd : d=u+v)
    (hA : A.Monic) (hda : A.natDegree = e*u)
    (hA0 : (A.coeff 0).natAbs = p^(h*u)) (hB0 : (B.coeff 0).natAbs = p^(h*v))
    (hab : A*B = X^(e*d+1)-X^(e*d)-C (s*(p:ℤ)^(h*d))) :
    (∀ i, (p:ℤ)^(h*(u-i/e)) ∣ A.coeff i) ∧ (∀ i, (p:ℤ)^(h*(v-i/e)) ∣ B.coeff i) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hdpos : 0 < d := Nat.pos_of_ne_zero (fun hz => ht (hz ▸ dvd_zero _))
  obtain ⟨hl,hf,hg⟩ := trinomial hs he hh hdpos hab
  have hw : e*(h*d) = e*(h*u)+e*(h*v) := by rw [hd]; ring
  rw [hw] at hl hf hg
  obtain ⟨ha,ha'⟩ := weight_constant e hA0
  obtain ⟨hb,hb'⟩ := weight_constant e hB0
  obtain ⟨hx,hy⟩ := min_unique he ha'.symm hb'.symm ha hb hl
  rw [form_mul he hx hy] at hf
  have hc := form_coprime he hcop ht hs hf
  have htop : (form p e h (e*(h*u)) A).coeff A.natDegree ≠ 0 := by
    rw [coeff_form, hA.coeff_natDegree, hda]
    exact part_ne_iff.mpr ⟨one_ne_zero, by rw [wt, padicValInt.one]; ring⟩
  have hgap := no_gap he hx hy hc htop hg
  exact ⟨divisibility_of_no_gap he hcop hx (fun k hk => (hgap k hk).1),
    divisibility_of_no_gap he hcop hy (fun k hk => (hgap k hk).2)⟩

/-- The version with degree and constant term data for both monic factors. -/
theorem divisibility {p d e h u v : ℕ} {s : ℤ} {A B : ℤ[X]}
    (hp : p.Prime) (hs : s=1 ∨ s= -1) (he : 1 < e) (hh : 0 < h)
    (hcop : e.Coprime h) (ht : ¬ p ∣ d) (hd : d=u+v) (_hu : 0 < u) (_hv : 0 < v)
    (hA : A.Monic) (_hB : B.Monic) (hda : A.natDegree = e*u) (_hdb : B.natDegree = e*v+1)
    (hA0 : (A.coeff 0).natAbs = p^(h*u)) (hB0 : (B.coeff 0).natAbs = p^(h*v))
    (hab : A*B = X^(e*d+1)-X^(e*d)-C (s*(p:ℤ)^(h*d))) :
    (∀ i, (p:ℤ)^(h*(u-i/e)) ∣ A.coeff i) ∧ (∀ i, (p:ℤ)^(h*(v-i/e)) ∣ B.coeff i) :=
  divisibility_of_constant_terms hp hs (by omega) hh hcop ht hd hA hda hA0 hB0 hab

#print axioms divisibility

end Trinomial.LocalBlock8

