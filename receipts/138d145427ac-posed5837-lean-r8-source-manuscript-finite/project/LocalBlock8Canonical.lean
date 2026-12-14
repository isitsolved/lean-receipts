import LocalBlock8Full

/-! Canonical form of the local conclusion with the exact p-part of d.
In particular, the block size used below is fixed by the exponents and
the prime, independently of the chosen integral factorization. -/
noncomputable section
open Polynomial
namespace Trinomial.LocalBlock8
variable {p d e h u v a L : ℕ} {s : ℤ} {A B : ℤ[X]}

/-- Use a prescribed factorization d = L p^a. The conditions on the degree
and leading coefficient of B, and positivity of u and v, are unnecessary. -/
theorem canonical_divisibility (hp : p.Prime) (hs : s=1 ∨ s= -1)
    (he : 2*h ≤ e) (hh : 0<h) (hcop : e.Coprime h)
    (hd : d=u+v) (hpow : d=L*p^a) (hpl : ¬p ∣ L)
    (hA : A.Monic) (hda : A.natDegree=e*u)
    (hA0 : (A.coeff 0).natAbs=p^(h*u)) (hB0 : (B.coeff 0).natAbs=p^(h*v))
    (hab : A*B = X^(e*d+1)-X^(e*d)-C (s*(p:ℤ)^(h*d))) :
    p^a ∣ u ∧ p^a ∣ v ∧
    (∀ i, (p:ℤ)^((h*p^a)*(u/p^a-i/(e*p^a))) ∣ A.coeff i) ∧
    (∀ i, (p:ℤ)^((h*p^a)*(v/p^a-i/(e*p^a))) ∣ B.coeff i) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hpos := pow_pos hp.pos a
  have hL : 0<L := Nat.pos_of_ne_zero (fun hz => hpl (hz ▸ dvd_zero _))
  have hdpos : 0 < d := hpow.symm ▸ Nat.mul_pos hL hpos
  have he' : 0 < e := by omega
  obtain ⟨hl,hf,_⟩ := trinomial hs he' hh hdpos hab
  have hw : e*(h*d) = e*(h*u)+e*(h*v) := by rw [hd]; ring
  rw [hw] at hl hf
  obtain ⟨ha,ha'⟩ := weight_constant e hA0
  obtain ⟨hb,hb'⟩ := weight_constant e hB0
  obtain ⟨hx,hy⟩ := min_unique he' ha'.symm hb'.symm ha hb hl
  rw [form_mul he' hx hy] at hf
  have hc : IsCoprime (form p e h (e*(h*u)) A) (form p e h (e*(h*v)) B) := by
    by_cases hpd : p ∣ d
    · exact coprime_translated hs he hh hdpos hpd hw.symm hx hy hab
    exact form_coprime he' hcop hpd hs hf
  obtain ⟨hru,hrv,hsa,hsb⟩ := supported_counts he' hcop hpow hd hA hda hc hf
  exact ⟨hru,hrv,
    residue_divisibility hp hs he' hh hpos hru hrv hd hdpos hA hda hA0 hB0 hab hc hsa hsb⟩

/-- The canonical block parameter is exactly p raised to v_p(d). -/
theorem padic_block_divisibility (hp : p.Prime) (hs : s=1 ∨ s= -1)
    (he : 2*h ≤ e) (hh : 0<h) (hcop : e.Coprime h) (hd : d=u+v) (hdpos : 0 < d)
    (hA : A.Monic) (hda : A.natDegree=e*u)
    (hA0 : (A.coeff 0).natAbs=p^(h*u)) (hB0 : (B.coeff 0).natAbs=p^(h*v))
    (hab : A*B = X^(e*d+1)-X^(e*d)-C (s*(p:ℤ)^(h*d))) :
    let P := p ^ padicValNat p d
    ¬p ∣ d/P ∧ P ∣ u ∧ P ∣ v ∧
    (∀ i, (p:ℤ)^((h*P)*(u/P-i/(e*P))) ∣ A.coeff i) ∧
    (∀ i, (p:ℤ)^((h*P)*(v/P-i/(e*P))) ∣ B.coeff i) := by
  dsimp only
  rw [← Nat.factorization_def d hp]
  have hl := Nat.not_dvd_ordCompl hp hdpos.ne'
  have hd' : d = d / p^d.factorization p * p^d.factorization p :=
    (Nat.div_mul_cancel (Nat.ordProj_dvd d p)).symm
  exact ⟨hl,canonical_divisibility hp hs he hh hcop hd hd' hl hA hda hA0 hB0 hab⟩

#print axioms canonical_divisibility
#print axioms padic_block_divisibility
end Trinomial.LocalBlock8
