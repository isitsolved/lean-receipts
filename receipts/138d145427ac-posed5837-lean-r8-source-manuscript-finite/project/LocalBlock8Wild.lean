import LocalBlock8Support
import RieszOrder8Gap

/-! Recombine the full residue support and the integral coefficient bounds. -/
noncomputable section
open Polynomial
namespace Trinomial.LocalBlock8
variable {p d e h u v : ℕ} {s : ℤ} {A B : ℤ[X]}

/-- The residue-support and divisibility argument needs only coprimeness
of the initial factors, irrespective of which Newton polygon proves it. -/
lemma blocks_of_coprime (hp : p.Prime) (hs : s=1 ∨ s= -1) (he : 0<e) (hh : 0<h)
    (hcop : e.Coprime h) (hd : d=u+v) (hdpos : 0<d)
    (hA : A.Monic) (hda : A.natDegree=e*u)
    (hA0 : (A.coeff 0).natAbs=p^(h*u)) (hB0 : (B.coeff 0).natAbs=p^(h*v))
    (hab : A*B = X^(e*d+1)-X^(e*d)-C (s*(p:ℤ)^(h*d)))
    (hc : IsCoprime (form p e h (e*(h*u)) A) (form p e h (e*(h*v)) B)) :
    ∃ P L u' v' : ℕ, 0<P ∧ d=L*P ∧ u=u'*P ∧ v=v'*P ∧ ¬p∣L ∧
      (∀ i, (p:ℤ)^((h*P)*(u'-i/(e*P))) ∣ A.coeff i) ∧
      (∀ i, (p:ℤ)^((h*P)*(v'-i/(e*P))) ∣ B.coeff i) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,L,hpl,hpow⟩ := Nat.exists_eq_pow_mul_and_not_dvd hdpos.ne' p hp.ne_one
  rw [mul_comm] at hpow
  have hpos := pow_pos hp.pos a
  obtain ⟨hl,hf,_⟩ := trinomial hs he hh hdpos hab
  have hw : e*(h*d) = e*(h*u)+e*(h*v) := by rw [hd]; ring
  rw [hw] at hl hf
  obtain ⟨ha,ha'⟩ := weight_constant e hA0
  obtain ⟨hb,hb'⟩ := weight_constant e hB0
  obtain ⟨hx,hy⟩ := min_unique he ha'.symm hb'.symm ha hb hl
  rw [form_mul he hx hy] at hf
  obtain ⟨hru,hrv,hsa,hsb⟩ := supported_counts he hcop hpow hd hA hda hc hf
  exact ⟨p^a,L,u/p^a,v/p^a,hpos,hpow,(Nat.div_mul_cancel hru).symm,
    (Nat.div_mul_cancel hrv).symm,hpl,
    residue_divisibility hp hs he hh hpos hru hrv hd hdpos hA hda hA0 hB0 hab hc hsa hsb⟩

theorem wild_divisibility (hp : p.Prime) (hs : s=1 ∨ s= -1) (he : h < e) (hh : 0<h)
    (hcop : e.Coprime h) (hph : ¬ p ∣ h) (hd : d=u+v) (hu : 0<u) (_hv : 0<v)
    (hA : A.Monic) (_hB : B.Monic) (hda : A.natDegree=e*u) (_hdb : B.natDegree=e*v+1)
    (hA0 : (A.coeff 0).natAbs=p^(h*u)) (hB0 : (B.coeff 0).natAbs=p^(h*v))
    (hab : A*B = X^(e*d+1)-X^(e*d)-C (s*(p:ℤ)^(h*d))) :
    ∃ P L u' v' : ℕ, 0<P ∧ d=L*P ∧ u=u'*P ∧ v=v'*P ∧ ¬p∣L ∧
      (∀ i, (p:ℤ)^((h*P)*(u'-i/(e*P))) ∣ A.coeff i) ∧
      (∀ i, (p:ℤ)^((h*P)*(v'-i/(e*P))) ∣ B.coeff i) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hdpos : 0 < d := by omega
  have he' := hh.trans he
  apply blocks_of_coprime hp hs he' hh hcop hd hdpos hA hda hA0 hB0 hab
  obtain ⟨hl,_,_⟩ := trinomial hs he' hh hdpos hab
  have hw : e*(h*d) = e*(h*u)+e*(h*v) := by rw [hd]; ring
  rw [hw] at hl
  obtain ⟨ha,ha'⟩ := weight_constant e hA0
  obtain ⟨hb,hb'⟩ := weight_constant e hB0
  obtain ⟨hx,hy⟩ := min_unique he' ha'.symm hb'.symm ha hb hl
  exact coprime_initial hs he hh hdpos hph hw.symm hx hy hab

#print axioms wild_divisibility
end Trinomial.LocalBlock8
