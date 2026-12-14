import LocalBlock8Bivar
import LocalBlock8Wild
import RieszOrder8Bivar

/-!
# Full coefficient integrality at small slope

Even when p divides both d and h the initial factors are coprime: a common
root over the algebraic closure would survive a truncated substitution and
contradict the primitive translated edge. This avoids factorization over a
local field and does not require a coefficient-lifting hypothesis.
-/
noncomputable section
open Polynomial
namespace Trinomial.LocalBlock8
variable {p d e h u v x y : ℕ} {s : ℤ} {A B : ℤ[X]}

lemma coprime_translated [hp : Fact p.Prime] (hs : s=1 ∨ s= -1)
    (he : 2*h ≤ e) (hh : 0<h) (hd : 0<d) (hpd : p ∣ d)
    (hxy : x+y=e*(h*d)) (hx : Lower p e h x A) (hy : Lower p e h y B)
    (hab : A*B = X^(e*d+1)-X^(e*d)-C (s*(p:ℤ)^(h*d))) :
    IsCoprime (form p e h x A) (form p e h y B) := by
  have he' : 0 < e := by omega
  have hn := Nat.mul_pos he' hd
  obtain ⟨a,D,hpD,hN⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.out.ne_one
  have ha : 0 < a := by
    by_contra! hz
    rw [show a=0 by omega, pow_zero, one_mul] at hN
    exact hpD (hN ▸ dvd_mul_of_dvd_right hpd e)
  let K := AlgebraicClosure (ZMod p)
  let _ : CharP K p := inferInstanceAs (CharP (AlgebraicClosure (ZMod p)) p)
  apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed (ZMod p) K _ _).mpr
  intro z
  by_contra! hz
  obtain ⟨hza,hzb⟩ := hz
  have hf := (trinomial hs he' hh hd hab).2.1
  rw [← hxy, form_mul he' hx hy] at hf
  have hzero : -(z^(e*d)) - (s : K) = 0 := by
    have h := congrArg (aeval z) hf
    rw [map_mul, hza, zero_mul, map_sub, map_neg, map_pow, aeval_X, aeval_C, map_intCast] at h
    exact h.symm
  have hz' : z ≠ 0 := by
    intro h
    rw [h, zero_pow hn.ne', neg_zero, zero_sub, neg_eq_zero] at hzero
    rcases hs with rfl | rfl <;> simp at hzero
  have hza' : ((form p e h x A).map (algebraMap (ZMod p) K)).IsRoot z := by
    rw [IsRoot.def, eval_map]
    exact hza
  have hzb' : ((form p e h y B).map (algebraMap (ZMod p) K)).IsRoot z := by
    rw [IsRoot.def, eval_map]
    exact hzb
  apply curve_obstruction ha hN hpD hh hz'
  intro g hg Y hy0
  have heq : z^(e*d) = -(s:K) := by
    rw [← neg_neg (z^(e*d)), sub_eq_zero.mp hzero]
  rw [heq, map_neg, map_neg, ← sub_eq_add_neg]
  exact lifted_product hg he hh hd hs hxy hx hy hab hza' hzb' Y hy0

/-- Full block integrality, including the case of p dividing both d and h. -/
theorem full_divisibility (hp : p.Prime) (hs : s=1 ∨ s= -1) (he : 2*h ≤ e) (hh : 0<h)
    (hcop : e.Coprime h) (hd : d=u+v) (hu : 0<u) (_hv : 0<v)
    (hA : A.Monic) (_hB : B.Monic) (hda : A.natDegree=e*u) (_hdb : B.natDegree=e*v+1)
    (hA0 : (A.coeff 0).natAbs=p^(h*u)) (hB0 : (B.coeff 0).natAbs=p^(h*v))
    (hab : A*B = X^(e*d+1)-X^(e*d)-C (s*(p:ℤ)^(h*d))) :
    ∃ P L u' v' : ℕ, 0<P ∧ d=L*P ∧ u=u'*P ∧ v=v'*P ∧ ¬p∣L ∧
      (∀ i, (p:ℤ)^((h*P)*(u'-i/(e*P))) ∣ A.coeff i) ∧
      (∀ i, (p:ℤ)^((h*P)*(v'-i/(e*P))) ∣ B.coeff i) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hdpos : 0 < d := by omega
  have he' : 0 < e := by omega
  apply blocks_of_coprime hp hs he' hh hcop hd hdpos hA hda hA0 hB0 hab
  obtain ⟨hl,hf,_⟩ := trinomial hs he' hh hdpos hab
  have hw : e*(h*d) = e*(h*u)+e*(h*v) := by rw [hd]; ring
  rw [hw] at hl hf
  obtain ⟨ha,ha'⟩ := weight_constant e hA0
  obtain ⟨hb,hb'⟩ := weight_constant e hB0
  obtain ⟨hx,hy⟩ := min_unique he' ha'.symm hb'.symm ha hb hl
  by_cases hpd : p ∣ d
  · exact coprime_translated hs he hh hdpos hpd hw.symm hx hy hab
  rw [form_mul he' hx hy] at hf
  exact form_coprime he' hcop hpd hs hf

#print axioms coprime_translated
#print axioms full_divisibility
end Trinomial.LocalBlock8
