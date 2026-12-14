import LocalBlock8Wide
import LocalBlock8Full

/-!
# Integral blocks at odd primes for 3h ≤ 2e

Retaining the whole truncation through weighted degree e-1 allows a shorter
precision bound on the translated edge when the p-part is at least three.
-/

noncomputable section
open Polynomial
namespace Trinomial.LocalBlock8
variable {p d e h u v x y : ℕ} {s : ℤ} {A B : ℤ[X]}

/-- The polynomial substitution retains precision ge for any h < e. -/
lemma lifted_product_wide {K : Type} [Field K] [Algebra (ZMod p) K] {z : K}
    {g : ℕ} [Fact p.Prime] (hg : 0<g) (he : h < e) (hh : 0<h) (hd : 0<d)
    (hs : s=1 ∨ s= -1) (hxy : x+y=e*(h*d))
    (hx : Lower p e h x A) (hy : Lower p e h y B)
    (hab : A*B = X^(e*d+1)-X^(e*d)-C (s*(p:ℤ)^(h*d)))
    (hzA : ((form p e h x A).map (algebraMap (ZMod p) K)).IsRoot z)
    (hzB : ((form p e h y B).map (algebraMap (ZMod p) K)).IsRoot z)
    (Y : K[X]) (hy0 : Y.coeff 0=z) :
    ∃ U V : K[X][X], X ∣ U.coeff 0 ∧ X ∣ V.coeff 0 ∧
      X^(g*e) ∣ U*V - (-(C X + Y.map C)^(e*d) - C (C (s:K)) +
        X^(g*h)*(C X + Y.map C)^(e*d+1)) := by
  refine ⟨bivMap p g Y (packet p e h x A),bivMap p g Y (packet p e h y B),
    biv_at_root hg (hh.trans he) hzA Y hy0,biv_at_root hg (hh.trans he) hzB Y hy0,?_⟩
  have ht := map_dvd (bivMap p g Y) (packet_product he hh hd hs hxy hx hy hab)
  simp only [_root_.map_pow,bivMap_X,← pow_mul,_root_.map_sub,_root_.map_mul,_root_.map_add,
    bivMap_C,_root_.map_neg,bivInner_X,bivInner_C] at ht
  rwa [mul_comm ((C X + Y.map C)^(e*d+1))] at ht

lemma coprime_translated_odd [hp : Fact p.Prime] (hp3 : 3 ≤ p) (hs : s=1 ∨ s= -1)
    (he : 3*h ≤ 2*e) (hh : 0<h) (hd : 0<d) (hpd : p ∣ d)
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
  apply curve_obstruction_wide ha hN hpD hh hp3 he hz'
  intro g hg Y hy0
  have heq : z^(e*d) = -(s:K) := by
    rw [← neg_neg (z^(e*d)), sub_eq_zero.mp hzero]
  rw [heq, map_neg, map_neg, ← sub_eq_add_neg]
  exact lifted_product_wide hg (by omega) hh hd hs hxy hx hy hab hza' hzb' Y hy0

/-- Full block integrality for odd primes at slope at most two thirds. -/
theorem full_divisibility_odd (hp : p.Prime) (hp3 : 3 ≤ p) (hs : s=1 ∨ s= -1) (he : 3*h ≤ 2*e) (hh : 0<h)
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
  · exact coprime_translated_odd hp3 hs he hh hdpos hpd hw.symm hx hy hab
  rw [form_mul he' hx hy] at hf
  exact form_coprime he' hcop hpd hs hf

#print axioms lifted_product_wide
#print axioms coprime_translated_odd
#print axioms full_divisibility_odd
end Trinomial.LocalBlock8
