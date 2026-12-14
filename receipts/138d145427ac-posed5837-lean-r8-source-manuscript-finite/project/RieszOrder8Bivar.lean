import RieszOrder8Packet

/-! Substitution in the two-variable packet identity:
T goes to X^g in the outer variable, and the inner variable goes
to its translate by Y. The two initial roots become zeros of the
constant terms and the product error has order at least 2*g*h. -/
noncomputable section
open Polynomial
namespace Trinomial.LocalBlock8
variable {p e h d x y g : ℕ} {s : ℤ} {A B : ℤ[X]}
  {K : Type} [Field K] [Algebra (ZMod p) K] {z : K}

def bivConst (p : ℕ) (K : Type) [Field K] [Algebra (ZMod p) K] :
    ZMod p →+* K[X][X] :=
  C.comp (C.comp (algebraMap (ZMod p) K))

def bivInner (p : ℕ) [Algebra (ZMod p) K] (Y : K[X]) :
    (ZMod p)[X] →+* K[X][X] :=
  eval₂RingHom (bivConst p K) (C X + Y.map C)

def bivMap (p g : ℕ) [Algebra (ZMod p) K] (Y : K[X]) :
    (ZMod p)[X][X] →+* K[X][X] :=
  eval₂RingHom (bivInner p Y) (X^g)

lemma bivMap_X (Y : K[X]) : bivMap p g Y X = X^g := by
  rw [bivMap,coe_eval₂RingHom,eval₂_X]

lemma bivMap_C (Y : K[X]) (P : (ZMod p)[X]) : bivMap p g Y (C P) = bivInner p Y P := by
  rw [bivMap,coe_eval₂RingHom,eval₂_C]

lemma bivInner_X (Y : K[X]) : bivInner p Y X = C X + Y.map C := by
  rw [bivInner,coe_eval₂RingHom,eval₂_X]

lemma bivInner_C (Y : K[X]) (s : ℤ) : bivInner p Y (C (s:ZMod p)) = C (C (s:K)) := by
  rw [bivInner,coe_eval₂RingHom,eval₂_C,bivConst,RingHom.comp_apply,RingHom.comp_apply,map_intCast]

lemma biv_at_root (hg : 0<g) (he : 0<e)
    (hz : ((form p e h x A).map (algebraMap (ZMod p) K)).IsRoot z)
    (Y : K[X]) (hy0 : Y.coeff 0=z) :
    X ∣ (bivMap p g Y (packet p e h x A)).coeff 0 := by
  let ev : K[X][X] →+* K := constantCoeff.comp constantCoeff
  have evX : ev X = 0 := by simp [ev,constantCoeff_apply]
  have evY : ev (C X + Y.map C) = z := by
    simp [ev,constantCoeff_apply,coeff_map,hy0]
  have evC : ev.comp (bivConst p K) = algebraMap (ZMod p) K := by
    ext a
    simp [ev,bivConst,constantCoeff_apply]
  rw [X_dvd_iff]
  change ev (bivMap p g Y (packet p e h x A)) = 0
  rw [bivMap,coe_eval₂RingHom,hom_eval₂,_root_.map_pow,evX,zero_pow hg.ne',
    eval₂_at_zero,coeff_packet he,Nat.add_zero,RingHom.comp_apply,
    bivInner,coe_eval₂RingHom,hom_eval₂,evC,evY,← eval_map]
  exact hz

theorem lifted_product [Fact p.Prime] (hg : 0<g) (he : 2*h ≤ e) (hh : 0<h) (hd : 0<d)
    (hs : s=1 ∨ s= -1) (hxy : x+y=e*(h*d))
    (hx : Lower p e h x A) (hy : Lower p e h y B)
    (hab : A*B = X^(e*d+1)-X^(e*d)-C (s*(p:ℤ)^(h*d)))
    (hzA : ((form p e h x A).map (algebraMap (ZMod p) K)).IsRoot z)
    (hzB : ((form p e h y B).map (algebraMap (ZMod p) K)).IsRoot z)
    (Y : K[X]) (hy0 : Y.coeff 0=z) :
    ∃ U V : K[X][X], X ∣ U.coeff 0 ∧ X ∣ V.coeff 0 ∧
      X^(2*(g*h)) ∣ U*V - (-(C X + Y.map C)^(e*d) - C (C (s:K)) +
        X^(g*h)*(C X + Y.map C)^(e*d+1)) := by
  refine ⟨bivMap p g Y (packet p e h x A),bivMap p g Y (packet p e h y B),
    biv_at_root hg (by omega) hzA Y hy0,biv_at_root hg (by omega) hzB Y hy0,?_⟩
  have ht := map_dvd (bivMap p g Y) (packet_product (by omega) hh hd hs hxy hx hy hab)
  simp only [_root_.map_pow,bivMap_X,← pow_mul,_root_.map_sub,_root_.map_mul,_root_.map_add,
    bivMap_C,_root_.map_neg,bivInner_X,bivInner_C] at ht
  rw [mul_comm ((C X + Y.map C)^(e*d+1))] at ht
  apply dvd_trans _ ht
  apply pow_dvd_pow
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left g he

#print axioms lifted_product
end Trinomial.LocalBlock8
