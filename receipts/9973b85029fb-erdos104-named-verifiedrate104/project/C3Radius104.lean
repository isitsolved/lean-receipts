import C3Packet104
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Truncated univariate equations and a uniform pole bound on the pinned
Taylor square root. No separation between different roots is used. -/
namespace Erdos104C3
open Polynomial Finset
noncomputable section

variable {K : Type*} [Field K] {k : ℕ} {g : Gauge K}
    {a b θ α : ℝ} {f q : K[X]}

abbrev Fat (K : Type*) [Field K] (k : ℕ) := K[X] ⧸ Ideal.span {(X^k : K[X])}
abbrev cut (K : Type*) [Field K] (k : ℕ) : K[X] →+* Fat K k :=
  Ideal.Quotient.mk _

theorem cut_eq : cut K k f = cut K k q ↔ ∀ i < k, f.coeff i = q.coeff i := by
  simp only [cut,Ideal.Quotient.eq,Ideal.mem_span_singleton,X_pow_dvd_iff,coeff_sub,
    sub_eq_zero]

def trunc (k : ℕ) (x : ℕ → K) : K[X] :=
  ∑ i ∈ range k, C (x i)*X^i

theorem trunc_spec (k : ℕ) (x : ℕ → K) (i : ℕ) :
    (trunc k x).coeff i = if i < k then x i else 0 := by
  simp [trunc]

theorem cut_trunc (k : ℕ) (f : K[X]) : cut K k (trunc k f.coeff) = cut K k f :=
  cut_eq.mpr fun i hi => by rw [trunc_spec,if_pos hi]

namespace Gauge

theorem high.constTerm (p : (g.poly a).high b f) : g.high b (f.coeff 0) := by
  simpa only [Nat.cast_zero,zero_mul,sub_zero] using scale_top.mp p 0

theorem high.expand (p : (g.poly (2*a)).high b f) :
    (g.poly a).high b (Polynomial.expand K 2 f) := by
  apply scale_top.mpr
  intro i
  rw [coeff_expand (by decide : 0 < 2)]
  split
  next h =>
    have e : (2:ℝ)*(i/2:ℕ) = i := by exact_mod_cast Nat.mul_div_cancel' h
    rw [←e, mul_right_comm,mul_comm (2*a)]
    exact scale_top.mp p _
  next => exact g.zero _

theorem high.tail (p : (g.poly a).high b f) (h : cut K k f = 0) (δ : ℝ)
    (pos : 0 ≤ δ) : (g.poly (a+δ)).high (b+k*δ) f := by
  apply scale_top.mpr
  intro i
  by_cases u : i < k
  · rw [cut_eq.mp (h.trans (map_zero _).symm) _ u,coeff_zero]
    exact g.zero _
  have e : (k:ℝ) ≤ i := by exact_mod_cast le_of_not_gt u
  exact (scale_top.mp p _).down (by nlinarith)

theorem high.project {x y : K} (s : g.high a (x*y)) (h : ¬g.high b x) :
    g.high (a-b) y := by
  apply le_of_mul_le_mul_left _ (lt_trans (Real.exp_pos (-b)) (lt_of_not_ge h))
  rw [←map_mul]
  apply le_trans s
  rw [show -a = -b + -(a-b) by ring, Real.exp_add]
  exact mul_le_mul_of_nonneg_right (le_of_not_ge h) (Real.exp_pos _).le

theorem high.sum {ι : Type*} {s : Finset ι} {f : ι → K}
    (h : ∀ i ∈ s, g.high a (f i)) : g.high a (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty];exact g.zero _
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h _ (mem_insert_of_mem hj))

theorem clean.two (h : g.clean) : g.v 2 = 1 := by
  simpa using h 2 0 (by decide)

theorem high.off {x y : K} (h : g.high a x) (e : ¬g.high b y)
    (ab : b ≤ a) : ¬g.high b (x+y) := by
  intro l
  exact e (by simpa using l.sub (h.down ab))

theorem coefficient_pin (s : cut K k (q*q) = cut K k f)
    (basic : (g.poly 0).high (-4*θ) f) (clean : g.clean)
    (hp : 0 < θ) (ha : 4*θ ≤ α) (pin : ¬g.high α (q.coeff 0))
    (i : ℕ) (small : i < k) (pos : 0 < i) :
    g.high (α - i*(4*α)) (q.coeff i) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    have r := cut_eq.mp s (j+1) small
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun l r => q.coeff l*q.coeff r),sum_range_succ,sum_range_succ'] at r
    simp only [Nat.sub_self,Nat.sub_zero] at r
    let w := ∑ i ∈ range j, q.coeff (i+1)*q.coeff (j+1-(i+1))
    have f0 : g.high (2*α - (j+1:ℝ)*(4*α)) (f.coeff (j+1)) := by
      have o : g.high (-4*θ) (f.coeff (j+1)) := by simpa using scale_top.mp basic (j+1)
      exact o.down (by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (show 0 ≤ α by linarith)])
    have fw : g.high (2*α - (j+1:ℝ)*(4*α)) w := by
      apply high.sum
      intro i hi
      have hi' := mem_range.mp hi
      have low := ih (i+1) (by omega) (by omega) (by omega)
      have top := ih (j+1-(i+1)) (by omega) (by omega) (by omega)
      apply (low.mul top).down
      rw [Nat.cast_sub (by omega : i+1 ≤ j+1)]
      push_cast
      linarith
    have e : (2*q.coeff 0)*q.coeff (j+1) = f.coeff (j+1)-w := by
      rw [←r]
      unfold w
      ring
    have h2 : ¬g.high α (2*q.coeff 0) := by
      rw [high,map_mul,clean.two,one_mul];exact pin
    exact (high.project (e.symm ▸ f0.sub fw : g.high (2*α - (j+1:ℝ)*(4*α))
      ((2*q.coeff 0)*q.coeff (j+1))) h2).down (by push_cast; linarith)

theorem high.square {x : K} (h : g.high (a+a) (x*x)) : g.high a x := by
  rw [high,map_mul,neg_add,Real.exp_add] at h
  unfold high
  nlinarith [Real.exp_pos (-a)]

theorem pinned (s : cut K k (q*q) = cut K k f)
    (basic : (g.poly 0).high (-4*θ) f) (clean : g.clean)
    (hp : 0 < θ) (ha : 4*θ ≤ α) (pin : ¬g.high α (q.coeff 0)) :
    (g.poly (4*α)).high (-2*θ) (trunc k q.coeff) := by
  apply scale_top.mpr
  intro i
  rw [trunc_spec]
  split
  next hi =>
    rcases i with _|i
    · have u := basic.constTerm
      rw [←cut_eq.mp s 0 hi,show (q*q).coeff 0=q.coeff 0*q.coeff 0 by simp] at u
      rw [Nat.cast_zero,zero_mul,sub_zero]
      exact high.square (u.down (by linarith))
    exact (coefficient_pin s basic clean hp ha pin _ hi (by omega)).down (by linarith)
  next => exact g.zero _

theorem radInside (s : cut K k (q*q) = cut K k f)
    (basic : (g.poly 0).high (-4*θ) f) (clean : g.clean)
    (hp : 0 < θ) (ha : 4*θ ≤ α) (pin : ¬g.high α (q.coeff 0))
    {A h : ℝ} (le : 4*α ≤ A) (digits : h ≤ k*A) :
    Expr.Root (g.poly A) (RingHom.id K[X]) (-2*θ) h
      (Polynomial.expand K 2 (trunc k q.coeff)) (Polynomial.expand K 2 f) := by
  let x := trunc k q.coeff
  have nn : 0 ≤ A := by linarith
  have b : (g.poly A).high (-2*θ) x := (pinned s basic clean hp ha pin).mono le
  have c : (g.poly A).high (-2*θ+-2*θ) f := (basic.mono nn).down (by linarith)
  have e : cut K k (x*x-f) = 0 := by
    rw [map_sub,map_mul,cut_trunc,←map_mul,s,sub_self]
  have hs := ((b.mul b).sub c).tail e A nn
  rw [←two_mul] at hs
  have nb : (g.poly A).high (-2*θ) (Polynomial.expand K 2 x) :=
    (b.mono (show A ≤ 2*A by linarith)).expand
  refine ⟨nb,nb.mul nb,(c.mono (show A ≤ 2*A by linarith)).expand,?_⟩
  rw [RingHom.id_apply,←map_mul,←map_sub]
  exact hs.expand.down (by linarith)

end Gauge
end
end Erdos104C3
#print axioms Erdos104C3.Gauge.radInside
