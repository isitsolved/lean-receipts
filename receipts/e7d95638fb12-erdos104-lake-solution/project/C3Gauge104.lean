import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Real-valued Gauss estimates at two radii, retaining exact zero. -/
namespace Erdos104C3
noncomputable section
open Polynomial

structure Gauge (R : Type*) [CommRing R] where
  v : AbsoluteValue R ℝ
  ultra : IsNonarchimedean v

namespace Gauge

variable {R : Type*} [CommRing R] [Nontrivial R] (g : Gauge R)

def poly (a : ℝ) : Gauge R[X] where
  v :=
    letI : IsAbsoluteValue (gaussNorm g.v (Real.exp (-a))) :=
      gaussNorm_isAbsoluteValue g.ultra (Real.exp_pos _)
    IsAbsoluteValue.toAbsoluteValue (gaussNorm g.v (Real.exp (-a)))
  ultra := isNonarchimedean_gaussNorm g.v g.ultra (Real.exp_pos _).le

omit [Nontrivial R] in
theorem v_poly (a : ℝ) (f : R[X]) :
    (g.poly a).v f = gaussNorm g.v (Real.exp (-a)) f := rfl

omit [Nontrivial R] in
theorem coeff_le (a : ℝ) (f : R[X]) (i : ℕ) :
    g.v (f.coeff i) * Real.exp (-a) ^ i ≤ (g.poly a).v f :=
  le_gaussNorm _ _ (Real.exp_pos _).le _

omit [Nontrivial R] in
theorem term (a : ℝ) (f : R[X]) :
    ∃ i : ℕ, (g.poly a).v f = g.v (f.coeff i) * Real.exp (-a) ^ i :=
  exists_eq_gaussNorm _ _ _

omit [Nontrivial R] in
theorem const (a : ℝ) (r : R) :
    (g.poly a).v (C r) = g.v r :=
  gaussNorm_C _ _ _

theorem xval (a : ℝ) :
    (g.poly a).v (X : R[X]) = Real.exp (-a) := by
  rw [←monomial_one_one_eq_X,v_poly,gaussNorm_monomial,map_one,one_mul,pow_one]

/-- Valuation at least t. -/
def high (a : ℝ) (x : R) := g.v x ≤ Real.exp (-a)

variable {g} {a b : ℝ} {x y : R}
omit [Nontrivial R] in
theorem high.down (h : g.high a x) (m : b ≤ a) : g.high b x :=
  le_trans h (Real.exp_le_exp.mpr (neg_le_neg m))

omit [Nontrivial R] in
theorem high.add (h : g.high a x) (k : g.high a y) : g.high a (x+y) :=
  (g.ultra x y).trans (max_le h k)

omit [Nontrivial R] in
theorem high.neg (h : g.high a x) : g.high a (-x) := by
  unfold high
  rwa [map_neg_eq_map]

omit [Nontrivial R] in
theorem high.sub (h : g.high a x) (k : g.high a y) : g.high a (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

omit [Nontrivial R] in
theorem high.mul (h : g.high a x) (k : g.high b y) : g.high (a+b) (x*y) := by
  unfold high
  rw [map_mul,neg_add,Real.exp_add]
  exact mul_le_mul h k (g.v.nonneg _) (Real.exp_pos _).le

theorem high.pow (h : g.high a x) (n : ℕ) : g.high (n*a) (x^n) := by
  unfold high
  rw [map_pow,←mul_neg,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (g.v.nonneg _) h _

omit [Nontrivial R] in
theorem zero (g : Gauge R) (a : ℝ) : g.high a 0 := by
  unfold high
  rw [map_zero]
  exact (Real.exp_pos _).le

theorem one (g : Gauge R) : g.high 0 1 := by
  simp [high]

omit [Nontrivial R] in
theorem high.const (h : g.high a x) (r : ℝ) : (g.poly r).high a (C x) := by
  unfold high
  rwa [Gauge.const]

theorem variableHigh (g : Gauge R) (a : ℝ) : (g.poly a).high a X :=
  (g.xval a).le

omit [Nontrivial R] in
theorem high.of_sub (h : g.high a x) (e : g.high a (x-y)) : g.high a y := by
  simpa using h.sub e

omit [Nontrivial R] in
theorem high.mono {f : R[X]} (h : (g.poly a).high b f)
    {c : ℝ} (le : a ≤ c) : (g.poly c).high b f := by
  obtain ⟨i,e⟩ := g.term c f
  unfold high
  rw [e]
  refine le_trans ?_ ((g.coeff_le _ _ i).trans h)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le
    (Real.exp_le_exp.mpr (neg_le_neg le)) _) (g.v.nonneg _)

omit [Nontrivial R] in
theorem high.bimono {f : R[X][X]} {t : ℝ} (h : ((g.poly a).poly t).high b f)
    {c : ℝ} (le : a ≤ c) : ((g.poly c).poly t).high b f := by
  obtain ⟨i,e⟩ := (g.poly c).term t f
  obtain ⟨j,u⟩ := g.term c (f.coeff i)
  unfold high
  rw [e,u]
  refine le_trans ?_ (((g.poly a).coeff_le t f i).trans h)
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (Real.exp_pos _).le _)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le
    (Real.exp_le_exp.mpr (neg_le_neg le)) _) (g.v.nonneg _)).trans (g.coeff_le _ _ _)

omit [Nontrivial R] in
theorem convert_term {i j : ℕ} {t : ℝ} :
    g.v x * Real.exp (-a)^j * Real.exp (-t)^i ≤ Real.exp (-b) ↔
      g.high (b - (j*a+i*t)) x := by
  rw [high,mul_assoc,←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_add,
      mul_neg,mul_neg,←neg_add,←le_div_iff₀ (Real.exp_pos _),
      ←Real.exp_sub,neg_sub_neg,neg_sub]

omit [Nontrivial R] in
theorem high.bi_low {a t b : ℝ} {f : R[X][X]}
    (h : ((g.poly a).poly t).high b f) (i j : ℕ) :
    g.high (b - (j*a+i*t)) ((f.coeff i).coeff j) :=
  convert_term.mp ((mul_le_mul_of_nonneg_right (g.coeff_le a (f.coeff i) j)
    (pow_nonneg (Real.exp_pos _).le i)).trans (((g.poly a).coeff_le _ _ _).trans h))

/- Two-radius log-convexity, with a free normalization B per root. -/
omit [Nontrivial R] in
theorem interpolate {f : R[X][X]} {B a T C : ℝ}
    {d : ℝ} (hd : 1 ≤ d)
    (h0 : ((g.poly 0).poly (-B)).high (-(8*B)) f)
    (h : ((g.poly (d*a)).poly (d*T-B)).high (C-8*B) f) :
    ((g.poly a).poly (T-B)).high (C/d-8*B) f := by
  obtain ⟨i,e⟩ := (g.poly a).term (T-B) f
  obtain ⟨j,u⟩ := g.term a (f.coeff i)
  unfold high
  rw [e,u,convert_term]
  have s := h0.bi_low i j
  have t := h.bi_low i j
  by_cases l : C/d ≤ j*a+i*T
  · exact s.down (by linarith)
  exact t.down (by
    have d0 : 0 < d := by linarith
    have r := le_of_not_ge l
    have a' := mul_le_mul_of_nonneg_left r (sub_nonneg.mpr hd)
    have c' : d*(C/d)=C := mul_div_cancel₀ C d0.ne'
    linarith only [a',c'])

omit [Nontrivial R] in
theorem scale_top {A : ℝ} {f : R[X]} :
    (g.poly A).high b f ↔ ∀ i : ℕ, g.high (b-i*A) (f.coeff i) := by
  have e (i : ℕ) : g.v (f.coeff i) * Real.exp (-A)^i ≤ Real.exp (-b) ↔
      g.high (b-i*A) (f.coeff i) := by
    simpa only [pow_zero,mul_one,Nat.cast_zero,zero_mul,add_zero] using
      (convert_term (g:=g) (x:=f.coeff i) (a:=A) (t:=0) (j:=i) (i:=0) (b:=b))
  constructor
  · exact fun h i => (e i).mp ((g.coeff_le _ _ _).trans h)
  · intro h
    obtain ⟨i,hi⟩ := g.term A f
    unfold high
    rw [hi]
    exact (e i).mpr (h _)

theorem linear (g : Gauge R) (t : ℝ) (x : R) :
    (g.poly t).v (X + C x) = max (Real.exp (-t)) (g.v x) := by
  apply le_antisymm
  · simpa only [xval,const] using (g.poly t).ultra X (C x)
  refine max_le ?_ ?_
  · have h := g.coeff_le t (X+C x) 1
    rw [coeff_add,coeff_C,coeff_X] at h
    simpa using h
  · have h := g.coeff_le t (X+C x) 0
    rw [coeff_add,coeff_C,coeff_X] at h
    simpa using h

end Gauge
end
end Erdos104C3
#print axioms Erdos104C3.Gauge.interpolate
