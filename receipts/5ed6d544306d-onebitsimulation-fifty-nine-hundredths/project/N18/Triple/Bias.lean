import N18.Triple.Laws
import N18.GridValid

/-! # Interpolation along a supporting line to the circle -/
namespace N18.Triple
open Radial Quadrature
noncomputable section

structure Band where
  lo : Edge
  hi : Edge
  pole : ℕ
  first : ℕ
  last : ℕ

def Edge.fits (e : Edge) (k : ℕ) : Bool :=
  decide (180000000 ≤ e.c ∧ e.c ≤ dim ∧
    (dim^2-k*e.c)^2 ≤ e.s^2*(dim^2-k^2))

def Band.check (q : Band) :=
  decide (q.pole < dim) && q.lo.fits q.pole && q.hi.fits q.pole

structure Mix (q : Band) (p a b : ℝ) : Prop where
  left : 0 ≤ a
  right : 0 ≤ b
  sum : a+b=1
  bias_eq : bias p = a*val q.lo.c + b*val q.hi.c
  scale_le : scale p ≤ a*val q.lo.s+b*val q.hi.s

def InTilt (q : Band) (u : Direction) := val q.first ≤ |u.z| ∧ |u.z| ≤ val q.last

theorem fits_bound {e : Edge} {k : ℕ} (hk : k < dim) (h : e.fits k = true) :
    1-val k*val e.c ≤ Real.sqrt (1-val k^2) * val e.s := by
  simp only [Edge.fits,decide_eq_true_eq] at h
  have hk' : val k < 1 := (val_lt.mpr hk).trans_eq val_dim
  have hn : 0 ≤ 1-val k^2 := by nlinarith [val_pos k]
  have ht : k*e.c ≤ dim^2 := by rw [sq]; exact Nat.mul_le_mul hk.le h.2.1
  have hl : k^2 ≤ dim^2 := Nat.pow_le_pow_left hk.le _
  have hb : ((↑(dim^2-k*e.c:ℕ)):ℝ)^2 ≤ (e.s:ℝ)^2 * ↑(dim^2-k^2:ℕ) := by
    exact_mod_cast h.2.2
  rw [Nat.cast_sub ht,Nat.cast_sub hl] at hb
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (val_pos _))
  rw [mul_pow,Real.sq_sqrt hn]
  norm_num [val,Exact.read,dim] at hb ⊢
  linarith only [hb]

theorem mix_exists {q : Band} (h : q.check = true) {p : ℝ} (hp : 1/2 < p) (hq : p < 1)
    (hl : val q.lo.c ≤ bias p) (hu : bias p ≤ val q.hi.c) :
    ∃ a b, Mix q p a b := by
  simp only [Band.check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨a,b,ha,hb,hs,he⟩ := mix_at hl hu
  refine ⟨a,b,ha,hb,hs,he,?_⟩
  let d := val q.pole
  let r := Real.sqrt (1-d^2)
  have h₁ := fits_bound h.1.1 h.1.2
  have h₂ := fits_bound h.1.1 h.2
  have hd : d < 1 := (val_lt.mpr h.1.1).trans_eq val_dim
  have he' : 0 < 1-d^2 := by
    have hd0 : 0 ≤ d := val_pos _
    nlinarith
  have hr : 0 < r := Real.sqrt_pos.mpr he'
  have hrr : r^2 = 1-d^2 := Real.sq_sqrt he'.le
  have hc : d*bias p+r*scale p ≤ 1 := by
    linarith only [hrr,scale_sq hp hq,sq_nonneg (d-bias p),sq_nonneg (r-scale p)]
  rw [he] at hc
  apply le_of_mul_le_mul_left _ hr
  unfold r d at *
  linarith only [hc,mul_le_mul_of_nonneg_left h₁ ha,mul_le_mul_of_nonneg_left h₂ hb,hs]

#print axioms mix_exists
end
end N18.Triple
