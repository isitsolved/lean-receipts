import G3Sequence104

/-! D6: a finite contradiction and an explicit positive-width candidate
set. No limiting product law or Loeb completion is invoked here. -/

namespace Erdos104.D6
open Finset Erdos104.Sampling Erdos104.Sampling.Sweep
open scoped Classical
noncomputable section

def low (b x : ℝ) := if x < b then x else 0

def window (b ρ x y : ℝ) : Prop := b ≤ x ∧ ρ*b < x+x^2-y

def excess (b x y : ℝ) : ℝ := if b ≤ x then max (x+x^2-y) 0 else 0

theorem compare {a b x y : ℝ} (ba : b ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x-low b x)+a*(x-low a x) ≤ y + excess b x y := by
  by_cases h : x < b
  · simp only [low,if_pos h,if_pos (h.trans_le ba),excess,if_neg (not_le.mpr h)]
    linarith only [hy]
  have h' := le_of_not_gt h
  rw [low,if_neg h,excess,if_pos h']
  have z : a*(x-low a x) ≤ x^2 := by
    unfold low
    split
    · rw [sub_self,mul_zero]; exact sq_nonneg x
    · next he =>
        rw [sub_zero,sq]
        exact mul_le_mul_of_nonneg_right (le_of_not_gt he) hx
  linarith only [z,le_max_left (x+x^2-y) 0]

theorem detect {b ρ x y : ℝ} (hp : 0 ≤ ρ) (hx : 0 ≤ x) (hu : x ≤ 1) (hy : 0 ≤ y) :
    excess b x y ≤ ρ*x + if window b ρ x y then 2 else 0 := by
  have z := mul_nonneg hp hx
  unfold excess
  split
  · next xb =>
      apply max_le
      · split
        · nlinarith only [z,hu,hx,hy]
        · next h =>
            have g : x+x^2-y ≤ ρ*b := le_of_not_gt fun q => h ⟨xb,q⟩
            rw [add_zero]
            exact g.trans (mul_le_mul_of_nonneg_left xb hp)
      · split <;> linarith only [z]
  · split <;> linarith only [z]

variable {T : Type} (L : Finset T) (w d e : T → ℝ)

def total (L : Finset T) (w d : T → ℝ) := ∑ i ∈ L, w i * d i
def small (L : Finset T) (w d : T → ℝ) (b : ℝ) := total L w fun i => low b (d i)
def discrepancy (L : Finset T) (w d e : T → ℝ) (b : ℝ) :=
  total L w fun i => excess b (d i) (e i)
def length (L : Finset T) (w d e : T → ℝ) (b ρ : ℝ) :=
  ∑ i ∈ L, if window b ρ (d i) (e i) then w i else 0

theorem account (nw : ∀ i ∈ L, 0 ≤ w i) (nd : ∀ i ∈ L, 0 ≤ d i) (ne : ∀ i ∈ L, 0 ≤ e i)
    {a b : ℝ} (ba : b ≤ a) :
    (total L w d-small L w d b)+a*(total L w d-small L w d a) ≤
      total L w e + discrepancy L w d e b := by
  unfold small discrepancy total
  rw [← sum_sub_distrib,← sum_sub_distrib,mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  simp only [← mul_sub,← mul_add]
  linarith only [mul_le_mul_of_nonneg_left (compare ba (nd i hi) (ne i hi)) (nw i hi)]

theorem covered (nw : ∀ i ∈ L, 0 ≤ w i) (nd : ∀ i ∈ L, 0 ≤ d i)
    (ud : ∀ i ∈ L, d i ≤ 1) (ne : ∀ i ∈ L, 0 ≤ e i)
    {ρ : ℝ} (hp : 0 ≤ ρ) (b : ℝ) :
    discrepancy L w d e b ≤ ρ * total L w d + 2 * length L w d e b ρ := by
  unfold discrepancy total length
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have h := mul_le_mul_of_nonneg_left (detect (b:=b) hp (nd i hi) (ud i hi) (ne i hi)) (nw i hi)
  split at h <;> split <;> first | contradiction | linarith only [h]

/-- Inputs with D2 supplying the two cutoff tails, D3 the lower mass,
and D0 plus t close to 1 the shifted upper bound. -/
structure Inputs (L : Finset T) (w d e : T → ℝ) (a b c S : ℝ) : Prop where
  nw : ∀ i ∈ L, 0 ≤ w i
  nd : ∀ i ∈ L, 0 ≤ d i
  ud : ∀ i ∈ L, d i ≤ 1
  ne : ∀ i ∈ L, 0 ≤ e i
  pos : 0 < a
  cut : 0 < b
  order : b ≤ a
  mass : c*S ≤ total L w d
  tail1 : small L w d a ≤ c*S/2
  tail0 : small L w d b ≤ c*a*S/8
  shift : total L w e ≤ total L w d + c*a*S/8

variable {L w d e} {a b c S ρ : ℝ}

theorem Inputs.gap (h : Inputs L w d e a b c S) :
    c*a*S/4 ≤ discrepancy L w d e b := by
  have H := account L w d e h.nw h.nd h.ne h.order
  linarith only [H,h.shift,h.tail0,
    mul_le_mul_of_nonneg_left h.mass h.pos.le,mul_le_mul_of_nonneg_left h.tail1 h.pos.le]

/-- The remaining integrated nonlinear inequality is isolated here as
the explicit small discrepancy premise. -/
theorem Inputs.impossible (h : Inputs L w d e a b c S)
    (nonlinear : discrepancy L w d e b < c*a*S/4) : False :=
  nonlinear.not_ge h.gap

theorem Inputs.candidate (h : Inputs L w d e a b c S)
    (hp : 0 ≤ ρ) (tiny : ρ*total L w d ≤ c*a*S/8) :
    c*a*S/16 ≤ length L w d e b ρ := by
  have H := covered L w d e h.nw h.nd h.ud h.ne hp b
  linarith only [h.gap,H,tiny]

theorem Inputs.short (h : Inputs L w d e a b c S) (ρ : ℝ) :
    b * length L w d e b ρ ≤ total L w d := by
  rw [length,mul_sum]
  apply sum_le_sum
  intro i hi
  split
  · next q =>
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left q.1 (h.nw i hi)
  · rw [mul_zero]
    exact mul_nonneg (h.nw i hi) (h.nd i hi)

theorem close_to_one {D E c a S t : ℝ} (ht : 0 < t)
    (shift : E*t = D) (small : (1-t)*D ≤ t*(c*a*S/8)) :
    E ≤ D + c*a*S/8 := by
  apply le_of_mul_le_mul_right _ ht
  linarith only [shift,small]

theorem thresholds {a c C : ℝ} (ha : 0 < a) (hc : 0 < c) (hC : 0 < C) :
    ∃ t ρ : ℝ, 0 < t ∧ t < 1 ∧ 0 < ρ ∧
      ∀ D S : ℝ, D ≤ C*S → (1-t)*D ≤ t*(c*a*S/8) ∧ ρ*D ≤ c*a*S/8 := by
  let q := c*a/8
  let t := C/(C+q)
  let ρ := q/C
  have hq : 0 < q := by unfold q; positivity
  have ht : 0 < t := by unfold t; positivity
  have hp : 0 < ρ := by unfold ρ; positivity
  have h1 : t < 1 := by
    rw [show t=C/(C+q) from rfl,div_lt_iff₀ (by positivity)]
    linarith only [hq]
  refine ⟨t,ρ,ht,h1,hp,?_⟩
  intro D S h
  constructor
  · apply le_trans (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr h1.le))
    apply le_of_eq
    have e : (1-t)*C = t*q := by unfold t; field_simp; ring
    rw [← mul_assoc,e]
    unfold q
    ring
  · apply le_trans (mul_le_mul_of_nonneg_left h hp.le)
    unfold ρ q
    exact le_of_eq (by field_simp)

end
end Erdos104.D6

#print axioms Erdos104.D6.Inputs.candidate
#print axioms Erdos104.D6.thresholds
