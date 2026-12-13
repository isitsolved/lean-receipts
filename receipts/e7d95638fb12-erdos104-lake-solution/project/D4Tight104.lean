import A0Bridge104
import G3Stage104

/-! D4. Two-axis first moments from actual A0 costs.
The sampling law is fixed across places. No independence or uniformity
is needed here. -/

namespace Erdos104.A0.D4
open Finset Erdos104C4 CapScaleVal101 CapVal101 WithZero
open Erdos104.Sampling Erdos104.Sampling.Sweep
open scoped Classical
noncomputable section

variable {F ι : Type} [Field F] {U : ι → Valuation F ℤᵐ⁰} {Z : Finset ι}

theorem local_le (pr : Principal U) (x : F) (Z : Finset ι) :
    (∑ p ∈ Z, localPole U p x) ≤ hh pr x := by
  rw [hh_support (Z := Z ∪ pr.domain x) pr x
    (fun p hp => ord_keep pr x p (fun h => hp (mem_union_right _ h)))]
  exact sum_le_sum_of_subset_of_nonneg subset_union_left (fun _ _ _ => le_max_right _ _)

theorem absolute (pr : Principal U) (x : F) (Z : Finset ι) :
    (∑ p ∈ Z, |ν U p x|) ≤ 2 * hh pr x := by
  calc
    _ = ∑ p ∈ Z, (localPole U p x + localPole U p x⁻¹) := by
      apply sum_congr rfl
      intro p _
      rw [localPole,localPole,ν_inv,neg_neg]
      rcases le_total 0 (ν U p x) with h|h
      · rw [abs_of_nonneg h,max_eq_right (neg_nonpos.mpr h),max_eq_left h,zero_add]
      · rw [abs_of_nonpos h,max_eq_right h,max_eq_left (neg_nonneg.mpr h),add_zero]
    _ ≤ hh pr x + hh pr x⁻¹ := by
      rw [sum_add_distrib]
      exact add_le_add (local_le pr _ _) (local_le pr _ _)
    _ = _ := by rw [hh_inv,two_mul]

theorem first_gauge (pr : Principal U) {x a : F} (nx : x ≠ 0) (na : a ≠ 0)
    (Z : Finset ι) (m : ι → ℤ) :
    (∑ p ∈ Z, |ν U p x - (m p:ℝ)|) ≤ 2*hh pr (x/a) + radius U Z m a := by
  apply le_trans _ (add_le_add_left (absolute pr (x/a) Z) (radius U Z m a))
  rw [radius,← sum_add_distrib]
  apply sum_le_sum
  intro p _
  have e : ν U p (x/a) = ν U p x - ν U p a := by
    rw [div_eq_mul_inv,ν_add p nx (inv_ne_zero na),ν_inv,sub_eq_add_neg]
  rw [e]
  simpa only [sub_add_sub_cancel] using
    abs_add_le (ν U p x - ν U p a) (ν U p a - (m p:ℝ))

theorem second_gauge (pr : Principal U) {x a : F} (nx : x ≠ 0) (na : a ≠ 0)
    (Z : Finset ι) (m : ι → ℤ) :
    (∑ p ∈ Z, |ν U p x + (m p:ℝ)|) ≤ 2*hh pr (x*a) + radius U Z m a := by
  apply le_trans _ (add_le_add_left (absolute pr (x*a) Z) (radius U Z m a))
  rw [radius,← sum_add_distrib]
  apply sum_le_sum
  intro p _
  rw [ν_add p nx na]
  have h := abs_sub (ν U p x + ν U p a) (ν U p a - (m p:ℝ))
  rwa [show ν U p x + ν U p a - (ν U p a - (m p:ℝ)) = ν U p x + m p by ring] at h

variable {α β : Type} [DecidableEq α] {K : Finset β} {W : Finset α}
  {support : β → Finset α} {P : α → F × F} {C : β → F × F} {γ : ℝ}

def axisX (U : ι → Valuation F ℤᵐ⁰) (m : ι → ℤ) (P : α → F × F)
    (p : ι) (i j : α) := ν U p ((P i).1-(P j).1) - (m p:ℝ)

def axisY (U : ι → Valuation F ℤᵐ⁰) (m : ι → ℤ) (P : α → F × F)
    (p : ι) (i j : α) := ν U p ((P i).2-(P j).2) + (m p:ℝ)

def constant (γ : ℝ) := 4*factor γ+2

theorem pair [CharZero F] (A : Physical K support W P C) (D : Design K support W γ)
    (pr : Principal U) (cov : Covers U Z P C K support) (m : ι → ℤ)
    {i j : α} (hi : i ∈ W) (hj : j ∈ W)
    (nx : (P i).1 ≠ (P j).1) (ny : (P i).2 ≠ (P j).2) :
    (∑ p ∈ Z, (|axisX U m P p i j| + |axisY U m P p i j|)) ≤
      constant γ * scale U Z m P C K support := by
  let S := scale U Z m P C K support
  obtain ⟨e,_,x,_,v,_,na,r,_,h,_⟩ := normalize A D pr cov m
  let a := A0.jump P C e x
  have u : mass (budget pr) (placeAt a (P v) (P i) - placeAt a (P v) (P j)) ≤
      factor γ*S + factor γ*S :=
    (mass.sub _ _ _).trans (add_le_add (h _ hi) (h _ hj))
  simp only [mass,budget,placeAt,turn,Prod.fst_sub,Prod.snd_sub,sub_sub_sub_cancel_right,
    ← sub_div,← sub_mul] at u
  have a1 := first_gauge pr (sub_ne_zero.mpr nx) na Z m
  have a2 := second_gauge pr (sub_ne_zero.mpr ny) na Z m
  rw [sum_add_distrib]
  apply le_trans (add_le_add a1 a2)
  change radius U Z m a ≤ S at r
  change 2*hh pr (((P i).1-(P j).1)/a)+radius U Z m a +
    (2*hh pr (((P i).2-(P j).2)*a)+radius U Z m a) ≤ constant γ*S
  unfold constant
  linarith only [r,u]

theorem coface {p q r : F × F} (hp : unit p r) (hq : unit q r) (ne : p ≠ q) :
    p.1 ≠ q.1 ∧ p.2 ≠ q.2 := by
  have he : (p.1-r.1)*(p.2-r.2) = (q.1-r.1)*(q.2-r.2) :=
    hp.trans (Eq.symm hq)
  constructor
  · intro x
    rw [← x] at he
    have eq := mul_left_cancel₀ hp.nz he
    exact ne (Prod.ext x (sub_left_inj.mp eq))
  · intro y
    rw [← y] at he
    have nz : p.2-r.2 ≠ 0 := right_ne_zero_of_mul_eq_one hp
    have eq := mul_right_cancel₀ nz he
    exact ne (Prod.ext (sub_left_inj.mp eq) y)

theorem triangle [CharZero F] (A : Physical K support W P C) (D : Design K support W γ)
    (pr : Principal U) (cov : Covers U Z P C K support) (m : ι → ℤ)
    {e : β} (he : e ∈ K) {i j : α} (hi : i ∈ support e) (hj : j ∈ support e)
    (ne : i ≠ j) :
    (∑ p ∈ Z, (|axisX U m P p i j| + |axisY U m P p i j|)) ≤
      constant γ * scale U Z m P C K support := by
  have h : i ∈ W := D.ground _ he hi
  have h' : j ∈ W := D.ground _ he hj
  have n := coface (A.hit _ he _ hi) (A.hit _ he _ hj)
    (fun eq => ne (A.vertices h h' eq))
  exact pair A D pr cov m h h' n.1 n.2

variable {X : Type} [Fintype X]

/-- One joint cutoff dominates both coordinate tails. No duplication of
the exceptional-set budget is necessary. -/
def both (U : ι → Valuation F ℤᵐ⁰) (m : ι → ℤ) (P : α → F × F)
    (i j : X → α) (p : ι) (x : X) :=
  |axisX U m P p (i x) (j x)| + |axisY U m P p (i x) (j x)|

theorem from_pointwise (μ : Law X) (z : ι → X → ℝ) {M : ℝ}
    (h : ∀ x, ∑ p ∈ Z, |z p x| ≤ M) :
    (∑ p ∈ Z, μ.avg (fun x => |z p x|)) ≤ M := by
  rw [← Law.avg_sum]
  exact (μ.avg_mono h).trans (μ.avg_const M).le

theorem paired_tail [CharZero F] (A : Physical K support W P C) (D : Design K support W γ)
    (pr : Principal U) (cov : Covers U Z P C K support) (m : ι → ℤ)
    (μ : Law X) (i j : X → α)
    (mem : ∀ x, i x ∈ W ∧ j x ∈ W)
    (ne : ∀ x, (P (i x)).1 ≠ (P (j x)).1 ∧ (P (i x)).2 ≠ (P (j x)).2)
    {R η : ℝ} (hR : 0 < R) (hη : 0 < η) :
    Budgeted Z (fun p => tail μ (both U m P i j p) R η)
      (constant γ * scale U Z m P C K support / (R * η)) := by
  apply Budgeted.tails μ _ hR hη
  apply from_pointwise
  intro x
  have ab (a b : ℝ) : abs (|a|+|b|) = |a|+|b| := abs_of_nonneg (by positivity)
  simp only [both,ab]
  exact pair A D pr cov m (mem x).1 (mem x).2 (ne x).1 (ne x).2

/-- On real records one pair belongs to one genuine common triangle.
Hence the two coordinate differences are nonzero by the unit equations,
without assuming that all vertices have separate first coordinates. -/
theorem actual_tail [CharZero F] (A : Physical K support W P C) (D : Design K support W γ)
    (pr : Principal U) (cov : Covers U Z P C K support) (m : ι → ℤ)
    (μ : Law X) (i j : X → α)
    (hit : ∀ x, ∃ e ∈ K, i x ∈ support e ∧ j x ∈ support e ∧ i x ≠ j x)
    {R η : ℝ} (hR : 0 < R) (hη : 0 < η) :
    Budgeted Z (fun p => tail μ (both U m P i j p) R η)
      (constant γ * scale U Z m P C K support / (R * η)) := by
  apply Budgeted.tails μ _ hR hη
  apply from_pointwise
  intro x
  obtain ⟨e,he,hi,hj,n⟩ := hit x
  have ab (a b : ℝ) : abs (|a|+|b|) = |a|+|b| := abs_of_nonneg (by positivity)
  simp only [both,ab]
  exact triangle A D pr cov m he hi hj n

omit [DecidableEq α] in
theorem controls (μ : Law X) (i j : X → α) (m : ι → ℤ) (p : ι)
    {R η s : ℝ} (pos : 0 < s)
    (good : ¬tail μ (both U m P i j p) R η s) :
    μ.mass (fun x => R < |axisX U m P p (i x) (j x) / s|) ≤ η ∧
    μ.mass (fun x => R < |axisY U m P p (i x) (j x) / s|) ≤ η := by
  have h : μ.mass (fun x => R*s < |both U m P i j p x|) ≤ η :=
    le_of_not_gt fun u => good ⟨pos,u⟩
  constructor
  · apply le_trans _ h
    apply μ.mono
    intro x hx
    rw [abs_div,abs_of_pos pos,lt_div_iff₀ pos] at hx
    exact hx.trans_le ((le_add_of_nonneg_right (abs_nonneg _)).trans (le_abs_self _))
  · apply le_trans _ h
    apply μ.mono
    intro x hx
    rw [abs_div,abs_of_pos pos,lt_div_iff₀ pos] at hx
    exact hx.trans_le ((le_add_of_nonneg_left (abs_nonneg _)).trans (le_abs_self _))

end
end Erdos104.A0.D4

/-! Geometric allocation of D4 exceptional-set costs. Fixed γ and ε
determine all tail thresholds independently of n, the places and labels. -/

namespace Erdos104.A0.D4
open Finset Erdos104C4 CapScaleVal101 CapVal101 WithZero Filter
open Erdos104.Sampling Erdos104.Sampling.Sweep
open scoped Classical Topology
noncomputable section

def root (γ ε : ℝ) (j : ℕ) := (2 * constant γ / ε) * 2^j
def fee (S ε : ℝ) (j : ℕ) := S*ε/2 * (1/2)^j

theorem root_pos {γ ε : ℝ} (hg : 0 < γ) (he : 0 < ε) (j : ℕ) : 0 < root γ ε j := by
  unfold root constant factor
  positivity

theorem root_grows {γ ε : ℝ} (hg : 0 < γ) (he : 0 < ε) :
    Tendsto (root γ ε) atTop atTop := by
  exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).const_mul_atTop
    (by unfold constant factor; positivity)

theorem tolerance {γ ε : ℝ} (hg : 0 < γ) (he : 0 < ε) :
    Tendsto (fun j => (root γ ε j)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (root_grows hg he)

theorem total_fees {S ε : ℝ} (hs : 0 ≤ S) (he : 0 ≤ ε) (k : ℕ) :
    ∑ j ∈ range k, fee S ε j ≤ S*ε := by
  rw [show fee S ε = (fun j => S*ε/2 * (1/2)^j) from rfl, ← mul_sum]
  have e := mul_geom_sum ((1:ℝ)/2) k
  have h : (∑ i ∈ range k, ((1:ℝ)/2)^i) ≤ 2 := by
    linarith only [e,show (0:ℝ) ≤ ((1:ℝ)/2)^k by positivity]
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hs he)]

theorem fee_eq {γ ε : ℝ} (hg : 0 < γ) (he : 0 < ε) (S : ℝ) (j : ℕ) :
    constant γ * S / (root γ ε j ^ 2 * (root γ ε j)⁻¹) = fee S ε j := by
  have hp := (root_pos hg he j).ne'
  rw [sq,mul_inv_cancel_right₀ hp]
  unfold fee root
  have hc : 0 < constant γ := by unfold constant factor; positivity
  rw [div_pow,one_pow]
  field_simp

variable {F ι : Type} [Field F] {U : ι → Valuation F ℤᵐ⁰} {Z : Finset ι}
variable {α β : Type} [DecidableEq α] {K : Finset β} {W : Finset α}
  {support : β → Finset α} {P : α → F × F} {C : β → F × F} {γ : ℝ}
variable {X : Type} [Fintype X]

theorem actual_menu [CharZero F] (A : Physical K support W P C) (D : Design K support W γ)
    (pr : Principal U) (cov : Covers U Z P C K support) (m : ι → ℤ)
    (μ : Law X) (i j : X → α)
    (hit : ∀ x, ∃ e ∈ K, i x ∈ support e ∧ j x ∈ support e ∧ i x ≠ j x)
    {ε : ℝ} (he : 0 < ε) :
    let S := scale U Z m P C K support
    (∀ l, Budgeted Z (fun p => tail μ (both U m P i j p) (root γ ε l^2) (root γ ε l)⁻¹)
      (fee S ε l)) ∧ (∀ k, ∑ l ∈ range k, fee S ε l ≤ S*ε) := by
  intro S
  refine ⟨?_,total_fees (show 0 ≤ S from scale_nn) he.le⟩
  intro l
  rw [← fee_eq D.pos he]
  exact actual_tail A D pr cov m μ i j hit (pow_pos (root_pos D.pos he l) 2)
    (inv_pos.mpr (root_pos D.pos he l))

theorem independent_menu [CharZero F] (A : Physical K support W P C) (D : Design K support W γ)
    (pr : Principal U) (cov : Covers U Z P C K support) (m : ι → ℤ)
    (μ : Law X) (i j : X → α)
    (mem : ∀ x, i x ∈ W ∧ j x ∈ W)
    (ne : ∀ x, (P (i x)).1 ≠ (P (j x)).1 ∧ (P (i x)).2 ≠ (P (j x)).2)
    {ε : ℝ} (he : 0 < ε) :
    let S := scale U Z m P C K support
    (∀ l, Budgeted Z (fun p => tail μ (both U m P i j p) (root γ ε l^2) (root γ ε l)⁻¹)
      (fee S ε l)) ∧ (∀ k, ∑ l ∈ range k, fee S ε l ≤ S*ε) := by
  intro S
  refine ⟨?_,total_fees (show 0 ≤ S from scale_nn) he.le⟩
  intro l
  rw [← fee_eq D.pos he]
  exact paired_tail A D pr cov m μ i j mem ne (pow_pos (root_pos D.pos he l) 2)
    (inv_pos.mpr (root_pos D.pos he l))

end
end Erdos104.A0.D4

namespace Erdos104.A0.D4
open Filter Erdos104.Sampling Erdos104.Sampling.Sweep
open scoped Topology
noncomputable section

/-- Translate eventual avoidance of each fixed tail event into uniform
tightness of the normalized finite scalar laws, before any ultralimit. -/
theorem tightness {X : ℕ → Type} [∀ n, Fintype (X n)] (μ : ∀ n, Law (X n))
    (f g : ∀ n, X n → ℝ) (s : ℕ → ℝ) {γ ε : ℝ} (hg : 0 < γ) (he : 0 < ε)
    (hs : ∀ᶠ n in atTop, 0 < s n)
    (avoid : ∀ j, ∀ᶠ n in atTop,
      ¬tail (μ n) (fun x => |f n x|+|g n x|) (root γ ε j^2) (root γ ε j)⁻¹ (s n)) :
    ∀ η : ℝ, 0 < η → ∃ R : ℝ, 0 < R ∧ ∀ᶠ n in atTop,
      (μ n).mass (fun x => R < |f n x / s n| ∨ R < |g n x / s n|) ≤ η := by
  intro η hη
  obtain ⟨j,hj⟩ := ((tolerance hg he).eventually (gt_mem_nhds hη)).exists
  let R := root γ ε j^2
  refine ⟨R,pow_pos (root_pos hg he j) 2,?_⟩
  filter_upwards [hs,avoid j] with n hn h
  have l : (μ n).mass (fun x => R*s n < abs (|f n x|+|g n x|)) ≤ (root γ ε j)⁻¹ :=
    le_of_not_gt fun a => h ⟨hn,a⟩
  apply le_trans _ (l.trans hj.le)
  apply (μ n).mono
  intro x hx
  rw [abs_of_nonneg (show 0 ≤ |f n x| + |g n x| by positivity)]
  rcases hx with hx|hx
  · rw [abs_div,abs_of_pos hn,lt_div_iff₀ hn] at hx
    exact hx.trans_le (le_add_of_nonneg_right (abs_nonneg _))
  · rw [abs_div,abs_of_pos hn,lt_div_iff₀ hn] at hx
    exact hx.trans_le (le_add_of_nonneg_left (abs_nonneg _))

end
end Erdos104.A0.D4
