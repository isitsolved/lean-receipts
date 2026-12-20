import B26.SelfTransfer

/-!
Subtract a multiple of the created orbital before applying the bound
at a different cut. The same contracted vector occurs in both terms.
-/
namespace B26.Color
open Finset B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {k p r : ℕ} {x y : State ι} {D : ℝ}

def centered (y x : State ι) (i : ι) (a : ℝ) : State ι :=
  (-a) • cre i x + rightCut (ann i y) (wedge y x)

theorem Maximizes.centered_inner (h : Maximizes (k+1) p y x)
    (hf : 0 < Fock.sq (wedge y x)) (hk : Even k)
    (i : ι) (a : ℝ) (u : State ι) :
    ip (wedge y u) (centered y x i a) =
      (Fock.sq (wedge y x) - a) * ip u (rightCut (ann i y) x) := by
  have hv := ann_deg h.dx i
  have hs : wedge (ann i y) y = wedge y (ann i y) := by
    rw [wedge_swap hv h.dx, (hk.mul_right _).neg_one_pow, one_smul]
  have h0 := h.orthogonal hf (Nat.odd_iff.mp hk.add_one)
  have h1 : ip (wedge y u) (cre i x) = ip u (rightCut (ann i y) x) := by
    rw [ip_comm, adjoint, ann_wedge h.dx, hk.add_one.neg_one_pow,
      show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by simp, Complex.coe_smul, ip_comm,
      ip_add, ip_smul, ← cut_adjoint, ← cut_adjoint, h0]
    simp [ip]
  have h2 : ip (wedge y u) (rightCut (ann i y) (wedge y x)) =
      Fock.sq (wedge y x) * ip u (rightCut (ann i y) x) := by
    rw [cut_adjoint, ← wedge_assoc hv, hs, wedge_assoc h.dx, ← cut_adjoint,
      h.right, ip_comm, ip_smul, ip_comm x, ← cut_adjoint]
  rw [centered, ip_comm, ip_add, ip_smul, ip_comm (cre i x), ip_comm _ (wedge y u),
    h1, h2]
  ring

theorem Maximizes.centered_one (h : Maximizes (k+1) p y x)
    (hf : 0 < Fock.sq (wedge y x)) (hk : Even k) {B : ℝ}
    (hb : 0 ≤ B) (bound : Bound ι (k+1) (p-k) B) (hle : k ≤ p)
    (i : ι) (a : ℝ) :
    (Fock.sq (wedge y x) - a)^2 * Fock.sq (rightCut (ann i y) x) ≤
      B * Fock.sq (centered y x i a) := by
  let u := rightCut (ann i y) x
  have hu : Degree (p-k) u :=
    rightCut_degree (ann_deg h.dx i) (by rw [Nat.add_sub_of_le hle]; exact h.dy)
  have hm := bound y u h.dx hu
  rw [h.nx, mul_one] at hm
  have ht := (ip_sq (wedge y u) (centered y x i a)).trans
    (mul_le_mul_of_nonneg_right hm (sq_nn _))
  rw [h.centered_inner hf hk] at ht
  change ((Fock.sq (wedge y x) - a) * Fock.sq u)^2 ≤ _ at ht
  change _ * Fock.sq u ≤ _
  rcases (sq_nn u).eq_or_lt with h0|h0
  · rw [← h0, mul_zero]
    exact mul_nonneg hb (sq_nn _)
  apply le_of_mul_le_mul_right _ h0
  linarith only [ht]

lemma center_cross (hy : Degree (k+1) y) (hk : Even k) (x : State ι) :
    ∑ i, ip (cre i x) (rightCut (ann i y) (wedge y x)) =
      ((k+1:ℕ):ℝ) * Fock.sq (wedge y x) := by
  have e (i : ι) : wedge (ann i y) (cre i x) = wedge (cre i (ann i y)) x := by
    rw [cre_wedge_r (ann_deg hy i),hk.neg_one_pow,one_smul,cre_wedge_l]
  simp_rw [cut_adjoint, e]
  rw [← ip_sum, ← wedge_lsum, number hy, wedge_singleL, ip_smul]
  rfl

theorem Maximizes.centered_sum (h : Maximizes (k+1) p y x)
    (hd : Fintype.card ι = k+1+p+r) (hk : Even k) (a : ℝ) :
    ∑ i, Fock.sq (centered y x i a) =
      cutOverlap (wedge y x) y - 2*a*((k+1:ℕ):ℝ)*Fock.sq (wedge y x)
        + a^2*(((k+1:ℕ):ℝ)+r) := by
  simp only [centered,sq_expand,sum_add_distrib,← sum_mul,← mul_sum,
    center_cross h.dx hk,cre_trace h.dy,h.ny,hd,cutOverlap,Nat.cast_add]
  ring

theorem Maximizes.centered_transfer (h : Maximizes (k+1) p y x)
    (hd : Fintype.card ι = k+1+p+r)
    (hf : 0 < Fock.sq (wedge y x)) (hk : Even k)
    {B : ℝ}
    (hb : 0 ≤ B) (bound : Bound ι (k+1) (p-k) B) (hle : k ≤ p) (a : ℝ) :
    (Fock.sq (wedge y x) - a)^2 * cutOverlap x y ≤
      B *
        (cutOverlap (wedge y x) y - 2*a*((k+1:ℕ):ℝ)*Fock.sq (wedge y x)
          + a^2*(((k+1:ℕ):ℝ)+r)) := by
  rw [← h.centered_sum hd hk a, cutOverlap, mul_sum, mul_sum]
  exact sum_le_sum fun i _ => h.centered_one hf hk hb bound hle i a

theorem Worst.centered_inner (h : Worst (k+1) p r y x D) (hk : Even k)
    (i : ι) (a : ℝ) (u : State ι) :
    ip (wedge y u) (centered y x i a) =
      (Fock.sq (wedge y x) - a) * ip u (rightCut (ann i y) x) :=
  h.toMaximizes.centered_inner h.positive hk i a u

theorem Worst.centered_one (h : Worst (k+1) p r y x D) (hk : Even k) (hle : k ≤ p)
    (i : ι) (a : ℝ) :
    (Fock.sq (wedge y x) - a)^2 * Fock.sq (rightCut (ann i y) x) ≤
      D * factor (k+1) (p-k) (r+k) * Fock.sq (centered y x i a) :=
  h.toMaximizes.centered_one h.positive hk
    (mul_nonneg (zero_le_one.trans h.large.le) (factor_pos ..).le)
    (h.controls (k+1) (p-k) (r+k) (by have := h.dim; omega)) hle i a

theorem Worst.centered_sum (h : Worst (k+1) p r y x D) (hk : Even k) (a : ℝ) :
    ∑ i, Fock.sq (centered y x i a) =
      cutOverlap (wedge y x) y - 2*a*((k+1:ℕ):ℝ)*Fock.sq (wedge y x)
        + a^2*(((k+1:ℕ):ℝ)+r) :=
  h.toMaximizes.centered_sum h.dim hk a

theorem Worst.centered_transfer (h : Worst (k+1) p r y x D) (hk : Even k)
    (hle : k ≤ p) (a : ℝ) :
    (Fock.sq (wedge y x) - a)^2 * cutOverlap x y ≤
      D * factor (k+1) (p-k) (r+k) *
        (cutOverlap (wedge y x) y - 2*a*((k+1:ℕ):ℝ)*Fock.sq (wedge y x)
          + a^2*(((k+1:ℕ):ℝ)+r)) :=
  h.toMaximizes.centered_transfer h.dim h.positive hk
    (mul_nonneg (zero_le_one.trans h.large.le) (factor_pos ..).le)
    (h.controls (k+1) (p-k) (r+k) (by have := h.dim; omega)) hle a

end
end B26.Color
