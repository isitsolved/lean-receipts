import B26.ColorStationary

/-!
One-particle derivatives at a maximizing pair. The defect in the
contraction estimate is the sum of two explicit squared norms.
-/
namespace B26.Color
open Finset B26.Fock
open scoped ComplexConjugate
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]

def oneBody (x : State ι) (i j : ι) := innerC (ann i x) (ann j x)

lemma adj_cre (i : ι) (u v : State ι) :
    innerC (cre i u) v = innerC u (ann i v) := by
  simpa [create, annihilate, ite_smul] using
    adj_innerC (fun j => if j = i then 1 else 0) u v

lemma car_energy (e : ι → ℂ) (v : State ι) :
    Fock.sq (create e v) + Fock.sq (annihilate e v) =
      Fock.sq v * (∑ j, ‖e j‖^2) := by
  have h := congrArg (fun t => ip t v) (car_c e v)
  rw [ip_add, ip_smul, adj_c, ip_comm (annihilate e (create e v)), ← adj_c] at h
  rw [mul_comm]
  exact h

lemma residual (u v : State ι) (e : ι → ℂ)
    (h : ∀ j, innerC u (ann j v) = (Fock.sq v : ℂ) * e j) :
    Fock.sq u = Fock.sq v * (∑ j, ‖e j‖^2) +
      Fock.sq ((-1 : ℝ) • annihilate e v + u) + Fock.sq (create e v) := by
  have h1 : innerC u (annihilate e v) = (Fock.sq v : ℂ) * ↑(∑ j, ‖e j‖^2) := by
    simp only [annihilate, innerC_sum', innerC_smul', h, Complex.ofReal_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_left_comm, Complex.conj_mul', Complex.ofReal_pow]
  have h2 : ip (annihilate e v) u = Fock.sq v * ∑ j, ‖e j‖^2 := by
    rw [ip_comm]
    simpa only [innerC, Complex.re_sum, ip, ← Complex.ofReal_mul, Complex.ofReal_re]
      using congrArg Complex.re h1
  rw [sq_expand, h2]
  linarith [car_energy e v]

variable {p q : ℕ} {x y : State ι}

theorem Maximizes.ann_left (h : Maximizes p q x y) (i j : ι) :
    innerC (wedge (ann i x) y) (ann j (wedge x y)) =
      (Fock.sq (wedge x y) : ℂ) * oneBody x i j := by
  rw [← adj_cre, ← cre_wedge_l, ← inner_leftCut, h.left,
    ← Complex.coe_smul, innerC_smul', adj_cre]
  rfl

theorem Maximizes.one_body (h : Maximizes p q x y) (i j : ι) :
    oneBody (wedge x y) i j =
      (Fock.sq (wedge x y) : ℂ) * (oneBody x i j + oneBody y i j) := by
  unfold oneBody
  rw [← adj_cre, ann_wedge h.dx, cre_add, cre_scale, ← cre_wedge_l,
    show ((-1 : ℂ)^p) • cre j (wedge x (ann i y)) = wedge x (cre j (ann i y)) by
      rw [cre_wedge_r h.dx, ← Complex.coe_smul]; push_cast; rfl,
    innerC_add, ← inner_leftCut, ← inner_rightCut, h.left, h.right, ← Complex.coe_smul,
    ← Complex.coe_smul, innerC_smul', innerC_smul', adj_cre, adj_cre, mul_add]

def offset (x y : State ι) (a : ℝ) (i j : ι) :=
  oneBody x i j - (a : ℂ) * (oneBody x i j + oneBody y i j)

def partialAnn (x y : State ι) (a : ℝ) (i : ι) :=
  (-a) • ann i (wedge x y) + wedge (ann i x) y

theorem Maximizes.derivative_square (h : Maximizes p q x y) (a : ℝ) (i : ι) :
    Fock.sq (partialAnn x y a i) =
      Fock.sq (wedge x y) * (∑ j, ‖offset x y a i j‖^2) +
      Fock.sq ((-1 : ℝ) • annihilate (offset x y a i) (wedge x y) + partialAnn x y a i) +
      Fock.sq (create (offset x y a i) (wedge x y)) := by
  apply residual
  intro j
  rw [partialAnn, innerC_add, ← Complex.coe_smul, innerC_smul, h.ann_left]
  change conj ((-a : ℝ) : ℂ) * oneBody (wedge x y) i j + _ = _
  rw [h.one_body, offset, Complex.conj_ofReal, Complex.ofReal_neg]
  ring

theorem Maximizes.derivative_le (h : Maximizes p q x y) (a : ℝ) :
    Fock.sq (wedge x y) * (∑ i, ∑ j, ‖offset x y a i j‖^2) ≤
      ∑ i, Fock.sq (partialAnn x y a i) := by
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [h.derivative_square]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (sq_nn _)) (sq_nn _)


lemma ann_bilinear {w : State ι} (hx : Degree p x) :
    ∑ i, ip (ann i w) (wedge (ann i x) y) = (p:ℝ) * ip (wedge x y) w := by
  simp_rw [ip_comm (ann _ w), ← adjoint, ← cre_wedge_l]
  rw [← ip_sum, ← wedge_lsum, number hx, wedge_singleL, ip_smul]

/-- An inequality in the original derivative norms and one-particle
matrices, valid in every dimension. -/
theorem Maximizes.derivative (h : Maximizes p q x y) (a : ℝ) :
    Fock.sq (wedge x y) *
      (2*a*p - a^2*(p+q) + ∑ i, ∑ j, ‖offset x y a i j‖^2) ≤
        ∑ i, Fock.sq (wedge (ann i x) y) := by
  have he := h.derivative_le a
  simp only [partialAnn, sq_expand, sum_add_distrib, ← sum_mul, ← mul_sum,
    ann_trace (wedge_deg h.dx h.dy), ann_bilinear h.dx, Nat.cast_add] at he
  unfold Fock.sq at *
  linarith

end
end B26.Color
