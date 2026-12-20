import E19.Blocks
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-!
# Spectral estimates for the two remaining row slices

We express all upper bounds on a squared operator norm as Löwner
inequalities against scalar matrices. This also covers singular slices.
-/
noncomputable section
namespace E19.Spectral
open Matrix Frames
open scoped ComplexOrder MatrixOrder ComplexConjugate
variable {n : Type} [Fintype n] [DecidableEq n]

theorem real_trace {A : Mat n} (h : A.IsHermitian) :
    A.trace.re = ∑ i, h.eigenvalues i := by
  rw [h.trace_eq_sum_eigenvalues]
  simp [Complex.re_sum]

theorem cycle {U : Mat n} (hu : U ∈ unitaryGroup n ℂ) (M : Mat n) :
    (Uᴴ * M * U).trace = M.trace := by
  rw [trace_mul_cycle, right hu, Matrix.one_mul]

theorem square_trace {A : Mat n} (h : A.IsHermitian) :
    (A*A).trace.re = ∑ i, (h.eigenvalues i)^2 := by
  obtain ⟨U,hu,he⟩ := diagonalize h
  have hm : Uᴴ * (A*A) * U = (Uᴴ*A*U) * (Uᴴ*A*U) := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U Uᴴ, right hu, Matrix.one_mul]
  rw [← cycle hu (A*A), hm, he, diagonal_mul_diagonal, trace_diagonal, Complex.re_sum]
  simp [pow_two]

omit [Fintype n] in
private theorem scalar_diag (a : ℝ) :
    a • (1 : Mat n) = diagonal fun _ => (a : ℂ) := by
  ext i j
  by_cases h : i = j <;> simp [h, Complex.real_smul]

theorem sandwich {A : Mat n} (h : A.IsHermitian) {a b : ℝ}
    (ha : ∀ i, a ≤ h.eigenvalues i) (hb : ∀ i, h.eigenvalues i ≤ b) :
    a • (1 : Mat n) ≤ A ∧ A ≤ b • (1 : Mat n) := by
  obtain ⟨U,hu,he⟩ := diagonalize h
  let D := diagonal fun i => (h.eigenvalues i : ℂ)
  have h₁ : (D - a • 1).PosSemidef := by
    unfold D
    rw [scalar_diag, diagonal_sub]
    apply Matrix.PosSemidef.diagonal
    intro i
    exact sub_nonneg.mpr (Complex.le_def.mpr ⟨ha i,rfl⟩)
  have h₂ : (b • 1 - D).PosSemidef := by
    rw [scalar_diag]
    unfold D
    rw [diagonal_sub]
    apply Matrix.PosSemidef.diagonal
    intro i
    exact sub_nonneg.mpr (Complex.le_def.mpr ⟨hb i,rfl⟩)
  have e : U * D * Uᴴ = A := by
    unfold D
    rw [← he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, right hu, Matrix.one_mul,
      Matrix.mul_assoc, right hu, Matrix.mul_one]
  constructor
  · have hm := h₁.mul_mul_conjTranspose_same U
    rw [Matrix.mul_sub, Matrix.sub_mul, e, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, right hu] at hm
    exact sub_nonneg.mp hm.nonneg
  · have hm := h₂.mul_mul_conjTranspose_same U
    rw [Matrix.mul_sub, Matrix.sub_mul, e, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, right hu] at hm
    exact sub_nonneg.mp hm.nonneg

theorem trace_bound {A : Mat n} (hp : A.PosSemidef) : A ≤ A.trace.re • 1 := by
  refine (sandwich hp.isHermitian hp.eigenvalues_nonneg ?_).2
  intro i
  rw [real_trace hp.isHermitian]
  exact Finset.single_le_sum (fun j _ => hp.eigenvalues_nonneg j) (Finset.mem_univ i)

theorem two {M : Mat Two} (h : M.IsHermitian) :
    ∃ r w : ℝ, w ≤ r ∧ w • (1 : Mat Two) ≤ M ∧ M ≤ r • (1 : Mat Two) ∧
      M.trace.re = r+w ∧ (M*M).trace.re = r^2+w^2 := by
  rw [real_trace h, square_trace h, Fin.sum_univ_two, Fin.sum_univ_two]
  rcases le_total (h.eigenvalues 0) (h.eigenvalues 1) with he|he
  · have e := sandwich h (a := h.eigenvalues 0) (b := h.eigenvalues 1)
      (by intro i; fin_cases i <;> first | exact he | exact le_rfl)
      (by intro i; fin_cases i <;> first | exact he | exact le_rfl)
    exact ⟨_,_,he,e.1,e.2,add_comm _ _,add_comm _ _⟩
  · have e := sandwich h (a := h.eigenvalues 1) (b := h.eigenvalues 0)
      (by intro i; fin_cases i <;> first | exact he | exact le_rfl)
      (by intro i; fin_cases i <;> first | exact he | exact le_rfl)
    exact ⟨_,_,he,e.1,e.2,rfl,rfl⟩

theorem from_moments {M : Mat Two} (h : M.IsHermitian) {s t : ℝ} (hst : t ≤ s)
    (h₁ : M.trace.re = s+t) (h₂ : (M*M).trace.re = s^2+t^2) : M ≤ s • 1 := by
  obtain ⟨r,w,hw,_,hr,h₃,h₄⟩ := two h
  have e : r+w = s+t := h₃.symm.trans h₁
  have e' : r-w = s-t := by
    refine (sq_eq_sq₀ (sub_nonneg.mpr hw) (sub_nonneg.mpr hst)).mp ?_
    linarith only [h₂,h₄,congrArg (fun x : ℝ => x^2) e]
  rwa [show s = r by linarith only [e,e']]

omit [Fintype n] [DecidableEq n] in
theorem diag_le {A B : Mat n} (h : A ≤ B) (i : n) : (A i i).re ≤ (B i i).re := by
  have he := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)).diag_nonneg (i := i)
  exact (Complex.le_def.mp (sub_nonneg.mp he)).1

theorem cross {A B : Matrix n Two ℂ} {r : ℝ} (h : Aᴴ*A + Bᴴ*B ≤ r • 1) :
    (A*Bᴴ)ᴴ * (A*Bᴴ) ≤ (r/2)^2 • 1 := by
  let R : Mat n := (r/2) • 1 - B*Bᴴ
  have h₁ := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)).mul_mul_conjTranspose_same B
  have h₂ := Matrix.posSemidef_conjTranspose_mul_self R
  have he : (r/2)^2 • (1 : Mat n) - (A*Bᴴ)ᴴ * (A*Bᴴ) =
      B * (r • 1 - (Aᴴ*A + Bᴴ*B)) * Bᴴ + Rᴴ * R := by
    unfold R
    simp only [conjTranspose_mul, conjTranspose_sub, conjTranspose_smul, star_trivial,
      conjTranspose_conjTranspose, conjTranspose_one, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
    module
  apply sub_nonneg.mp
  rw [he]
  exact (h₁.add h₂).nonneg

end E19.Spectral
