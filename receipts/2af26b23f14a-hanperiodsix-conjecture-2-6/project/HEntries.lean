import HCertificate

/-! The three entries on the leading edge of each pair of blocks. -/
namespace Han.Cert
open Polynomial

private theorem v_dil (r : ℤ[X]) : van (dbl r) = dbl (diff r) := by
  simp only [van, diff, dbl, sub_comp, mul_comp, X_comp, sub_mul, one_mul]

private theorem v_X (f : ℤ[X]) : van (X * f) = X * van f := by unfold van; ring

private theorem ve {g : ℕ → ℤ} (hg : Model g) (p : ℤ[X]) :
    v0 g (dbl p) = -E g 1 (diff p) := by
  rw [v0, v_dil, fm_dil hg]
  omega

private theorem vo {g : ℕ → ℤ} (hg : Model g) (p : ℤ[X]) :
    2 * v1 g (dbl p) = E g 2 (diff p) - E g 1 (diff p) := by
  have h := fm_van_mul_even g hg (dbl p) X
  rw [mul_comm (van _), v_dil, fm_X_dil hg] at h
  rw [v1, v_dil, fm_X_dil hg]
  omega

private theorem ve' {g : ℕ → ℤ} (hg : Model g) (p : ℤ[X]) :
    v1 g (X * dbl p) = -E g 2 (diff p) := by
  rw [v1, v_X, v_dil, ← mul_assoc, ← pow_two,
    show (X:ℤ[X])^2 = dbl X by simp [dbl], ← dil_mul, fm_dil hg, E_X, show 1+1=(2:ℕ) by rfl]
  omega

private theorem beta_diag {g : ℕ → ℤ} (hg : Model g) (p : ℤ[X]) :
    beta g (dbl p) (dbl p) = -E g 1 (diff p * diff p) := by
  rw [beta, v_dil, ← dil_mul, fm_dil hg]
  omega

private theorem beta_succ {g : ℕ → ℤ} (hg : Model g) (p : ℤ[X]) :
    2 * beta g (dbl p) (X * dbl p) = E g 2 (diff p * diff p) - E g 1 (diff p * diff p) := by
  have h := fm_van_mul_even g hg (dbl p) (van (X*dbl p))
  have h1 : fm g (van (dbl p) * van (X*dbl p)) =
      E g 2 (diff p * diff p) - E g 1 (diff p * diff p) := by
    rw [v_X, v_dil, mul_left_comm _ X, ← dil_mul, fm_X_dil hg]
  rw [beta, h1]
  rw [h1] at h
  omega

private theorem scA (a x y : ℤ) (ha : 4 ∣ a-2) :
    4 ∣ 17 * a + 2 * (4*x*x + 3*x*y + 3*y*x - 2*y*y) - 2 := by
  obtain ⟨d, hd⟩ := ha
  refine ⟨17*d + 8 + 2*x*x + 3*x*y - y*y, ?_⟩
  rw [show a = 2+4*d by omega]
  ring

private theorem scB (a x y : ℤ) (ha : 8 ∣ a-4*x) (hy : 2 ∣ y+x-1) :
    8 ∣ 17 * a + 2 * (4*x*x + 3*x*y + 3*y*x - 2*y*y) - 4 := by
  obtain ⟨d, hd⟩ := ha
  obtain ⟨j, hj⟩ := hy
  refine ⟨17*d - 2*j^2 + 5*j*x - 2*j - x^2 + 11*x - 1, ?_⟩
  rw [show a = 4*x+8*d by omega, show y = 1-x+2*j by omega]
  ring

private theorem scC (a x y w : ℤ) (ha : 4 ∣ a) (hy : 2 ∣ y+x-1) (hw : 2 ∣ w-x) :
    4 ∣ 17*a + 2*(4*x*y+3*x*w+3*y*y-2*y*w) - 2 := by
  obtain ⟨d, hd⟩ := ha
  obtain ⟨j, hj⟩ := hy
  obtain ⟨k, hk⟩ := hw
  refine ⟨17*d + 6*j^2 - 4*j*k - 4*j*x + 6*j + 5*k*x - 2*k + 2*x^2 - 2*x + 1, ?_⟩
  rw [hd, show y = 1-x+2*j by omega, show w = x+2*k by omega]
  ring

theorem first_a (g : ℕ → ℤ) (hg : Model g) (l : ℕ) :
    4 ∣ sm g q (6*l) (6*l) - 2 := by
  have e : q (6*l) = qa l := by simpa using q_a l 0 (by decide)
  rw [sm, e, qa, sch]
  apply scA
  rw [beta_diag hg]
  have := a_cert hg l
  omega

theorem first_b (g : ℕ → ℤ) (hg : Model g) (l : ℕ) :
    8 ∣ sm g q (6*l+2) (6*l+2) - 4 := by
  have e : q (6*l+2) = qb l := by simpa using q_b l 0 (by decide)
  rw [sm, e, qb, sch]
  obtain ⟨h₁,h₂,_,_⟩ := b_cert hg l
  apply scB
  · rw [beta_diag hg, ve hg]; omega
  · rw [ve hg]
    have := vo hg (X*P l)
    omega

theorem first_c (g : ℕ → ℤ) (hg : Model g) (l : ℕ) :
    4 ∣ sm g q (6*l+2) (6*l+3) - 2 := by
  have e : q (6*l+2) = qb l := by simpa using q_b l 0 (by decide)
  have f : q (6*l+3) = X * qb l := by simpa using q_b l 1 (by decide)
  rw [sm, e, f, qb, sch, show v0 g (X * dbl (X*P l)) = v1 g (dbl (X*P l)) by rw [v0, v1, v_X]]
  obtain ⟨_,h₂,h₃,h₄⟩ := b_cert hg l
  apply scC
  · have := beta_succ hg (X*P l)
    omega
  · rw [ve hg]
    have := vo hg (X*P l)
    omega
  · rw [ve' hg, ve hg]; omega

end Han.Cert
