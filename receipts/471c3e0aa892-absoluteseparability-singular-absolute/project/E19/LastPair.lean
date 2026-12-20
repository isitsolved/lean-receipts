import E19.Assembly
import E19.Contraction
import E19.Spectral

/-!
# The last pair from the two moments alone

The compression and Frobenius estimates are both matrix inequalities.
Taking the smaller scalar multiple of the identity retains both bounds
in the scalar certificate.
-/
noncomputable section
namespace E19
open Matrix Spectral
open scoped ComplexOrder MatrixOrder

variable {m n : Type} [Fintype m] [Fintype n]

def Moments (X : Mat n) (s t : ℝ) : Prop :=
  X.trace.re = s+t ∧ (X*X).trace.re = s^2+t^2

theorem moments_gram (X : Matrix m n ℂ) (s t : ℝ) :
    Moments (X*Xᴴ) s t ↔ Moments (Xᴴ*X) s t := by
  have h : trace (X*Xᴴ*(X*Xᴴ)) = trace (Xᴴ*X*(Xᴴ*X)) := by
    rw [Matrix.mul_assoc X, trace_mul_comm X]
    simp only [Matrix.mul_assoc]
  unfold Moments
  rw [trace_mul_comm X, h]

theorem Moments.conjugate [DecidableEq n] {X U : Mat n} {s t : ℝ}
    (h : Moments X s t) (hu : U ∈ unitaryGroup n ℂ) : Moments (U*X*Uᴴ) s t := by
  have htr (Y : Mat n) : trace (U*Y*Uᴴ) = trace Y := by
    rw [trace_mul_cycle, Frames.left hu, Matrix.one_mul]
  have he : U*X*Uᴴ * (U*X*Uᴴ) = U*(X*X)*Uᴴ := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, Frames.left hu, Matrix.one_mul]
  unfold Moments
  rw [htr, he, htr]
  exact h

namespace Spectral

variable [DecidableEq n]

private theorem simultaneous (X : Mat n) (r : ℝ) (h : Xᴴ*X ≤ (r/2)^2 • 1) :
    ∃ T : ℝ, 4*T^2 ≤ r^2 ∧ T^2 ≤ (Xᴴ*X).trace.re ∧ Xᴴ*X ≤ T^2 • 1 := by
  have hp := Matrix.posSemidef_conjTranspose_mul_self X
  have htr : 0 ≤ (Xᴴ*X).trace.re := (Complex.le_def.mp hp.trace_nonneg).1
  let v := min ((r/2)^2) (Xᴴ*X).trace.re
  have hv : (Real.sqrt v)^2 = v := Real.sq_sqrt (le_min (sq_nonneg _) htr)
  refine ⟨Real.sqrt v, ?_⟩
  rw [hv]
  refine ⟨?_, min_le_right _ _, ?_⟩
  · linarith only [show v ≤ (r/2)^2 from min_le_left _ _]
  · unfold v
    rcases le_total ((r/2)^2) (Xᴴ*X).trace.re with le|le
    · rw [min_eq_left le]; exact h
    · rw [min_eq_right le]; exact trace_bound hp

theorem last_pair [DecidableEq m] (i j : m) (A B : Matrix n Two ℂ)
    {s t p b d c : ℝ} (hst : t ≤ s) (hp : 0 ≤ p) (hc : 0 < c)
    (hA : ((Aᴴ*A) 1 1).re = b) (hB : ((Bᴴ*B) 1 1).re = d)
    (hm : Moments (Aᴴ*A + Bᴴ*B + single 1 1 (p : ℂ)) s t)
    (hc2 : 4*c^2 = s^2+t^2+Certificate.K*(s-t)^2) :
    Separable (block i j ((c-p*b/c) • (1 : Mat n)) (A*Bᴴ) ((c-p*d/c) • 1)) := by
  let M := Aᴴ*A + Bᴴ*B
  have ha := Matrix.posSemidef_conjTranspose_mul_self A
  have hb := Matrix.posSemidef_conjTranspose_mul_self B
  have hbn : 0 ≤ b := hA ▸ (Complex.le_def.mp (ha.diag_nonneg (i := 1))).1
  have hdn : 0 ≤ d := hB ▸ (Complex.le_def.mp (hb.diag_nonneg (i := 1))).1
  have hm' : (M + single 1 1 (p : ℂ)).IsHermitian := by
    unfold Matrix.IsHermitian M
    simp
  have hmax := diag_le (from_moments hm' hst hm.1 hm.2) 1
  have hlo : p + (M 1 1).re ≤ s := by
    simpa [Complex.real_smul, add_comm] using hmax
  obtain ⟨r,w,_,hmin,hupper,h₃,h₄⟩ := two (ha.add hb).isHermitian
  have hw : w ≤ (M 1 1).re := by simpa [M, Complex.real_smul] using diag_le hmin 1
  obtain ⟨T,ho,hf,ht⟩ := simultaneous (A*Bᴴ) r (cross hupper)
  obtain ⟨h₁,h₂,hprod⟩ := Certificate.matrix_certificate A B 1 M rfl hst hp hc
    hbn hdn hA hB hlo hw hm.1 hm.2 h₃ h₄ ho hf hc2
  exact Phase.contraction i j h₁ h₂
    (ht.trans (smul_le_smul_of_nonneg_right hprod Matrix.PosSemidef.one.nonneg))

end Spectral
end E19
