import Localisation_II_ShiftFamily_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace LinearPMap
namespace LocalisationII.Separation
open Orbit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →ₗ.[ℂ] H} {M c d : ℝ} {R S : H →L[ℂ] H}

def regScale (M : ℝ) (n : ℕ) := M + ((n:ℝ)+1)

def regOp (c : ℝ) (R : H →L[ℂ] H) : H →L[ℂ] H :=
  (c:ℂ) • (1 - (c:ℂ) • R)

theorem reg_self (ha : IsSelfAdjoint A) (h : InverseAt A c R) : IsSelfAdjoint (regOp c R) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  change ⟪(c:ℂ) • (x - (c:ℂ) • R x),y⟫_ℂ = ⟪x,(c:ℂ) • (y - (c:ℂ) • R y)⟫_ℂ
  rw [inner_smul_left,inner_smul_right,inner_sub_left,inner_sub_right,inner_smul_left,
    inner_smul_right,Complex.conj_ofReal,inverse_symmetry ha h]

omit [CompleteSpace H] in
theorem reg_pair (h : InverseAt A c R) (k : InverseAt A d S) :
    Commute (regOp c R) (regOp d S) := by
  unfold regOp
  apply Commute.smul_left
  apply Commute.smul_right
  exact (Commute.one_left _).sub_left ((Commute.one_right _).sub_right
    (((inverse_swap h k).smul_left _).smul_right _))

theorem scale_limit (ha : IsSelfAdjoint A) (hM : 0 ≤ M) (hf : FloorBound A M)
    {T : ℕ → H →L[ℂ] H} (ht : ∀ n, InverseAt A (regScale M n) (T n)) (x : H) :
    Tendsto (fun n => (regScale M n:ℂ) • T n x) atTop (𝓝 x) := by
  have hd (y : H) (n : ℕ) : ((n:ℝ)+1)*‖T n y‖ ≤ ‖y‖ := by
    simpa only [regScale,add_sub_cancel_left] using inverse_decay hf (ht n) y
  have hb (y : H) (n : ℕ) : ‖(regScale M n:ℂ) • T n y‖ ≤ (M+1)*‖y‖ := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by unfold regScale; positivity)]
    unfold regScale
    have h1 : ‖T n y‖ ≤ ‖y‖ := by nlinarith [hd y n,Nat.cast_nonneg (α := ℝ) n,norm_nonneg (T n y)]
    nlinarith [hd y n]
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨y,hy,hxy⟩ := ha.dense_domain.exists_dist_lt x
    (show 0 < ε/2/(M+2) by positivity)
  rw [dist_eq_norm,lt_div_iff₀ (by positivity)] at hxy
  let u : A.domain := ⟨y,hy⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop
    (‖A u‖/(ε/2)))] with n hn
  have hs : ‖T n (A u)‖ < ε/2 := by
    have hh := (div_lt_iff₀ (show 0 < ε/2 by positivity)).mp hn
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (n:ℝ)+1 by positivity)
    nlinarith [hd (A u) n]
  have hi := (ht n).2 u
  rw [map_add,map_smul] at hi
  change T n (A u) + (regScale M n:ℂ) • T n y = y at hi
  rw [dist_eq_norm]
  have hid : (regScale M n:ℂ) • T n x - x =
      ((regScale M n:ℂ) • T n (x-y) - T n (A u)) - (x-y) := by
    rw [map_sub,smul_sub,eq_sub_of_add_eq' hi]
    abel
  rw [hid]
  exact lt_of_le_of_lt ((norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _))
    (by linarith [hb (x-y) n])

theorem regularizers (ha : IsSelfAdjoint A) (hM : 0 ≤ M) (hf : FloorBound A M) :
    ∃ B : ℕ → H →L[ℂ] H, (∀ n, IsSelfAdjoint (B n)) ∧ (∀ m n, Commute (B m) (B n)) ∧
      ∀ u : A.domain, Tendsto (fun n => B n u) atTop (𝓝 (A u)) := by
  have hl (n : ℕ) : Lower A (regScale M n) :=
    lower_shift (show M+1 ≤ regScale M n by unfold regScale; simp) hf
  choose T ht using fun n => inverse_exists ha (hl n) (by rw [Complex.conj_ofReal]; exact hl n)
  refine ⟨fun n => regOp (regScale M n) (T n),fun n => reg_self ha (ht n),
    fun m n => reg_pair (ht m) (ht n),?_⟩
  intro u
  apply (scale_limit ha hM hf ht (A u)).congr'
  filter_upwards with n
  have hi := (ht n).2 u
  rw [map_add,map_smul] at hi
  change (regScale M n:ℂ) • T n (A u) = (regScale M n:ℂ) •
    ((u:H) - (regScale M n:ℂ) • T n u)
  rw [eq_sub_of_add_eq hi]

end LocalisationII.Separation
