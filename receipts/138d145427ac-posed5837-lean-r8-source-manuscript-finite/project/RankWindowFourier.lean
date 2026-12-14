import RankWindow
import TraceWindow

/-! §§8–9. The nonaffine branch. We expose the input tolerances for
(9), (16), (17), (18), keeping the constants in (19) unrestricted. -/
noncomputable section
namespace Trinomial.RankWindow
variable {J : ℕ} {D Y S : ℕ → ℤ} {Q L δ u : ℤ} {a c ℓ t B ε κ η g₀ : ℝ}
  {G U : ℕ → ℝ}

def Approx16 (J : ℕ) (D Y : ℕ → ℤ) (G : ℕ → ℝ) (a t ℓ ε : ℝ) :=
  ∀ n : ℕ, 1 ≤ n → n ≤ J →
    |(Y n:ℝ) - (a*(D n-t)+n*t - 2*n/ℓ*G n)| ≤ ε

def Approx19 (J : ℕ) (D : ℕ → ℤ) (G : ℕ → ℝ) (c t μ A F E : ℝ) :=
  ∀ n : ℕ, 1 ≤ n → n ≤ J →
    |(n:ℝ)*G n - (μ*c*(D n-t)+A*n+F)| ≤ E

lemma remove_constant (h16 : Approx16 J D Y G a t ℓ ε)
    (h9 : ∀ n : ℕ, 1 ≤ n → n ≤ J → |2*n/ℓ*(G n-g₀)| ≤ κ) :
    ∀ n : ℕ, 1 ≤ n → n ≤ J →
      |(Y n:ℝ) - (a*D n+(t-2/ℓ*g₀)*n + (-a*t))| ≤ ε+κ := by
  intro n h1 h2
  have hx := abs_le.mp (h16 n h1 h2)
  have hy := abs_le.mp (h9 n h1 h2)
  simp only [div_eq_mul_inv] at *
  apply abs_le.mpr
  constructor <;> linarith

/-- Exact finite version of (19) after the inputs from (6), (9), (16) and
(18). The Fourier error is not multiplied by the unknown dependence slope. -/
theorem equation19 (hn : ¬ Affine J (fun n => (D n:ℝ)))
    (hc : IsCoprime Q L) (hc' : c ≠ 0) (hl : 0 < ℓ)
    (hs : ∀ n : ℕ, 1 ≤ n → n ≤ J → Q ∣ S n - δ)
    (hd : ∀ n : ℕ, 1 ≤ n → n ≤ J → Q ∣ L*D n - u)
    (hy : ∀ n : ℕ, 1 ≤ n → n ≤ J → Y n = n*(2*S n-D n))
    (h9 : ∀ n : ℕ, 1 ≤ n → n ≤ J → |2*n/ℓ*(G n-g₀)| ≤ κ)
    (h16 : Approx16 J D Y G a t ℓ ε)
    (h18 : ∀ n : ℕ, 1 ≤ n → n ≤ J → |(D n:ℝ)-t| ≤ B)
    (h : 32*B*(ε+κ) < (Q:ℝ)^2) :
    ∃ μ A F : ℝ, Approx19 J D G c t μ A F (ℓ/2*ε) := by
  obtain ⟨r,p,q,hdep⟩ := rank_relation hn (congruences hc hs hd hy) h18
    (remove_constant h16 h9) h
  refine ⟨ℓ/2*(a-r)/c, ℓ/2*(t-p), ℓ/2*(-q-r*t), ?_⟩
  intro n h1 h2
  have hz := hdep n h1 h2
  have he : (n:ℝ)*G n - (ℓ/2*(a-r)/c*c*(D n-t)+ℓ/2*(t-p)*n+ℓ/2*(-q-r*t)) =
      ℓ/2*((Y n:ℝ)-(a*(D n-t)+n*t-2*n/ℓ*G n)) := by
    rw [div_mul_cancel₀ _ hc']
    field_simp
    linarith [congrArg (fun z : ℝ => ℓ*z) hz]
  rw [he,abs_mul,abs_of_pos (show 0 < ℓ/2 by positivity)]
  exact mul_le_mul_of_nonneg_left (h16 n h1 h2) (by positivity)

def normalized (G U : ℕ → ℝ) (μ : ℝ) (n : ℕ) :=
  (G n - μ*U n)/(1+|μ|)

lemma normalized_bound (G U : ℕ → ℝ) (μ : ℝ) (n : ℕ) :
    |normalized G U μ n| ≤ |G n| + |U n| := by
  rw [normalized,abs_div,abs_of_pos (show 0 < 1+|μ| by positivity)]
  apply (div_le_iff₀ (by positivity)).mpr
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  nlinarith [abs_nonneg (U n),mul_nonneg (abs_nonneg (G n)) (abs_nonneg μ)]

/-- Equation (20). Uniform tolerances need no estimate on |μ|. -/
theorem equation20 {μ A F E : ℝ} (h19 : Approx19 J D G c t μ A F E)
    (h17 : ∀ n : ℕ, 1 ≤ n → n ≤ J → |U n - c*(D n-t)/n| ≤ η) :
    ∀ n : ℕ, 1 ≤ n → n ≤ J →
      |normalized G U μ n - (A/(1+|μ|) + (F/(1+|μ|))/n)| ≤ max E η := by
  intro n h1 h2
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast h1
  have hn0 : 0 < (n:ℝ) := by linarith
  have hp : 0 < 1+|μ| := by positivity
  let x := (n:ℝ)*G n-(μ*c*(D n-t)+A*n+F)
  let y := U n-c*(D n-t)/n
  have hx : |x/(n:ℝ)| ≤ max E η := by
    rw [abs_div,abs_of_pos hn0]
    exact (div_le_self (abs_nonneg _) hn).trans ((h19 n h1 h2).trans (le_max_left _ _))
  have hy : |y| ≤ max E η := (h17 n h1 h2).trans (le_max_right _ _)
  have he : normalized G U μ n - (A/(1+|μ|) + (F/(1+|μ|))/n) =
      (x/n - μ*y)/(1+|μ|) := by
    unfold normalized x y
    field_simp
    ring
  rw [he,abs_div,abs_of_pos hp]
  apply (div_le_iff₀ hp).mpr
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  linarith [mul_le_mul_of_nonneg_left hy (abs_nonneg μ)]

/-- Explicit control of the normalized constants from the first two samples. -/
theorem constants20 {μ A F E C : ℝ} (hj : 2 ≤ J)
    (h15 : ∀ n : ℕ, 1 ≤ n → n ≤ 2 → |G n|+|U n| ≤ C)
    (h20 : ∀ n : ℕ, 1 ≤ n → n ≤ J → |normalized G U μ n-(A+F/n)| ≤ E) :
    |A|+|F| ≤ 7*(C+E) := by
  have h1 := abs_le.mp (h20 1 le_rfl (by omega))
  have h2 := abs_le.mp (h20 2 (by decide) hj)
  have hx := abs_le.mp ((normalized_bound G U μ 1).trans (h15 1 le_rfl (by decide)))
  have hy := abs_le.mp ((normalized_bound G U μ 2).trans (h15 2 (by decide) le_rfl))
  norm_num at h1 h2
  have ha : |A| ≤ 3*(C+E) := abs_le.mpr ⟨by linarith, by linarith⟩
  have hf : |F| ≤ 4*(C+E) := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

#print axioms equation19
#print axioms equation20
#print axioms constants20
end Trinomial.RankWindow
