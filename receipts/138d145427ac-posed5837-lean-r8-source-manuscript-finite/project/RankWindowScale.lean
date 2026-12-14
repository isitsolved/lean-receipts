import RankWindowTrace

/-! §8. Explicit scaling of the nonaffine determinant test.
No asymptotic notation or size assumptions on unspecified constants. -/
noncomputable section
namespace Trinomial.RankWindow
variable {J : ℕ} {D : ℕ → ℤ} {Q : ℤ} {α ℓ M C₁ C₂ t E q₀ : ℝ}

def size18 (J : ℕ) (M α ℓ C₁ : ℝ) := C₁*J^2*ℓ*Real.sqrt (M/α)
def sizeError (J : ℕ) (M α ℓ C₂ : ℝ) := C₂*J^3*Real.sqrt (α*M)/ℓ

theorem nonaffine_ratio (hn : ¬ Affine J (fun n => (D n:ℝ)))
    (hd : ∀ n, 1 ≤ n → n+2 ≤ J → Q ∣ d2 D n) (hQ : 0 < Q)
    (hM : 0 < M) (ha : 0 < α)
    (h18 : ∀ n : ℕ, 1 ≤ n → n ≤ J → |(D n:ℝ)-t| ≤ size18 J M α ℓ C₁) :
    (Q:ℝ)^2 * α ≤ 16*C₁^2*J^4*ℓ^2*M := by
  obtain ⟨m,hm,hm',hm0⟩ := witness hn
  have hmQ : Q ≤ |d2 D m| := by
    have h := Int.natAbs_le_of_dvd_ne_zero (hd m hm hm') hm0
    have h' : |Q| ≤ |d2 D m| := by
      rw [← Int.natCast_natAbs,← Int.natCast_natAbs]
      exact_mod_cast h
    exact (le_abs_self _).trans h'
  have hb : (Q:ℝ) ≤ 4*size18 J M α ℓ C₁ :=
    (show (Q:ℝ) ≤ |(d2 D m:ℝ)| by exact_mod_cast hmQ).trans (d2_size h18 hm hm')
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (show 0 ≤ (Q:ℝ) by positivity) hb 2) ha.le).trans_eq ?_
  unfold size18
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  field_simp
  ring

theorem scale_identity (hM : 0 < M) (ha : 0 < α) (hl : 0 < ℓ) :
    32 * size18 J M α ℓ C₁ * sizeError J M α ℓ C₂ = 32*C₁*C₂*J^5*M := by
  unfold size18 sizeError
  have hs : Real.sqrt (M/α) * Real.sqrt (α*M) = M := by
    rw [← Real.sqrt_mul (by positivity),show M/α*(α*M)=M*M by field_simp,
      Real.sqrt_mul_self hM.le]
  calc
    _ = 32*C₁*C₂*J^5*(Real.sqrt (M/α) * Real.sqrt (α*M)) := by field_simp
    _ = _ := by rw [hs]

/-- The input q₀ M/(log M)^2 is the §7 lower bound. If J = H^6,
the remaining numerical condition involves H^30 (log M)^4 / M. -/
theorem size_test (hM : 1 < M) (ha : 0 < α) (hl : 0 < ℓ)
    (h₁ : 0 ≤ C₁) (hq : 0 < q₀)
    (h7 : q₀*M / (Real.log M)^2 ≤ (Q:ℝ))
    (hsmall : 32*C₁*C₂*J^5*(Real.log M)^4 < q₀^2*M)
    (he : E ≤ sizeError J M α ℓ C₂) :
    32 * size18 J M α ℓ C₁ * E < (Q:ℝ)^2 := by
  have hm : 0 < M := by linarith
  have hlog := Real.log_pos hM
  refine (mul_le_mul_of_nonneg_left he
    (show 0 ≤ 32*size18 J M α ℓ C₁ by unfold size18; positivity)).trans_lt ?_
  rw [scale_identity hm ha hl]
  refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (by positivity) h7 2)
  rw [div_pow]
  apply (lt_div_iff₀ (by positivity)).mpr
  linarith [mul_lt_mul_of_pos_right hsmall hm]

#print axioms nonaffine_ratio
#print axioms scale_identity
#print axioms size_test

def shortWindow (M : ℝ) : ℕ := ⌈(Real.log M)^2⌉₊ ^ 6

/-- A sufficient explicit threshold in the paper's actual window. -/
theorem shortWindow_test (hM : 0 < M) (hlog : 1 ≤ Real.log M)
    (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂)
    (ht : 32*C₁*C₂*2^30*(Nat.factorial 65:ℝ) < q₀^2*Real.log M) :
    32*C₁*C₂*(shortWindow M : ℝ)^5*(Real.log M)^4 < q₀^2*M := by
  have hp : 0 < Real.log M := by linarith
  have he := Nat.ceil_lt_add_one (sq_nonneg (Real.log M))
  have hceil : (⌈(Real.log M)^2⌉₊ : ℝ) ≤ 2*(Real.log M)^2 := by nlinarith
  have hj : (shortWindow M : ℝ)^5 ≤ 2^30 * (Real.log M)^60 := by
    unfold shortWindow
    rw [Nat.cast_pow,← pow_mul]
    refine (pow_le_pow_left₀ (by positivity) hceil 30).trans_eq ?_
    rw [mul_pow,← pow_mul]
  have he' := Real.pow_div_factorial_le_exp (Real.log M) hp.le 65
  rw [Real.exp_log hM] at he'
  have hf : 0 < (Nat.factorial 65:ℝ) := by exact_mod_cast Nat.factorial_pos _
  calc
    _ ≤ 32*C₁*C₂*(2^30*(Real.log M)^60)*(Real.log M)^4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj (by positivity)) (by positivity)
    _ < q₀^2*((Real.log M)^65 / (Nat.factorial 65:ℝ)) := by
      rw [← mul_div_assoc]
      apply (lt_div_iff₀ hf).mpr
      convert mul_lt_mul_of_pos_right ht (show 0 < (Real.log M)^64 by positivity) using 1 <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he' (sq_nonneg _)

#print axioms shortWindow_test
end Trinomial.RankWindow
