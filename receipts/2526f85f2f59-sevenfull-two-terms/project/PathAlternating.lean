import PathSnake
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace ASMPath
set_option maxHeartbeats 2600000

open Real Filter Asymptotics

variable {N : ℕ} {w : ℕ → Bool}

/-- Round the number of strip pairs to the nearest integer. -/
theorem snake_parameters (m : ℤ) (hm : 3 ≤ m)
    (hsq : 12*((N:ℤ)+1)+48 ≤ (2*m+3)^2) :
    ∃ A B S : ℕ, m = (A:ℤ)+B ∧ 1 ≤ B ∧ 3*S ≤ 2*A+2 ∧ N+2 ≤ (2*B+1)*S := by
  let k := ((2*m+9)/12).toNat
  let A := 3*k-1
  let B := (m-A).toNat
  have hk : 1 ≤ k := by unfold k; omega
  have hA : (A:ℤ)+1 = 3*k := by unfold A; omega
  have hB : 1 ≤ B := by unfold B; unfold k at *; omega
  have he : m = (A:ℤ)+B := by unfold B; omega
  have hdiff : -6 ≤ 6*(k:ℤ) - (2*(B:ℤ)+1) ∧ 6*(k:ℤ) - (2*(B:ℤ)+1) ≤ 6 := by
    unfold k at *
    omega
  have hs : 2*m+3 = 6*(k:ℤ) + (2*(B:ℤ)+1) := by omega
  have hp : (N:ℤ)+2 ≤ (2*(B:ℤ)+1)*(2*(k:ℤ)) := by
    rw [hs] at hsq
    have hd : (6*(k:ℤ) - (2*(B:ℤ)+1))^2 ≤ 36 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hdiff.1) (sub_nonneg.mpr hdiff.2)]
    nlinarith only [hsq,hd]
  exact ⟨A,B,2*k,he,hB,by omega,by exact_mod_cast hp⟩

theorem alternating_upper (hw : Alternating N w) (hn : 0 < N) :
    minimumOrder N w ≤ ⌈√(3*((N:ℝ)+1)+12) + 1/2⌉ := by
  let n := ⌈√(3*((N:ℝ)+1)+12) + 1/2⌉
  have hc : √(3*((N:ℝ)+1)+12) + 1/2 ≤ (n:ℝ) := Int.le_ceil _
  have hh : √(3*((N:ℝ)+1)+12) ≤ (n:ℝ)-1/2 := by linarith
  obtain ⟨hp,hs⟩ := Real.sqrt_le_iff.mp hh
  have hm : 3 ≤ n-2 := by
    have hN : (1:ℝ) ≤ N := by exact_mod_cast hn
    have h4 : (4:ℝ) < n := by nlinarith
    have h : 4 < n := by exact_mod_cast h4
    omega
  have hsq : 12*((N:ℤ)+1)+48 ≤ (2*(n-2)+3)^2 := by
    have h : 12*((N:ℝ)+1)+48 ≤ (2*((n:ℝ)-2)+3)^2 := by nlinarith only [hs]
    exact_mod_cast h
  obtain ⟨A,B,S,he,hB,ht,hl⟩ := snake_parameters _ hm hsq
  have hf := (embedded_iff_min _ _ _).mp (alternating_snake hw hB ht hl)
  change minimumOrder N w ≤ n
  rw [minimum_formula]
  omega

theorem alternating_lower (hw : Alternating N w) (hn : 0 < N) :
    ⌈√(3*((N:ℝ)+1)+5) - 1⌉ ≤ minimumOrder N w := by
  obtain ⟨p,hp⟩ := (embedded_iff_min N (minCost N w) w).mpr (le_refl _)
  have h := alternating_lower_square hw hp hn
  have h' : 3*((N:ℝ)+1)+5 ≤ ((minCost N w:ℝ)+3)^2 := by exact_mod_cast h
  have h₀ := (minimum_range N w).1
  rw [minimum_formula] at h₀
  have h₁ : (0:ℝ) ≤ (minCost N w:ℝ)+3 := by exact_mod_cast (show 0 ≤ minCost N w + 3 by omega)
  have h₂ := Real.sqrt_le_iff.mpr ⟨h₁,h'⟩
  rw [Int.ceil_le,minimum_formula,Int.cast_add,Int.cast_ofNat]
  linarith

/-- Theorem 2, stated with the paper's number L of vertices. -/
theorem alternating_bounds (L : ℕ) (hL : 2 ≤ L) (hw : Alternating (L-1) w) :
    ⌈√(3*(L:ℝ)+5)-1⌉ ≤ minimumOrder (L-1) w ∧
      minimumOrder (L-1) w ≤ ⌈√(3*(L:ℝ)+12)+1/2⌉ := by
  have h : (↑(L-1:ℕ):ℝ)+1 = L := by exact_mod_cast (show L-1+1=L by omega)
  simpa only [h] using And.intro (alternating_lower hw (by omega)) (alternating_upper hw (by omega))

theorem alternating_error (L : ℕ) (hL : 2 ≤ L) (hw : Alternating (L-1) w) :
    |(minimumOrder (L-1) w:ℝ) - √(3*(L:ℝ))| ≤ 5 := by
  obtain ⟨hl,hu⟩ := alternating_bounds L hL hw
  have hlo := Int.ceil_le.mp hl
  have hup : (minimumOrder (L-1) w:ℝ) ≤ (↑⌈√(3*(L:ℝ)+12)+1/2⌉:ℝ) := by exact_mod_cast hu
  have h₁ := Real.sqrt_le_sqrt (show 3*(L:ℝ) ≤ 3*L+5 by linarith)
  have h₂ : √(3*(L:ℝ)+12) ≤ √(3*(L:ℝ)) + 7/2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by
      nlinarith [Real.sq_sqrt (show 0 ≤ 3*(L:ℝ) by positivity),Real.sqrt_nonneg (3*(L:ℝ))]⟩
  rw [abs_le]
  constructor <;> linarith [Int.ceil_lt_add_one (√(3*(L:ℝ)+12)+1/2)]

theorem alternating_asymptotic (W : ℕ → ℕ → Bool) (hW : ∀ L, Alternating (L-1) (W L)) :
    (fun L : ℕ => (minimumOrder (L-1) (W L) : ℝ) - √(3*(L:ℝ))) =O[atTop]
      (fun _ : ℕ => (1:ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨5,?_⟩
  filter_upwards [eventually_ge_atTop 2] with L hL
  simpa only [Real.norm_eq_abs,abs_one,mul_one] using alternating_error L hL (hW L)

#print axioms alternating_bounds
#print axioms alternating_asymptotic

end ASMPath

