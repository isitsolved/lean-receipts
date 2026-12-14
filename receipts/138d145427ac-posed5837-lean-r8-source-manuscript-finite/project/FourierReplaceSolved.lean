import FourierReplaceBound
import TraceWindow

/-! §5. Explicit approximation for T after both radial replacements.
The cutoff J is free, and no limiting conventions occur in the statement. -/
noncomputable section
open Real Polynomial Trinomial.FiniteApplication Trinomial.Residues
namespace Trinomial.FourierTrace
variable {p N k n : ℕ} {s : ℤ} {A : ℤ[X]}

def denom (p N k n : ℕ) := (1-(mainExp p N k n)⁻¹)/step N n

lemma main_gt (hr : (p,s,N,k) ∈ remaining) (hn : 0 < n) :
    1 < mainExp p N k n := by
  have hx : 0 < step N n := by unfold step; positivity
  have hq : (2:ℝ) < (p:ℝ)^k := by exact_mod_cast (height_bounds hr).1
  exact Real.one_lt_exp_iff.mpr (mul_pos hx (Real.log_pos (by linarith)))

lemma denom_pos (hr : (p,s,N,k) ∈ remaining) (hn : 0 < n) : 0 < denom p N k n :=
  div_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ (main_gt hr hn))) (by unfold step; positivity)

lemma diagonal_eq (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A) (hn : 0 < n) :
    diagonal (rho p N k) (cpoly A).roots n / denom p N k n =
      (A.natDegree / (N+1:ℝ)) / (mainExp p N k n - 1) := by
  have he : rho p N k ^ (2*n) = (mainExp p N k n)⁻¹ := by
    rw [rho,← exp_nat_mul,mainExp,←exp_neg,step]
    push_cast
    congr 1
    ring
  have hm := main_gt hr hn
  have hv : 0 < mainExp p N k n := by linarith
  have hd : 0 < mainExp p N k n - 1 := by linarith
  rw [diagonal,roots_size A ha.monic,he,denom,step,
    show 1 - (mainExp p N k n)⁻¹ = (mainExp p N k n-1)/mainExp p N k n by field_simp]
  field_simp

def totalError (p N k n J : ℕ) (A : ℤ[X]) :=
  A.natDegree * (mainExp p N k n * (step N n * log (2*(N+1)))^2) /
    (mainExp p N k n-1) + (biasBound p N k n J A + A.natDegree * loss N n) /
      denom p N k n

theorem T_approx (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A) (hn : 0 < n)
    (hw : step N n * log (2*(N+1)) ≤ 1) (J : ℕ) :
    let Z := (cpoly A).roots
    let T := (inverseTrace Z n).re
    let D := (powerTrace Z n).re - T
    let G := convolution (reciprocalTrace Z) n
    let t := A.natDegree / (N+1:ℝ)
    |T - (D-t)/(mainExp p N k n - 1) + G/denom p N k n| ≤ totalError p N k n J A := by
  have hd := denom_pos hr hn
  have h := div_le_div_of_nonneg_right (U_replacement hr ha hn J) hd.le
  rw [← abs_of_pos hd,← abs_div,add_div,add_div,diagonal_eq hr ha hn,abs_of_pos hd] at h
  have ht := taylor_solved hr ha hn hw
  have hm := (abs_add_le _ _).trans (add_le_add ht h)
  dsimp only at hm ⊢
  unfold denom at hm ⊢
  convert! hm using 2
  ring

theorem integer_T_approx (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A) (hn : 0 < n)
    (hw : step N n * log (2*(N+1)) ≤ 1) (hk : k*n < N) (J : ℕ) :
    let G := convolution (reciprocalTrace (cpoly A).roots) n
    let t := A.natDegree / (N+1:ℝ)
    |(tint A n:ℝ) - ((dint A n:ℝ)-t)/(mainExp p N k n - 1) + G/denom p N k n| ≤
      totalError p N k n J A := by
  have ht := T_approx hr ha hn hw J
  dsimp only at ht ⊢
  rw [tint_eq hr ha hk,sint_eq ha.monic,Complex.intCast_re,Complex.intCast_re] at ht
  rw [dint,Int.cast_sub]
  exact ht


/-- Equation (8) with its remaining scalar approximation costs explicit.
Here log(p^k) = Lℓ and (N+1)/log(p^k) = 2/γ. -/
theorem Y_approx (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A) (hn : 0 < n)
    (hw : step N n * log (2*(N+1)) ≤ 1) (hk : k*n < N) (J : ℕ) :
    let G := convolution (reciprocalTrace (cpoly A).roots) n
    let t := A.natDegree / (N+1:ℝ)
    let b := log ((p:ℝ)^k)
    let a := (N+1:ℝ) / b
    let D := (dint A n:ℝ)
    |(yint A n:ℝ) - (a*(D-t) + n*t - 2*n*G/b)| ≤
      2*n*totalError p N k n J A +
      |(n*(2/(mainExp p N k n - 1)+1)-a)*(D-t)| +
      |2*n*(1/b-1/denom p N k n)*G| := by
  intro G t b a D
  have hy : (yint A n:ℝ) = n*(2*(tint A n:ℝ) + D) := by
    unfold D yint dint
    push_cast
    ring
  let r := (tint A n:ℝ) - (D-t)/(mainExp p N k n - 1) + G/denom p N k n
  have h1 : |2*n*r| ≤ 2*n*totalError p N k n J A := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*(n:ℝ))]
    exact mul_le_mul_of_nonneg_left (integer_T_approx hr ha hn hw hk J) (by positivity)
  let u := (n*(2/(mainExp p N k n - 1)+1)-a)*(D-t)
  let v := 2*n*(1/b-1/denom p N k n)*G
  have h2 := (abs_add_le (2*n*r) u).trans (add_le_add h1 le_rfl)
  have h3 := (abs_add_le (2*n*r+u) v).trans (add_le_add h2 le_rfl)
  rw [hy]
  convert! h3 using 2
  unfold r u v
  ring

#print axioms T_approx
#print axioms integer_T_approx
#print axioms Y_approx
end Trinomial.FourierTrace
