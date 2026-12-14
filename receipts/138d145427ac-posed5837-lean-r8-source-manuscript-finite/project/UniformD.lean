import FourierData

/-! §5. Uniform size of the integer trace difference on the short window.
The first estimate retains the size of the actual factor, so it can
also be used with a sharper energy bound in the large-ratio case. -/
noncomputable section
open Polynomial Real Trinomial.FiniteApplication Trinomial.FourierTrace Trinomial.FinalWindow
namespace Trinomial.Uniform
variable {p N k n : ℕ} {A : ℤ[X]} {M E L U : ℝ}

lemma d_error_one (d : Data p N k n A M E L U) {J : ℕ}
    (ht : totalError p N k n J A ≤ M^14/U^2) :
    totalError p N k n J A ≤ 1 := by
  have h := d.big
  have h1 : 1 ≤ M := by linarith
  have hU : 1 ≤ U := (one_le_pow₀ h1).trans d.ulo
  refine ht.trans ((div_le_one (by positivity)).mpr ?_)
  calc
    M^14 ≤ M^50 := pow_le_pow_right₀ h1 (by decide)
    _ ≤ U := d.ulo
    _ ≤ U^2 := by nlinarith

lemma d_exp_base (d : Base p N k n A M E L U) :
    mainExp p N k n - 1 ≤ 2 * (step N n * log ((p:ℝ)^k)) ∧
    mainExp p N k n ≤ 2 ∧ step N n ≤ 2 * (step N n * log ((p:ℝ)^k)) := by
  obtain ⟨s,hr,_⟩ := d.tuple
  have hp := log_half (show 2 ≤ (p:ℝ)^k by exact_mod_cast (height_bounds hr).1.le)
  have hs : 0 ≤ step N n := by unfold step; positivity
  have hx := mul_nonneg hs (show 0 ≤ log ((p:ℝ)^k) by linarith)
  have hh := d.half
  have hb := Real.abs_exp_sub_one_le
    (show |step N n * log ((p:ℝ)^k)| ≤ 1 by rw [abs_of_nonneg hx]; linarith)
  rw [abs_of_nonneg hx] at hb
  have hu : mainExp p N k n - 1 ≤ 2 * (step N n * log ((p:ℝ)^k)) :=
    (le_abs_self _).trans hb
  exact ⟨hu,by linarith,by nlinarith⟩

lemma d_exponential (d : Data p N k n A M E L U) :
    mainExp p N k n - 1 ≤ 2 * (step N n * log ((p:ℝ)^k)) ∧
    mainExp p N k n ≤ 2 ∧ step N n ≤ 2 * (step N n * log ((p:ℝ)^k)) := by
  exact d_exp_base d.toBase

theorem d_level (d : Base p N k n A M E L U) {J : ℕ} {R : ℝ} (hR : 1 ≤ R)
    (ht : totalError p N k n J A ≤ R) :
    |(dint A n:ℝ) - A.natDegree/((N:ℝ)+1)| ≤
      (step N n * log ((p:ℝ)^k)) * (200*M*(scale A N * √n + R)) := by
  obtain ⟨s,hr,ha⟩ := d.tuple
  have h := D_approx hr ha d.nlo d.short d.integral J
  dsimp only at h
  have hne : n ≤ N := ((Nat.le_mul_of_pos_left n hr.2.2.2.1).trans d.integral.le)
  have hn : (1:ℝ) ≤ n := by exact_mod_cast d.nlo
  have hl : 0 ≤ log (2*n) := log_nonneg (by linarith)
  have hl' : log (2*n) ≤ M := by
    rw [d.mass]
    apply log_le_log (by linarith)
    exact_mod_cast Nat.mul_le_mul_left 2 hne
  have hm : 1 ≤ M := by linarith [d.big]
  let x := step N n * log ((p:ℝ)^k)
  let y := scale A N * √n
  let v := mainExp p N k n
  have hs : 0 ≤ step N n := by unfold step; positivity
  have hy : 0 ≤ y := by unfold y scale; positivity
  have hv : 1 < v := main_gt hr d.nlo
  obtain ⟨hd,hu,hw⟩ := d_exp_base d
  change v - 1 ≤ 2*x at hd
  change v ≤ 2 at hu
  change step N n ≤ 2*x at hw
  have hx : 0 ≤ x := by linarith
  have hoff : step N n * |offset A| ≤ x := mul_le_mul_of_nonneg_left d.height hs
  have hscale : 48 * scale A N * √n * log (2*n) ≤ 48*y*M := by
    rw [mul_assoc 48]
    exact mul_le_mul_of_nonneg_left hl' (by unfold scale; positivity)
  have hside : 0 ≤ 48 * scale A N * √n * log (2*n) + |offset A| := by
    unfold scale; positivity
  refine h.trans ?_
  calc
    _ ≤ 2*x*(y+R) + 2*step N n*(48*y*M + |offset A|) := by
      apply add_le_add
      · exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl ht)
          (sub_nonneg.mpr hv.le)).trans (mul_le_mul_of_nonneg_right hd (by positivity))
      · exact mul_le_mul (mul_le_mul_of_nonneg_right hu hs) (add_le_add hscale le_rfl)
          hside (by positivity)
    _ = 2*x*(y+R) + 2*(step N n*(48*y*M) + step N n*|offset A|) := by ring
    _ ≤ 2*x*(y+R) + 2*(2*x*(48*y*M) + x) := by
      have hM : 0 ≤ M := by linarith
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_right hw (by positivity)) hoff) (by norm_num))
    _ = x*(2*y+2*R+2+192*y*M) := by ring
    _ ≤ x*(200*M*(y+R)) := mul_le_mul_of_nonneg_left (by nlinarith) hx

/-- A version of (10) retaining the factor scale and the exact step. -/
theorem d_linear (d : Data p N k n A M E L U) {J : ℕ}
    (ht : totalError p N k n J A ≤ M^14/U^2) :
    |(dint A n:ℝ) - A.natDegree/((N:ℝ)+1)| ≤
      (step N n * log ((p:ℝ)^k)) * (200*M*(scale A N * √n + 1)) := by
  exact d_level d.toBase le_rfl (d_error_one d ht)

theorem d_bound (d : Data p N k n A M E L U) {J : ℕ}
    (ht : totalError p N k n J A ≤ M^14/U^2) :
    |(dint A n:ℝ) - A.natDegree/((N:ℝ)+1)| ≤ M^12 := by
  have h := d.big
  have hm : 1 ≤ M := by linarith
  have he : 1 ≤ E := (one_le_pow₀ hm).trans d.elo
  have hs : √(n:ℝ) ≤ M := Real.sqrt_le_iff.mpr ⟨by linarith,d.nhi⟩
  have hxy : scale A N * √n + 1 ≤ 2 * (E*M^5) := by
    have hx := mul_le_mul d.scaleE hs (Real.sqrt_nonneg _) (by positivity)
    rw [mul_assoc E,← pow_succ] at hx
    change scale A N * √n ≤ E*M^5 at hx
    have hy : 1 ≤ E*M^5 := one_le_mul_of_one_le_of_one_le he (one_le_pow₀ hm)
    linarith
  have hs0 : 0 ≤ scale A N := by unfold scale; positivity
  refine (d_linear d ht).trans ?_
  calc
    _ ≤ (6*M^3/E) * (200*M*(2*(E*M^5))) :=
      mul_le_mul d.smallstep (mul_le_mul_of_nonneg_left hxy (by positivity))
        (by positivity) (by positivity)
    _ = 2400*M^9 := by field_simp; ring
    _ ≤ M*M^9 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = M^10 := by ring
    _ ≤ M^12 := pow_le_pow_right₀ hm (by decide)

/-- First row estimate before any lower bound on L is available. -/
theorem d_first (d : Base p N k 1 A M E L U) {J : ℕ}
    (ht : totalError p N k 1 J A ≤ M^14/U^2) :
    |(dint A 1:ℝ)-A.natDegree/((N:ℝ)+1)| ≤ M^21 * √(N:ℝ)/E := by
  have h := d.big
  have hm : 1 ≤ M := by linarith
  have he : 1 ≤ E := (one_le_pow₀ hm).trans d.elo
  have hU := d.oneU
  have hn : (1:ℝ) ≤ N := by
    obtain ⟨s,hr,_⟩ := d.tuple
    exact_mod_cast (show 1 ≤ N from hr.2.2.1)
  have hq : 1 ≤ √(N:ℝ) := by
    simpa using Real.sqrt_le_sqrt hn
  have hrt : totalError p N k 1 J A ≤ M^14 :=
    ht.trans (div_le_self (by positivity) (by nlinarith))
  have h0 := d_level d (one_le_pow₀ hm) hrt
  rw [Nat.cast_one,Real.sqrt_one,mul_one] at h0
  have hxy : scale A N + M^14 ≤ 2 * (M^14*√(N:ℝ)) := by
    have hm' : M ≤ M^14 := by simpa using pow_le_pow_right₀ hm (show 1 ≤ 14 by decide)
    have hx := d.scaleN.trans (mul_le_mul_of_nonneg_right hm' (Real.sqrt_nonneg _))
    have hy : M^14 ≤ M^14*√(N:ℝ) := le_mul_of_one_le_right (by positivity) hq
    linarith
  have hs : 0 ≤ scale A N := by unfold scale; positivity
  refine h0.trans ?_
  calc
    _ ≤ (6*M^3/E) * (200*M*(2*(M^14*√(N:ℝ)))) :=
      mul_le_mul d.smallstep (mul_le_mul_of_nonneg_left hxy (by positivity))
        (by positivity) (by positivity)
    _ = 2400*M^18 * √(N:ℝ)/E := by ring
    _ ≤ M^21 * √(N:ℝ)/E := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      calc
        _ ≤ M*M^18 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = M^19 := by ring
        _ ≤ M^21 := pow_le_pow_right₀ hm (by decide)

#print axioms d_first
#print axioms d_linear
#print axioms d_bound
end Trinomial.Uniform
