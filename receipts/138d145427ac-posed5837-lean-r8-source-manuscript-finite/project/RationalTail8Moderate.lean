import RationalTail8Small

/-! Algebra of exponential upper bounds and negligible errors at h=H⁴. -/
noncomputable section
open Filter
namespace Trinomial.RationalTail

def moderate {ι : Type*} (L : Filter ι) (H : ι → ℕ) (f : ι → ℝ) : Prop :=
  ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ x in L, |f x| ≤ B^((H x)^4)

variable {ι : Type*} {L : Filter ι} {H : ι → ℕ} {f g : ι → ℝ}

theorem moderate.const (hH : Tendsto H L atTop) (a : ℝ) :
    moderate L H (fun _ => a) := by
  refine ⟨max 1 |a|,le_max_left _ _,?_⟩
  filter_upwards [hH.eventually (eventually_ge_atTop 1)] with x hx
  exact (le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) (by positivity))

theorem moderate.nat (hH : Tendsto H L atTop) :
    moderate L H (fun x => (H x:ℝ)) := by
  refine ⟨2,by norm_num,?_⟩
  filter_upwards [hH.eventually (eventually_ge_atTop 1)] with x hx
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (le_self_pow₀ hx (show (4:ℕ) ≠ 0 by decide)).trans
    (Nat.lt_two_pow_self.le)

theorem moderate.add (hf : moderate L H f) (hg : moderate L H g) (hH : Tendsto H L atTop) :
    moderate L H (fun x => f x + g x) := by
  obtain ⟨B,hB,hf⟩ := hf
  obtain ⟨C,hC,hg⟩ := hg
  refine ⟨2*max B C,by linarith [le_max_left B C],?_⟩
  filter_upwards [hf,hg,hH.eventually (eventually_ge_atTop 1)] with x hx hy hh
  have hb : 0 ≤ B := by linarith
  have hc : 0 ≤ C := by linarith
  refine (abs_add_le _ _).trans ((add_le_add hx hy).trans ?_)
  refine (add_le_add (pow_le_pow_left₀ hb (le_max_left B C) _)
    (pow_le_pow_left₀ hc (le_max_right B C) _)).trans ?_
  rw [← two_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by positivity)) (by positivity)

theorem moderate.mul (hf : moderate L H f) (hg : moderate L H g) :
    moderate L H (fun x => f x * g x) := by
  obtain ⟨B,hB,hf⟩ := hf
  obtain ⟨C,hC,hg⟩ := hg
  refine ⟨B*C,one_le_mul_of_one_le_of_one_le hB hC,?_⟩
  filter_upwards [hf,hg] with x hx hy
  rw [abs_mul,mul_pow]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem moderate.pow (hf : moderate L H f) (n : ℕ) :
    moderate L H (fun x => f x ^ n) := by
  obtain ⟨B,hB,hf⟩ := hf
  refine ⟨B^n,one_le_pow₀ hB,?_⟩
  filter_upwards [hf] with x hx
  rw [abs_pow,← pow_mul,pow_mul']
  exact pow_le_pow_left₀ (abs_nonneg _) hx n

theorem moderate.dominate (hf : moderate L H f)
    (hg : ∀ᶠ x in L, |g x| ≤ |f x|) : moderate L H g := by
  obtain ⟨B,hB,hf⟩ := hf
  refine ⟨B,hB,?_⟩
  filter_upwards [hf,hg] with x hx hy
  exact hy.trans hx

theorem negligible.is_moderate (hf : negligible L H f) : moderate L H f := by
  refine ⟨1,le_rfl,?_⟩
  filter_upwards [hf 1 le_rfl] with x hx
  simpa using hx

theorem negligible.mul_left (hg : negligible L H g) (hf : moderate L H f) :
    negligible L H (fun x => f x * g x) := by
  obtain ⟨C,hC,hf⟩ := hf
  intro b hb
  filter_upwards [hf,hg (b*C) (one_le_mul_of_one_le_of_one_le hb hC)] with x hx hy
  rw [abs_mul,← mul_assoc]
  rw [mul_pow] at hy
  have hb' : 0 < b := by linarith
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hx (by positivity)) (abs_nonneg _)).trans hy

theorem negligible.mul_right (hf : negligible L H f) (hg : moderate L H g) :
    negligible L H (fun x => f x * g x) := by
  simpa only [mul_comm] using hf.mul_left hg

theorem negligible.add (hf : negligible L H f) (hg : negligible L H g)
    (hH : Tendsto H L atTop) : negligible L H (fun x => f x + g x) := by
  intro b hb
  have hb' : 0 < b := by linarith
  have h2 : 1 ≤ 2*b := by linarith
  filter_upwards [hf _ h2,hg _ h2,hH.eventually (eventually_ge_atTop 1)] with x hx hy hh
  have hxy := add_le_add hx hy
  rw [← mul_add,mul_pow,mul_assoc] at hxy
  have hle : (2:ℝ) ≤ 2^((H x)^4) := le_self_pow₀ (by norm_num) (by positivity)
  have hu := (mul_le_mul_of_nonneg_right hle
    (by positivity : 0 ≤ b^((H x)^4)*(|f x|+|g x|))).trans hxy
  exact (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)).trans (by linarith)

theorem negligible.dominate (hf : negligible L H f)
    (hg : ∀ᶠ x in L, |g x| ≤ |f x|) : negligible L H g := by
  intro b hb
  have hb' : 0 < b := by linarith
  filter_upwards [hf b hb,hg] with x hx hy
  exact (mul_le_mul_of_nonneg_left hy (by positivity)).trans hx

theorem eventually_small_of_inv (hH : Tendsto H L atTop) (hf : negligible L H f)
    (hg : ∀ᶠ x in L, 0 < g x) (hi : moderate L H (fun x => (g x)⁻¹)) :
    ∀ᶠ x in L, 3*f x < g x := by
  obtain ⟨B,hB,hb⟩ := hi
  refine eventually_small hH hf ⟨B,hB,?_⟩
  filter_upwards [hg,hb] with x hx hy
  rw [abs_of_pos (inv_pos.mpr hx),← one_div] at hy
  exact (div_le_iff₀ hx).mp hy

#print axioms negligible.add
#print axioms eventually_small_of_inv
end Trinomial.RationalTail
