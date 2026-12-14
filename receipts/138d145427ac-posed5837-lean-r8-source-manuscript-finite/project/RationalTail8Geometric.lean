import RationalTail8Window

/-! §13. A bound exponential in H costs at most 2^(H⁴) eventually.
The reciprocal kernel tail (24h/J)^h is negligible at h=H⁴. -/
noncomputable section
open Filter Trinomial.AffineTail Trinomial.CommutatorError
namespace Trinomial.RationalTail

variable {ι : Type*} {F : Filter ι} {H : ι → ℕ} {f g : ι → ℝ}

lemma moderateH.const (hH : Tendsto H F atTop) (a : ℝ) :
    moderateH F H (fun _ => a) := by
  refine ⟨max 1 |a|,le_max_left _ _,?_⟩
  filter_upwards [hH.eventually (eventually_ge_atTop 1)] with x hx
  exact (le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) (by omega))

lemma moderateH.add (hf : moderateH F H f) (hg : moderateH F H g) (hH : Tendsto H F atTop) :
    moderateH F H (fun x => f x + g x) := by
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
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by omega)) (by positivity)

lemma moderateH.mul (hf : moderateH F H f) (hg : moderateH F H g) :
    moderateH F H (fun x => f x * g x) := by
  obtain ⟨B,hB,hf⟩ := hf
  obtain ⟨C,hC,hg⟩ := hg
  refine ⟨B*C,one_le_mul_of_one_le_of_one_le hB hC,?_⟩
  filter_upwards [hf,hg] with x hx hy
  rw [abs_mul,mul_pow]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

lemma negligible.toModerateH (hf : negligible F H f) : moderateH F H f := by
  refine ⟨1,le_rfl,?_⟩
  filter_upwards [hf 1 le_rfl] with x hx
  simpa using hx

lemma moderateH.high_term (hf : moderateH F H f) (hH : Tendsto H F atTop) :
    ∀ᶠ x in F, f x * high ((H x)^4-1) ≤ 1/4 := by
  obtain ⟨B,hB,hf⟩ := hf
  have hx : Tendsto (fun x => (H x:ℝ)) F atTop := tendsto_natCast_atTop_atTop.comp hH
  filter_upwards [hf,hH.eventually (eventually_ge_atTop 1),
    hx.eventually (eventually_ge_atTop B)] with x hy hh hle
  have hb : 0 < B := by linarith
  have hm : (H x:ℝ) ≤ (2:ℝ)^(H x) := by exact_mod_cast (Nat.lt_two_pow_self (n:=H x)).le
  have ht : f x ≤ 2^((H x)^4) := by
    refine ((le_abs_self _).trans hy).trans ((pow_le_pow_left₀ hb.le (hle.trans hm) _).trans ?_)
    rw [← pow_mul,← sq]
    exact pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right hh (by decide))
  have hp : 1 ≤ (H x)^4 := one_le_pow₀ hh
  rw [high,Nat.sub_add_cancel hp,← mul_div_assoc,mul_one,div_le_div_iff₀
    (by positivity) (by norm_num),one_mul,show (8:ℝ)=2*4 by norm_num,mul_pow]
  exact mul_le_mul ht (le_self_pow₀ (by norm_num) (by omega)) (by norm_num) (by positivity)

lemma negligible.half (hf : negligible F H f) (hH : Tendsto H F atTop) :
    ∀ᶠ x in F, f x ≤ 1/2 := by
  filter_upwards [hf 2 (by norm_num),hH.eventually (eventually_ge_atTop 1)] with x hx hh
  have h2 : (2:ℝ) ≤ 2^((H x)^4) := le_self_pow₀ (by norm_num) (by positivity)
  have hm := (mul_le_mul_of_nonneg_right h2 (abs_nonneg _)).trans hx
  linarith [le_abs_self (f x)]

lemma moderate.exponential (F : Filter ι) (H : ι → ℕ) (a : ℝ) :
    moderate F H (fun x => a^((H x)^4)) := by
  refine ⟨max 1 |a|,le_max_left _ _,Eventually.of_forall (fun x => ?_)⟩
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _

lemma geometric_tail (hH : Tendsto H F atTop) :
    negligible F H (fun x => (24*(((H x)^4:ℕ):ℝ)/(((H x)^6:ℕ):ℝ))^((H x)^4)) := by
  intro b hb
  have hx : Tendsto (fun x => (H x:ℝ)) F atTop := tendsto_natCast_atTop_atTop.comp hH
  filter_upwards [hx.eventually (eventually_ge_atTop (24*b))] with x hh
  have hh' : 1 ≤ (H x:ℝ) := by linarith
  have hp : 0 < (H x:ℝ) := by linarith
  have hb0 : 0 < b := by linarith
  rw [abs_of_nonneg (by positivity),← mul_pow,Nat.cast_pow,Nat.cast_pow]
  apply pow_le_one₀ (by positivity)
  rw [← mul_div_assoc,div_le_one (by positivity),
    show (H x:ℝ)^6 = (H x:ℝ)^2*(H x:ℝ)^4 by ring]
  have hm := hh.trans (le_self_pow₀ hh' (show (2:ℕ) ≠ 0 by decide))
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hm (by positivity))

lemma tailScale_small (hH : Tendsto H F atTop) (hf : moderate F H f) :
    negligible F H (fun x => tailScale ((H x)^4) ((H x)^6) (f x)) := by
  have h6 : moderate F H (fun x => (((H x)^6:ℕ):ℝ)) := by
    simpa only [Nat.cast_pow] using (moderate.nat hH).pow 6
  have ht := (geometric_tail hH).mul_left (hf.mul h6)
  apply ht.dominate
  filter_upwards [hH.eventually (eventually_ge_atTop 1)] with x hh
  have hp : 1 ≤ (H x)^4 := one_le_pow₀ hh
  have he : tailScale ((H x)^4) ((H x)^6) (f x) = f x * (((H x)^6:ℕ):ℝ) *
      (24*(((H x)^4:ℕ):ℝ)/(((H x)^6:ℕ):ℝ))^((H x)^4) := by
    rw [tailScale,div_pow,show (((H x)^6:ℕ):ℝ)^((H x)^4) =
      (((H x)^6:ℕ):ℝ)^((H x)^4-1)*(((H x)^6:ℕ):ℝ) by
        rw [← pow_succ,Nat.sub_add_cancel hp]]
    field_simp
  rw [he]

#print axioms moderateH.high_term
#print axioms tailScale_small
end Trinomial.RationalTail
