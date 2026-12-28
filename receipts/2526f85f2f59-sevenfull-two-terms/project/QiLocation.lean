import QiSandwich

open Real Set
noncomputable section
namespace QiReal
set_option maxHeartbeats 4000000

theorem inverse_delta {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/4) :
    ∃ x : ℝ, 1 < x ∧ δ x = d := by
  have hp : 0 < 1-d := by linarith
  have hr : 1 < (1+d)/(1-d) := (one_lt_div hp).mpr (by linarith)
  refine ⟨√((1+d)/(1-d)), ?_, ?_⟩
  · simpa using Real.sqrt_lt_sqrt (show (0:ℝ) ≤ 1 by norm_num) hr
  · unfold δ b
    rw [Real.sq_sqrt (by linarith)]
    have ht : 0 < 1+(1+d)/(1-d) := by positivity
    field_simp
    ring

theorem delta_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : δ x ≤ δ y := by
  have hy : 0 < y := hx.trans_le hxy
  unfold δ b
  have h : x^2/(1+x^2) ≤ y^2/(1+y^2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_le_pow_left₀ hx.le hxy 2]
  linarith

theorem shift_mono {m d u v : ℝ} (hd : d ≤ m) (hu : 0 ≤ u) (hv : u ≤ v) :
    shift m d u ≤ shift m d v := by
  unfold shift
  exact sub_le_sub_right
    (add_le_add (mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hd))
      (pow_le_pow_left₀ hu hv 2)) _

theorem H_eq (m x : ℝ) : H m x = shift m (δ x) (U m x) := by
  unfold H shift δ
  ring

theorem delta_bounds {m ξ : ℝ} (hm : 300 ≤ m) (hξ : 1 < ξ)
    (hzero : deriv (deriv (L m)) ξ = 0) :
    lo m ≤ δ ξ ∧ δ ξ ≤ hi m := by
  have hp : 0 < m := by linarith
  have h₁ : 0 < lo m := by unfold lo; exact div_pos (by linarith) (by positivity)
  have h₂ : lo m ≤ hi m := div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  have h₃ : hi m ≤ 1/4 := by
    unfold hi
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hz := (F_sign hp (zero_lt_one.trans hξ)).2.2.mp hzero
  obtain ⟨x,hx,hxd⟩ := inverse_delta h₁ (h₂.trans h₃)
  obtain ⟨y,hy,hyd⟩ := inverse_delta (h₁.trans_le h₂) h₃
  have hl : F m x < 0 := by
    apply mul_neg_of_pos_of_neg (Epos _ _)
    rw [H_eq, hxd]
    have hu := (polynomial_sandwich hp (show δ x ≤ 1/4 by linarith)).2
    rw [hxd] at hu
    exact lt_of_le_of_lt
      (shift_mono (by linarith) (upos hp (zero_lt_one.trans hx)).le hu) (shift_negative hm)
  have hh : 0 < F m y := by
    apply mul_pos (Epos _ _)
    rw [H_eq, hyd]
    have hu := (polynomial_sandwich hp (show δ y ≤ 1/4 by linarith)).1
    rw [hyd] at hu
    have hpoly : 0 ≤ poly m (hi m) := by
      have := h₁.trans_le h₂
      unfold poly
      positivity
    exact lt_of_lt_of_le (shift_positive hm) (shift_mono (by linarith) hpoly hu)
  have hlow : x ≤ ξ := by
    by_contra! h
    linarith [Fmono hp (show ξ ∈ Ici 1 from hξ.le) (show x ∈ Ici 1 from hx.le) h]
  have hhigh : ξ ≤ y := by
    by_contra! h
    linarith [Fmono hp (show y ∈ Ici 1 from hy.le) (show ξ ∈ Ici 1 from hξ.le) h]
  rw [← hxd, ← hyd]
  exact ⟨delta_mono (zero_lt_one.trans hx) hlow, delta_mono (zero_lt_one.trans hξ) hhigh⟩

theorem quantitative {m ξ : ℝ} (hm : 300 ≤ m) (hξ : 1 < ξ)
    (hzero : deriv (deriv (L m)) ξ = 0) :
    |ξ-(1+1/m)| ≤ 216/m^2 := by
  obtain ⟨hl,hu⟩ := delta_bounds hm hξ hzero
  have hp : 0 < m := by linarith
  have hx : 0 < ξ := by linarith
  have hd : δ ξ ≤ 2/m := by
    apply hu.trans
    unfold hi
    field_simp
    linarith
  have hm' : 2/m ≤ 1/4 := by field_simp; linarith
  have hlim : ξ ≤ 2 := by
    have hd' := hd.trans hm'
    unfold δ b at hd'
    field_simp at hd'
    nlinarith
  have he : ξ-1-δ ξ = ξ*(ξ-1)^2 / (1+ξ^2) := by
    unfold δ b
    field_simp
    ring
  have hlow : 0 ≤ ξ-1-δ ξ := he.symm ▸ (by positivity : 0 ≤ ξ*(ξ-1)^2 / (1+ξ^2))
  have hmax : ξ-1 ≤ 2*δ ξ := by
    unfold δ b
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ ξ-1 by linarith)
      (show 0 ≤ 2*ξ+1-ξ^2 by nlinarith)]
  have hs : ξ-1-δ ξ ≤ 16/m^2 := by
    rw [he]
    calc
      _ ≤ (ξ-1)^2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [mul_nonneg (sq_nonneg (ξ-1)) (show 0 ≤ 1+ξ^2-ξ by nlinarith [sq_nonneg (ξ-1)])]
      _ ≤ (4/m)^2 := pow_le_pow_left₀ (by linarith) (by linear_combination hmax + 2*hd) 2
      _ = _ := by ring
  have hlo : 1/m-200/m^2 = lo m := by unfold lo; field_simp
  have hhi : 1/m+200/m^2 = hi m := by unfold hi; field_simp
  have hn : 0 < 1/m^2 := by positivity
  rw [abs_le]
  simp only [div_eq_mul_inv] at hs hlo hhi hn ⊢
  constructor <;> linarith

/-- The asymptotic estimate with a concrete uniform constant for a ≥ 150. -/
theorem original_location {a ξ : ℝ} (ha : 150 ≤ a) (hξ : 1 < ξ)
    (hz : deriv (deriv (La a)) ξ = 0) :
    |ξ-(1+1/(2*a))| ≤ 54/a^2 := by
  have he : La a = L (2*a) := by
    funext x
    rw [La, L, original (show 0 < a by linarith)]
  rw [he] at hz
  convert quantitative (show 300 ≤ 2*a by linarith) hξ hz using 1
  ring

end QiReal
#print axioms QiReal.original_location

