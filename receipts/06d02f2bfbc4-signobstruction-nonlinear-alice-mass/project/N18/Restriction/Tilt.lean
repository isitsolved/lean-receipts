import N18.Restriction.Cost

/-!
# Explicit choice of the outer Alice tilt and the comparison test
-/
namespace N18.Restriction
open Real
noncomputable section

/-- The fraction of seeds forced to violate the sign rule. -/
def fraction (p : ℝ) : ℝ :=
  (1-bias p^2)/(4*((1+2*bias p)+√((1+2*bias p)^2-bias p^2)))

theorem fraction_pos {p : ℝ} (hp : 1/2 < p) (hq : p < 1) : 0 < fraction p := by
  have hc : 0 < bias p := by unfold bias; linarith
  have he : bias p < 1 := by unfold bias; linarith
  exact div_pos (by nlinarith) (by positivity)

theorem optimize {p a D V : ℝ} (hp : 1/2 < p) (hq : p < 1)
    (ha : a = 1+2*bias p) (hd : 0 < D) (hs : D^2 = a^2 - bias p^2)
    (hv : V*(a+D) = 1) (hV : V^2 < 1) :
    ∃ R : ℝ, 0 < R ∧ R^2 ≤ 1 ∧ cost p 0 R V = (1-bias p^2)*V/4 := by
  have hc : 0 < bias p := by unfold bias; linarith
  have he : 0 < scale p := by
    have hr : 0 < p := by linarith
    have hr' : 0 < 1-p := by linarith
    unfold scale
    positivity
  have hu : 0 < height V := Real.sqrt_pos.mpr (sub_pos.mpr hV)
  have hb : 0 < a-V := by nlinarith [sq_nonneg (V-1)]
  have hs' : a-D = bias p^2 * V := by
    linear_combination (D-a) * hv - V * hs
  have hn : (scale p * height V)^2 + (a-V)^2 = D^2 := by
    rw [mul_pow,scale_sq hp hq,height_sq hV.le]
    linear_combination -hv - V * hs' - hs
  let R := scale p * height V / D
  let Z := (a-V)/D
  have hrz : R^2+Z^2=1 := by
    unfold R Z
    rw [div_pow,div_pow,← add_div,hn]
    exact div_self (by positivity)
  have hz : height R = Z := by
    rw [height, show 1-R^2 = Z^2 by linarith only [hrz]]
    exact Real.sqrt_sq (div_nonneg hb.le hd.le)
  refine ⟨R, div_pos (mul_pos he hu) hd, by nlinarith only [hrz,sq_nonneg Z], ?_⟩
  have ht : scale p * R * height V + (a-V)*Z = D := by
    unfold R Z
    field_simp
    linarith only [hn]
  have h0 : height 0 = 1 := by simp [height]
  unfold cost
  rw [h0,hz]
  rw [ha] at ht hs'
  linarith only [ht,hs']

theorem choice {p : ℝ} (hp : 1/2 < p) (hq : p < 1) :
    ∃ R V : ℝ, 0 < R ∧ R^2 ≤ 1 ∧ V^2 ≤ 1 ∧ cost p 0 R V = fraction p := by
  let a := 1+2*bias p
  let D := √(a^2-bias p^2)
  let V := 1/(a+D)
  have hc : 0 < bias p := by unfold bias; linarith
  have ha : 1 < a := by unfold a; linarith
  have hx : 0 < a^2-bias p^2 := by unfold a; nlinarith
  have hd : 0 < D := Real.sqrt_pos.mpr hx
  have hs : D^2 = a^2-bias p^2 := Real.sq_sqrt hx.le
  have h' : 1 < a+D := by linarith
  have hpos : 0 < a+D := by linarith
  have hv : V*(a+D) = 1 := div_mul_cancel₀ 1 hpos.ne'
  have hu : V^2 < 1 := by
    have hh : 0 < V := one_div_pos.mpr hpos
    have hlt : V < 1 := (div_lt_one hpos).mpr h'
    nlinarith
  obtain ⟨R,hr,hR,he⟩ := optimize hp hq rfl hd hs hv hu
  refine ⟨R,V,hr,hR,hu.le,he.trans ?_⟩
  change (1-bias p^2)*(1/(a+D))/4 = (1-bias p^2)/(4*(a+D))
  field_simp

end
end N18.Restriction

