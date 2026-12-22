module
public import H2Event_v001
@[expose] public section
open MeasureTheory Filter
open scoped Topology ENNReal
noncomputable section
namespace IV

def n0 (l : ℝ) : ℕ := ⌊Real.logb 4 (3 / l ^ 2)⌋₊
def u (l : ℝ) : ℝ := (l ^ 2 / 3) * (4 : ℝ) ^ n0 l
def eta (l : ℝ) (m : ℕ) : ℝ := u l / 4 ^ m
def window (d : ℕ) (e : ℝ) : Set ℝ :=
  if d = 3 then Set.Ioo (-6 + e / 2) (-6 + e)
  else Set.Ioo (-2 * (d : ℝ) + 1 / 200) (-2 * (d : ℝ) + 1 / 100)
def rate (d m : ℕ) (q C : ℝ) : ℝ :=
  (1 + C * ((m : ℝ) + 1)) *
    Real.exp (20 * (d : ℝ) * (m : ℝ) * Real.log 4 -
      (4 : ℝ) ^ (q * ((m : ℝ) / 2 - 1)))
theorem u_range {l : ℝ} (hl : 0 < l) (hs : l ≤ 1) : u l ∈ Set.Ioc (1/4 : ℝ) 1 := by
  have hp : 0 < l ^ 2 := by positivity
  have hr : 1 ≤ 3 / l ^ 2 := (le_div_iff₀ hp).2 (by nlinarith)
  have hx : 0 < 3 / l ^ 2 := by positivity
  have hb : (1 : ℝ) < 4 := by norm_num
  have ha : (4 : ℝ) ^ (n0 l) ≤ 3 / l ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.le_logb_iff_rpow_le hb hx]
    exact Nat.floor_le (Real.logb_nonneg hb hr)
  have hb' : 3 / l ^ 2 < (4 : ℝ) ^ ((n0 l : ℝ) + 1) :=
    (Real.logb_lt_iff_lt_rpow hb hx).mp (Nat.lt_floor_add_one _)
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 4), Real.rpow_one, Real.rpow_natCast] at hb'
  constructor
  · unfold u
    linarith [(div_lt_iff₀ hp).mp hb']
  · unfold u
    linarith [(le_div_iff₀ hp).mp ha]

theorem coupling {l : ℝ} (hl : 0 < l) :
    Real.sqrt (3 * u l) / (2 : ℝ) ^ n0 l = l := by
  apply (div_eq_iff (by positivity : (2 : ℝ) ^ n0 l ≠ 0)).mpr
  have h : 3 * u l = (l * 2 ^ n0 l) ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm (n0 l) 2, pow_mul]
    unfold u
    ring
  rw [h, Real.sqrt_sq (by positivity)]

theorem small {n : ℕ} {l : ℝ} (hl : 0 < l)
    (hs : l < (1 : ℝ) / 4 ^ n) : n ≤ n0 l ∧ l ≤ 1 := by
  have hb : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
  have ha := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 ^ n)).mp hs
  have h1 : l ≤ 1 := by nlinarith
  refine ⟨Nat.le_floor ?_, h1⟩
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < l ^ 2)).2
  have h2 := mul_le_mul_of_nonneg_right ha.le hl.le
  nlinarith

theorem eta_pos {l : ℝ} (hl : 0 < l) (m : ℕ) : 0 < eta l m := by
  unfold eta u
  positivity

/-- Vary only the dummy integer of Xu's analytic estimate, never the random model. -/
theorem pay (d m : ℕ) (q C : ℝ) (hC : 0 ≤ C) :
    rate d m q C * (4 : ℝ)^m ≤ rate (d+1) m q C := by
  unfold rate
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [show (4:ℝ)^m = Real.exp ((m:ℝ) * Real.log 4) by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]]
  rw [← Real.exp_add, Real.exp_le_exp]
  push_cast
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m)
    (Real.log_pos (by norm_num : (1:ℝ) < 4)).le]

theorem uniform_rate (d : ℕ) (q C : ℝ) (hq : 0 < q) (hC : 0 ≤ C)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ l : ℝ, 0 < l → l < δ →
      ∀ m : ℕ, 4 * n0 l ≤ m → rate d m q C / eta l m < ε := by
  have ht := AndersonAC.SolS78.abort_bound_tendsto_proof (d+1) q C hq hC
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually
    (gt_mem_nhds (show 0 < ε / 4 by positivity)))
  refine ⟨1 / 4 ^ N, by positivity, ?_⟩
  intro l hl hs m hm
  obtain ⟨hn, h1⟩ := small hl hs
  have hu := (u_range hl h1).1
  have h : rate (d+1) m q C < ε / 4 := hN m (by omega)
  rw [eta, div_div_eq_mul_div]
  apply (div_lt_iff₀ (by linarith : 0 < u l)).mpr
  exact lt_trans ((pay d m q C hC).trans_lt h) (by nlinarith)

/-- A calculation on the *weaker upper bound*, independent of all random events. -/
theorem weak_exact (l : ℝ) (m : ℕ) :
    Real.exp (-(m:ℝ)) / eta l m = (4 / Real.exp 1) ^ m / u l := by
  have h : Real.exp (m:ℝ) = Real.exp 1 ^ m := by
    simpa using Real.exp_natCast_mul m 1
  rw [eta, div_div_eq_mul_div, Real.exp_neg, h, div_pow, div_eq_mul_inv (4 ^ m), mul_comm]

theorem weak_diverges {l : ℝ} (hl : 0 < l) :
    Tendsto (fun m : ℕ => Real.exp (-(m:ℝ)) / eta l m) atTop atTop := by
  have hb : (1:ℝ) < 4 / Real.exp 1 :=
    (lt_div_iff₀ (Real.exp_pos _)).mpr (by linarith [Real.exp_one_lt_three])
  have hu : 0 < u l := by unfold u; positivity
  simp_rw [weak_exact, div_eq_mul_inv _ (u l)]
  exact (tendsto_pow_atTop_atTop_of_one_lt hb).atTop_mul_const (inv_pos.mpr hu)

/-- Arbitrarily small admissible couplings, an energy, a scale of each parity,
and the positive true height. This does not create an artificial successful run. -/
theorem scales_nonempty (d N : ℕ) {e b : ℝ} (he : 0 < e) (hb : 0 < b) :
    ∃ l E : ℝ, 0 < l ∧ l < b ∧ E ∈ window d e ∧ N ≤ n0 l ∧
      u l ∈ Set.Ioc (1/4 : ℝ) 1 ∧
      ∀ k : ℕ, 4 * n0 l ≤ 4 * n0 l + k ∧ 0 < eta l (4 * n0 l + k) := by
  have h : (window d e).Nonempty := by
    unfold window
    split <;> exact Set.nonempty_Ioo.mpr (by linarith)
  obtain ⟨E,hE⟩ := h
  obtain ⟨l,hl,hs⟩ := exists_between (lt_min hb
    (show (0:ℝ) < 1 / 4 ^ N by positivity))
  obtain ⟨hn,h1⟩ := small hl (lt_of_lt_of_le hs (min_le_right _ _))
  exact ⟨l,E,hl,hs.trans_le (min_le_left _ _),hE,hn,u_range hl h1,
    fun k => ⟨Nat.le_add_right _ _, eta_pos hl _⟩⟩

theorem last_is_late (m : ℕ) : m + 1 ∈ Finset.Ioc (m / 2) (m + 1) :=
  Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩
end IV

#print axioms IV.uniform_rate
#print axioms IV.weak_diverges
#print axioms IV.scales_nonempty
#print axioms AndersonAC.AgentS78.iv_disciplines
#print axioms AndersonAC.AgentS78.trueConfig_law
