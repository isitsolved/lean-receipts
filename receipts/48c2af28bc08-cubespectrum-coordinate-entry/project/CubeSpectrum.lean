import CubeSpectrum.Entries
import CubeSpectrum.Certificates
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas

namespace CubeSpectrum
noncomputable section

def top : (n : ℕ) → Cube n
  | 0 => ()
  | n+1 => (true, top n)

lemma weight_top (n : ℕ) (s : Cube n) : weight n s = n ↔ s = top n := by
  induction n with
  | zero => cases s; simp [top, weight]
  | succ n ih =>
    obtain ⟨b,s⟩ := s
    have h := weight_le n s
    cases b <;> simp [weight, top, ih, show weight n s ≠ n+1 by omega]

theorem nonparity_positive {u : ℝ} (lo : 0 < u) (hi : u < 1)
    (s : Cube 8) (hs : s ≠ top 8) : 0 < eigen 8 (kernel u) s := by
  have h := weight_le 8 s
  have hn := mt (weight_top 8 s).mp hs
  have : weight 8 s = 0 ∨ weight 8 s = 1 ∨ weight 8 s = 2 ∨ weight 8 s = 3 ∨
      weight 8 s = 4 ∨ weight 8 s = 5 ∨ weight 8 s = 6 ∨ weight 8 s = 7 := by omega
  rcases this with h|h|h|h|h|h|h|h
  · rw [eigen, h]; exact positive0 lo hi
  · rw [eigen, h]; exact positive1 lo hi
  · rw [eigen, h]; exact positive2 lo hi
  · rw [eigen, h]; exact positive3 lo hi
  · rw [eigen, h]; exact positive4 lo hi
  · rw [eigen, h]; exact positive5 lo hi
  · rw [eigen, h]; exact positive6 lo hi
  · rw [eigen, h]; exact positive7 lo hi

theorem parity_formula {u : ℝ} (lo : 0 < u) (hi : u < 1) :
    eigen 8 (kernel u) (top 8) = (505774080 * u^8 * (1-u^2) / common u) * cubic (u^2) := by
  have h := cleared8 lo hi
  have ht : weight 8 (top 8) = 8 := (weight_top ..).2 rfl
  simp only [eigen, ht, Nat.sub_self]
  rw [div_mul_eq_mul_div, eq_div_iff (common_pos lo hi).ne', mul_comm]
  exact h

lemma parity_factor_pos {u : ℝ} (lo : 0 < u) (hi : u < 1) :
    0 < 505774080 * u^8 * (1-u^2) / common u := by
  have := common_pos lo hi
  have : 0 < 1-u^2 := by nlinarith [mul_pos lo (sub_pos.mpr hi)]
  positivity

lemma onto (n) : Function.Surjective (W n) := by
  intro w
  refine ⟨fun s => W n w s / 2^n, ?_⟩
  funext x
  change (∑ s, character n x s * (W n w s / 2^n)) = w x
  simp_rw [← mul_div_assoc]
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  change W n (W n w) x * (2^n)⁻¹ = w x
  rw [twice]; field_simp

lemma W_zero (n) : W n 0 = 0 := by funext x; simp [W]

def spike (s : Cube 8) (x : Cube 8) : ℝ := by classical exact if x=s then 1 else 0

lemma form_spike (u : ℝ) (s : Cube 8) :
    form 8 (kernel u) (W 8 (spike s)) = 256 * eigen 8 (kernel u) s := by
  rw [diagonal]
  simp [spike, ite_pow, mul_ite]
  <;> norm_num

def PSD (u : ℝ) := ∀ w, 0 ≤ form 8 (kernel u) w
def PD (u : ℝ) := ∀ w, w ≠ 0 → 0 < form 8 (kernel u) w

lemma all_nonneg {u : ℝ} (lo : 0 < u) (hi : u < 1) (h : 0 ≤ cubic (u^2))
    (s : Cube 8) : 0 ≤ eigen 8 (kernel u) s := by
  by_cases hs : s = top 8
  · rw [hs, parity_formula lo hi]; exact mul_nonneg (parity_factor_pos lo hi).le h
  · exact (nonparity_positive lo hi s hs).le

theorem psd_iff {u : ℝ} (lo : 0 < u) (hi : u < 1) : PSD u ↔ 0 ≤ cubic (u^2) := by
  constructor
  · intro h
    have b := h (W 8 (spike (top 8)))
    rw [form_spike, parity_formula lo hi] at b
    exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right b (by norm_num)) (parity_factor_pos lo hi)
  · intro h w
    obtain ⟨a,rfl⟩ := onto 8 w
    rw [diagonal]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun s _ => mul_nonneg (all_nonneg lo hi h s) (sq_nonneg _))

theorem pd_iff {u : ℝ} (lo : 0 < u) (hi : u < 1) : PD u ↔ 0 < cubic (u^2) := by
  constructor
  · intro h
    have nz : W 8 (spike (top 8)) ≠ 0 := by
      intro he
      have H := twice 8 (spike (top 8)) (top 8)
      rw [he,W_zero] at H
      norm_num [spike] at H
    have H := h _ nz
    rw [form_spike, parity_formula lo hi] at H
    exact pos_of_mul_pos_right (pos_of_mul_pos_right H (by norm_num)) (parity_factor_pos lo hi).le
  · intro h w hw
    obtain ⟨a,rfl⟩ := onto 8 w
    have ex : ∃ s, a s ≠ 0 := by
      by_contra! Hz
      exact hw ((congrArg (W 8) (show a=0 from funext Hz)).trans (W_zero 8))
    obtain ⟨t,ht⟩ := ex
    rw [diagonal]
    apply mul_pos (by norm_num)
    apply Finset.sum_pos' (fun s _ => mul_nonneg (all_nonneg lo hi h.le s) (sq_nonneg _))
    refine ⟨t, Finset.mem_univ _, mul_pos ?_ (sq_pos_of_ne_zero ht)⟩
    by_cases he : t = top 8
    · rw [he, parity_formula lo hi]; exact mul_pos (parity_factor_pos lo hi) h
    · exact nonparity_positive lo hi t he

theorem boundary_null {u : ℝ} (lo : 0 < u) (hi : u < 1) (h : cubic (u^2)=0)
    (a : Cube 8 → ℝ) :
    form 8 (kernel u) (W 8 a) = 0 ↔ ∀ s, s ≠ top 8 → a s = 0 := by
  rw [diagonal, mul_eq_zero]
  simp only [pow_ne_zero 8 (by norm_num : (2:ℝ) ≠ 0), false_or]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun s _ => mul_nonneg (all_nonneg lo hi h.ge s) (sq_nonneg _))]
  constructor
  · intro H s hs
    have he := H s (Finset.mem_univ _)
    rcases mul_eq_zero.mp he with he|he
    · exact ((nonparity_positive lo hi s hs).ne' he).elim
    · simpa using he
  · intro H s _
    by_cases hs : s = top 8
    · simp [hs, parity_formula lo hi, h]
    · simp [H s hs]

lemma cubic_mono : StrictMonoOn cubic (Set.Icc (0:ℝ) 1) := by
  intro x hx y hy hxy
  have H : 0 < 4*(y^2+y*x+x^2) + 791-190*(y+x) := by
    nlinarith [sq_nonneg y, sq_nonneg x, mul_nonneg hy.1 hx.1, hx.2,hy.2]
  unfold cubic
  nlinarith only [mul_pos (sub_pos.mpr hxy) H]

theorem unique_crossing : ∃! z : ℝ, z ∈ Set.Ioo (0:ℝ) 1 ∧ cubic z = 0 := by
  have hc : Continuous cubic := by unfold cubic; fun_prop
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc (cubic 0) (cubic 1) by constructor <;> norm_num [cubic])
  have h0 : z ≠ 0 := by rintro rfl; norm_num [cubic] at he
  have h1 : z ≠ 1 := by rintro rfl; norm_num [cubic] at he
  refine ⟨z, ⟨⟨lt_of_le_of_ne hz.1 h0.symm, lt_of_le_of_ne hz.2 h1⟩, he⟩, ?_⟩
  intro y hy
  exact cubic_mono.injOn ⟨hy.1.1.le,hy.1.2.le⟩ hz (hy.2.trans he.symm)

theorem radius_threshold {z r : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1) (root : cubic z = 0)
    (lo : 0 < r) (hi : r < 1) :
    (PSD (r^2) ↔ z ≤ r^4) ∧ (PD (r^2) ↔ z < r^4) := by
  have hu : r^2 < 1 := by nlinarith [mul_pos lo (sub_pos.mpr hi)]
  have hr : r^4 ∈ Set.Icc (0:ℝ) 1 := by
    constructor
    · positivity
    · nlinarith [mul_pos (sq_pos_of_pos lo) (sub_pos.mpr hu)]
  have hz' : z ∈ Set.Icc (0:ℝ) 1 := ⟨hz.1.le,hz.2.le⟩
  rw [psd_iff (sq_pos_of_pos lo) hu, pd_iff (sq_pos_of_pos lo) hu,
    show (r^2)^2 = r^4 by ring, ← root]
  exact ⟨cubic_mono.le_iff_le hz' hr, cubic_mono.lt_iff_lt hz' hr⟩

end
end CubeSpectrum
