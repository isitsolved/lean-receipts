import TanCoeffs

noncomputable section
open Filter Topology Real Finset
namespace TanTail

def w (n : ℕ) (z l : ℝ) : ℝ :=
  l^(n+1)*((2*(n:ℝ)+1) - (2*(n:ℝ)-1)*(l*z))/(1-l*z)^2

def W (n : ℕ) (z : ℝ) : ℝ := ∑' j, w n z (L (j+1))
def d (n : ℕ) : ℝ := (2*(n:ℝ)+1) * delta n

lemma w_geo (n : ℕ) {z l : ℝ} (h : 0 ≤ l*z) (h' : l*z < 1) :
    HasSum (fun k : ℕ => (2*(↑(n+k):ℝ)+1)*l^(n+k+1)*z^k) (w n z l) := by
  have ht := hasSum_coe_mul_geometric_of_norm_lt_one (r := l*z)
    (by rwa [Real.norm_eq_abs, abs_of_nonneg h])
  have hg := hasSum_geometric_of_lt_one h h'
  have he := ((hg.mul_left (2*(n:ℝ)+1)).add (ht.mul_left 2)).mul_left (l^(n+1))
  convert he using 1
  · ext k
    rw [show n+k+1=n+1+k by omega, pow_add l (n+1), mul_pow]
    push_cast
    ring
  · have : 0 < 1 - l*z := by linarith
    unfold w
    field_simp
    ring

lemma w_nonneg (n : ℕ) (hn : 0<n) {z l : ℝ} (hz : 0 ≤ z) (hl : 0 < l)
    (ht : l*z < 1) : 0 ≤ w n z l := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h' : 0 ≤ 2*(n:ℝ)+1-(2*(n:ℝ)-1)*(l*z) := by nlinarith
  exact div_nonneg (mul_nonneg (by positivity) h') (sq_nonneg _)

lemma w_le (n : ℕ) (hn : 0<n) {z l C : ℝ} (hz : 0 ≤ z) (hl : 0 < l)
    (ht : l*z < 1) (hb : 1 ≤ C*(1-l*z)^2) : w n z l ≤ C*(2*(n:ℝ)+1)*l^(n+1) := by
  unfold w
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < 1 - l*z := by linarith
  apply (div_le_iff₀ (by positivity : 0 < (1-l*z)^2)).2
  calc
    _ ≤ l^(n+1)*(2*(n:ℝ)+1) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sub_le_self _ (mul_nonneg (by linarith) (by positivity))
    _ ≤ _ := by
      nlinarith only [mul_le_mul_of_nonneg_left hb
        (show 0 ≤ l^(n+1)*(2*(n:ℝ)+1) by positivity)]

lemma w_sum (n : ℕ) (hn : 0 < n) {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 4) :
    Summable fun j => w n z (L (j+1)) := by
  have h : ∀ j : ℕ, L (j+1)*z ≤ 4/9 := fun j => by
    nlinarith [mul_le_mul_of_nonneg_right (L_le j) hz]
  exact Summable.of_nonneg_of_le
    (fun j => w_nonneg n hn hz (L_pos _) (by linarith [h j]))
    (fun j => w_le (C := 4) n hn hz (L_pos _) (by linarith [h j]) (by nlinarith [h j]))
    ((delta_sum n).mul_left _)

lemma W_le (n : ℕ) (hn : 0 < n) {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 2) :
    W n z ≤ 2*(2*(n:ℝ)+1)*delta n := by
  have h : ∀ j : ℕ, L (j+1)*z ≤ 2/9 := fun j => by
    nlinarith [mul_le_mul_of_nonneg_right (L_le j) hz]
  unfold W delta
  rw [← tsum_mul_left]
  exact (w_sum n hn hz (by linarith)).tsum_le_tsum
    (fun j => w_le (C := 2) n hn hz (L_pos _) (by linarith [h j]) (by nlinarith [h j]))
    ((delta_sum n).mul_left _)

lemma W_one : W 1 4 = 1/9 := by
  have h0 : Summable L := by simpa using (odd_sum 0).summable
  have h1 := (summable_nat_add_iff 1).2 h0
  have h2 := (summable_nat_add_iff 1).2 h1
  have h := ((h0.hasSum.sub h1.hasSum).sub (h1.hasSum.sub h2.hasSum)).mul_left (1/8)
  have h' : HasSum (fun j => w 1 4 (L (j+1))) (1/9) := by
    convert h using 1
    · ext j
      simp only [w, L, Nat.cast_add, Nat.cast_one, show (1:ℕ)+1 = 2 from rfl]
      have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg j
      have hn : 0 < (2*((j:ℝ)+1)+1)^2 - 4 := by nlinarith
      rw [show 1 - 1/(2*((j:ℝ)+1)+1)^2*4 =
        ((2*((j:ℝ)+1)+1)^2-4)/(2*((j:ℝ)+1)+1)^2 by field_simp]
      field_simp
      ring
    · have hd := h0.tsum_eq_zero_add
      have he := h1.tsum_eq_zero_add
      simp only [show L 0 = 1 from L_zero, show L (0+1) = 1/9 by norm_num [L]] at hd he
      linarith
  exact h'.tsum_eq

lemma W_series (n : ℕ) (hn : 0 < n) {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 4) :
    HasSum (fun k => d (n+k) * z^k) (W n z) := by
  let F : ℕ → ℕ → ℝ := fun j k => (2*(↑(n+k):ℝ)+1)*(L (j+1))^(n+k+1)*z^k
  have h : ∀ j, HasSum (F j) (w n z (L (j+1))) := by
    intro j
    apply w_geo _ (mul_nonneg (L_pos _).le hz)
    nlinarith [mul_le_mul_of_nonneg_right (L_le j) hz]
  have ht : Summable (Function.uncurry F) := by
    refine (summable_prod_of_nonneg ?_).mpr ⟨fun j => (h j).summable, ?_⟩
    · intro p
      unfold Function.uncurry F
      have := L_pos (p.1+1)
      positivity
    · simpa only [Function.uncurry_apply_pair, fun j => (h j).tsum_eq] using w_sum n hn hz hz'
  have hw : (∑' j, ∑' k, F j k) = W n z :=
    tsum_congr fun j => (h j).tsum_eq
  have hd : (fun k => d (n+k) * z^k) = (fun k => ∑' j, F j k) := by
    ext k
    simp only [F, d, delta, tsum_mul_right, tsum_mul_left]
  rw [hd, ← hw, ← ht.tsum_comm]
  exact ht.prod_symm.prod.hasSum

end TanTail

