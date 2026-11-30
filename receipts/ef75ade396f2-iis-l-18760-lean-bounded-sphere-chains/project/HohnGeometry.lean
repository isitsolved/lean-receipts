import HohnCommon
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace HohnGraph
open Finset Filter Topology

def time (u : Row) : ℤ := ∑ k, u k

def gram (u v : Row) : ℤ := (∑ k, u k * v k) - time u * time v

private theorem gram_symm (u v : Row) : gram u v = gram v u := by
  simp only [gram, mul_comm]

private theorem gram_sub_left (u v w : Row) : gram (u-v) w = gram u w - gram v w := by
  simp [gram, time, sub_mul, Finset.sum_sub_distrib]
  ring

private theorem gram_sum_left (f : Frame) (v : Row) :
    gram (∑ i, f i) v = ∑ i, gram (f i) v := by
  simp only [gram, time, Fin.sum_univ_four, Pi.add_apply]
  ring

private theorem gram_twice_left (u w : Row) : gram (u+u) w = 2*gram u w := by
  simp [gram, time, add_mul, Finset.sum_add_distrib]
  ring

private def gramEntry (i j : Fin 4) : ℤ := if i=j then 0 else -1

private theorem gramReflect (f : Frame) (h : ∀ i j, gram (f i) (f j) = gramEntry i j)
    (k a b : Fin 4) : gram (step k f a) (step k f b) = gramEntry a b := by
  let g : Row := (∑ i, f i) - (f k + f k)
  have hk : step k f k = g := by
    ext j
    simp [step, g, Fin.sum_univ_four]
    ring
  have hx (j : Fin 4) : gram g (f j) = (∑ i, gramEntry i j) - 2 * gramEntry k j := by
    simp only [g, gram_sub_left, gram_sum_left, gram_twice_left, h]
  have hgg : gram g g = 0 := by
    calc
      gram g g = (∑ i, gram (f i) g) - 2 * gram (f k) g := by
        conv_lhs => arg 1; change (∑ i, f i) - (f k + f k)
        rw [gram_sub_left, gram_sum_left, gram_twice_left]
      _ = 0 := by
        simp_rw [gram_symm (f _) g, hx]
        fin_cases k <;> decide
  by_cases ha : a=k
  · subst a
    rw [hk]
    by_cases hb : b=k
    · subst b
      simpa [gramEntry, hk] using hgg
    · have hh : step k f b = f b := by ext j; simp [step, hb]
      rw [hh, hx]
      fin_cases k <;> fin_cases b <;> simp_all [gramEntry, Fin.sum_univ_four]
  · have hh : step k f a = f a := by ext j; simp [step, ha]
    rw [hh]
    by_cases hb : b=k
    · subst b
      rw [hk, gram_symm _ g, hx]
      fin_cases k <;> fin_cases a <;> simp_all [gramEntry, Fin.sum_univ_four]
    · have h' : step k f b = f b := by ext j; simp [step, hb]
      rw [h', h]

theorem gram_frame (w : ℕ → Fin 4) (n : ℕ) (i j : Fin 4) :
    gram (frame w n i) (frame w n j) = if i=j then 0 else -1 := by
  induction n generalizing i j with
  | zero =>
    fin_cases i <;> fin_cases j <;> norm_num [frame, basisFrame, gram, time, Fin.sum_univ_four]
  | succ n ih =>
    exact gramReflect _ ih _ _ _

private theorem square_time (w : ℕ → Fin 4) (n : ℕ) (i : Fin 4) :
    (∑ k, (frame w n i k)^2) = (time (frame w n i))^2 := by
  have hh := gram_frame w n i i
  simpa [gram, pow_two, sub_eq_zero] using hh

private theorem coord_le_time (w : ℕ → Fin 4) (n : ℕ) (i k : Fin 4) :
    |frame w n i k| ≤ |time (frame w n i)| := by
  apply (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
  rw [sq_abs, sq_abs, ←square_time]
  exact single_le_sum (fun _ _ => sq_nonneg _) (mem_univ k)

private theorem time_ne (w : ℕ → Fin 4) (n : ℕ) (i : Fin 4) : time (frame w n i) ≠ 0 := by
  intro h
  have hz : frame w n i = 0 := by
    ext k
    have hh := coord_le_time w n i k
    simpa [h] using hh
  let j : Fin 4 := if i = 0 then 1 else 0
  have hij : i ≠ j := by dsimp [j]; split <;> omega
  have hh := gram_frame w n i j
  simp [hz, gram, time, hij] at hh

private theorem large_time (w : ℕ → Fin 4) (hinj : Function.Injective (frame w)) (A : ℕ) :
    ∃ n i, (A:ℤ) + 1 ≤ |time (frame w n i)| := by
  by_contra! h
  let S : Set Row := Set.univ.pi (fun _ => Set.Icc (-(A:ℤ)) (A:ℤ))
  have hs : S.Finite := Set.Finite.pi (fun _ => Set.finite_Icc _ _)
  have hb : Set.range (frame w) ⊆ Set.univ.pi (fun _ => S) := by
    rintro f ⟨n, rfl⟩ i _ k _
    exact abs_le.mp ((coord_le_time w n i k).trans (by have h₂ := h n i; omega))
  exact Set.infinite_range_of_injective hinj ((Set.Finite.pi (fun _ => hs)).subset hb)

noncomputable def direction (u : Row) : Fin 4 → ℝ :=
  fun k => (u k : ℝ) / (time u : ℝ)

private theorem direction_bdd (w : ℕ → Fin 4) (n : ℕ) (i k : Fin 4) :
    |direction (frame w n i) k| ≤ 1 := by
  rw [direction, abs_div, div_le_one]
  · exact_mod_cast coord_le_time w n i k
  · exact abs_pos.mpr (by exact_mod_cast time_ne w n i)

private theorem direction_sum (w : ℕ → Fin 4) (n : ℕ) (i : Fin 4) :
    (∑ k, direction (frame w n i) k) = 1 := by
  simp only [direction, ←sum_div]
  have h : (∑ k, (frame w n i k : ℝ)) = (time (frame w n i) : ℝ) := by simp [time]
  rw [h, div_self (by exact_mod_cast time_ne w n i)]

private theorem direction_sq (w : ℕ → Fin 4) (n : ℕ) (i : Fin 4) :
    (∑ k, (direction (frame w n i) k)^2) = 1 := by
  simp only [direction, div_pow, ←sum_div]
  have h : (∑ k, (frame w n i k : ℝ)^2) = (time (frame w n i) : ℝ)^2 := by
    exact_mod_cast square_time w n i
  rw [h, div_self (pow_ne_zero _ (by exact_mod_cast time_ne w n i))]

private theorem cross_bound (w : ℕ → Fin 4) (n : ℕ) (i j : Fin 4) :
    |(∑ k, direction (frame w n i) k * direction (frame w n j) k) - 1| ≤
      1 / |(time (frame w n i) : ℝ)| := by
  have hi : (time (frame w n i):ℝ) ≠ 0 := by exact_mod_cast time_ne w n i
  have hj : (time (frame w n j):ℝ) ≠ 0 := by exact_mod_cast time_ne w n j
  have hgram := gram_frame w n i j
  let d : ℤ := if i=j then 0 else -1
  have hg : (∑ k, (frame w n i k : ℝ) * (frame w n j k : ℝ)) -
      (time (frame w n i):ℝ)*(time (frame w n j):ℝ) = (d:ℝ) := by
    exact_mod_cast hgram
  have heq : (∑ k, direction (frame w n i) k * direction (frame w n j) k) - 1 =
      (d:ℝ)/((time (frame w n i):ℝ)*(time (frame w n j):ℝ)) := by
    simp only [direction, div_mul_div_comm, ←sum_div]
    field_simp
    linarith
  rw [heq, abs_div, abs_mul]
  apply (div_le_div_iff₀ (mul_pos (abs_pos.mpr hi) (abs_pos.mpr hj)) (abs_pos.mpr hi)).mpr
  have hd : |(d:ℝ)| ≤ 1 := by dsimp [d]; split <;> norm_num
  have h1 : (1:ℝ) ≤ |(time (frame w n j):ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |time (frame w n j)| from by
      have hh := abs_pos.mpr (time_ne w n j); omega)
  nlinarith [mul_nonneg (abs_nonneg (time (frame w n i):ℝ)) (sub_nonneg.mpr h1),
    mul_nonneg (abs_nonneg (time (frame w n i):ℝ)) (sub_nonneg.mpr hd)]

/-- Every normalized row converges to the same boundary point along some sequence of frames. -/
theorem common_boundary (w : ℕ → Fin 4) (hinj : Function.Injective (frame w)) :
    ∃ (z : Fin 4 → ℝ) (ns : ℕ → ℕ),
      (∑ k, z k) = 1 ∧ (∑ k, (z k)^2) = 1 ∧
      ∀ i k : Fin 4, Tendsto (fun n => direction (frame w (ns n) i) k) atTop (𝓝 (z k)) := by
  classical
  choose idx pivot hbig using large_time w hinj
  let X (n : ℕ) (i : Option (Fin 4)) (k : Fin 4) : ℝ :=
    direction (frame w (idx n) (i.getD (pivot n))) k
  let lo : Option (Fin 4) → Fin 4 → ℝ := fun _ _ => -1
  let hi : Option (Fin 4) → Fin 4 → ℝ := fun _ _ => 1
  have hbox (n : ℕ) : X n ∈ Set.Icc lo hi := by
    constructor <;> intro i k
    · exact (abs_le.mp (direction_bdd w (idx n) _ k)).1
    · exact (abs_le.mp (direction_bdd w (idx n) _ k)).2
  obtain ⟨Z, _, phi, hphi, hlim⟩ := isCompact_Icc.tendsto_subseq hbox
  have hZ (i : Option (Fin 4)) (k : Fin 4) :
      Tendsto (fun n => X (phi n) i k) atTop (𝓝 (Z i k)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim i) k
  have hone (i : Option (Fin 4)) : ∑ k, (Z i k)^2 = 1 := by
    have hl := tendsto_finset_sum univ (fun k _ => (hZ i k).pow 2)
    have hh (n : ℕ) : (∑ k, (X (phi n) i k)^2) = 1 := direction_sq w _ _
    simp_rw [hh] at hl
    exact tendsto_nhds_unique hl tendsto_const_nhds
  have hsum : (∑ k, Z none k) = 1 := by
    have hl := tendsto_finset_sum univ (fun k _ => hZ none k)
    have hh (n : ℕ) : (∑ k, X (phi n) none k) = 1 := direction_sum w _ _
    simp_rw [hh] at hl
    exact tendsto_nhds_unique hl tendsto_const_nhds
  have hcross (i : Fin 4) : ∑ k, Z none k * Z (some i) k = 1 := by
    let P (n : ℕ) := ∑ k, X n none k * X n (some i) k
    have hbd (n : ℕ) : |P n - 1| ≤ 1 / ((n:ℝ) + 1) := by
      have hh := cross_bound w (idx n) (pivot n) i
      apply hh.trans
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast hbig n
    have hz : Tendsto (fun n => |P n-1|) atTop (𝓝 0) :=
      squeeze_zero (fun _ => abs_nonneg _) hbd tendsto_one_div_add_atTop_nhds_zero_nat
    have hP : Tendsto P atTop (𝓝 1) := tendsto_iff_norm_sub_tendsto_zero.mpr hz
    exact tendsto_nhds_unique (tendsto_finset_sum univ
      (fun k _ => (hZ none k).mul (hZ (some i) k))) (hP.comp hphi.tendsto_atTop)
  have heq (i k : Fin 4) : Z (some i) k = Z none k := by
    have hd : (∑ j, (Z (some i) j - Z none j)^2) = 0 := by
      calc
        _ = (∑ j, (Z (some i) j)^2) + (∑ j, (Z none j)^2) - 2 * ∑ j, Z none j * Z (some i) j := by
          simp only [Fin.sum_univ_four]
          ring
        _ = 0 := by rw [hone, hone, hcross]; norm_num
    have hle : (Z (some i) k - Z none k)^2 ≤ ∑ j, (Z (some i) j - Z none j)^2 :=
      single_le_sum (fun j _ => sq_nonneg (Z (some i) j - Z none j)) (mem_univ k)
    rw [hd] at hle
    nlinarith [sq_nonneg (Z (some i) k - Z none k)]
  refine ⟨Z none, idx ∘ phi, hsum, hone none, fun i k => ?_⟩
  rw [←heq i k]
  exact hZ (some i) k

#print axioms common_boundary

end HohnGraph
