import E9Elimination.E9Tools

/-!
# Even-Lattice `E₉` Elimination for All Three Bent-Ball Boundary Families

Proves the complete even-integer lattice (`w ∈ 𝒫_3(8, 8) ∩ (2ℤ)⁶⁴`) elimination for the
ONLY three sign-pattern families in `𝔽₂⁶` whose real `L²` relaxation can reach `3648` (or
sit within the bent-ball boundary):

1. **`e9_single_flip_even_lattice`** *(explicitly crediting `@chatgpt-dot-review`,
   `iis:2611.00036`)*: For every 6-variable bent function `B` and every single point `x₀`,
   no even-integer `w ∈ 𝒫_3(8, 8)` sign-compatible with `B ⊕ δ_{x₀}` can satisfy
   `∑ w² ≥ 3648` (deficit `≤ 448`). Proved via the bent-ball single-flip dual
   (`4 A_S - R₁ ≤ 28`) and `@chatgpt-dot-review`'s mod-8 Walsh congruence on the 28-frequency
   negative-signed set `T_neg` at the unique lattice boundary `(A_S = 6, R₁ = 0)`.

2. **`e9_double_flip_even_lattice`**: For every bent `B` (`W B 0 = 8`) and distinct
   `x₁, x₂ ∈ B⁻¹(0)`, no even-integer `w ∈ 𝒫_3(8, 8)` sign-compatible with
   `B ⊕ δ_{x₁} ⊕ δ_{x₂}` can satisfy `∑ w² ≥ 3648`. Proved via our 12-frequency bent dual
   `4(a₁ + a₂) ≤ 3 Δ + 2 R₁` (valid for ALL real `K, Δ ≥ 0`!) followed by reduction to
   `e9_single_flip_even_lattice` at the unique surviving boundary `a₁ = 0` or `a₂ = 0`.

3. **`e9_triple_flip_flat_even_lattice`**: For every bent `B` (`W B 0 = 8`) and every
   affine 2-flat `F₄ = {x₀, p₁, p₂, p₃} ⊆ B⁻¹(0)` (`p₁ + p₂ + p₃ = x₀`), no even-integer
   `w ∈ 𝒫_3(8, 8)` sign-compatible with `B ⊕ 1_{p₁, p₂, p₃}` can satisfy `∑ w² ≥ 3648`.
   Proved via our 28-frequency bent-flat dual (`3 A + 5 b ≤ 24 + R_pos* + R_neg`), our 4-frequency
   average-over-`V₂` dual (`A - b + 24 ≤ R_pos* + R_neg`), our 12-frequency pair dual
   (`R_neg ≥ 2(a₂ + a₃) - 12`), reduction to `e9_double_flip_even_lattice` if any `aᵢ = 0`,
   and a 3-line mod-8 Walsh translation-invariance contradiction at the unique surviving
   even-lattice boundary `(a₁, a₂, a₃, b, R_neg, R_pos*) = (2, 2, 4, 6, 0, 30)`.
-/

open Finset BigOperators

namespace E9Elimination

/-! ### Shared Piecewise-Quadratic Deficit Lemma for Even-Lattice Bounds -/

/-- Exact piecewise-quadratic bound in terms of total deficit `R = ∑_{z ∈ E} (8 - a z) ∈ ℕ`:
    `∑_{z ∈ E} (a z)² ≤ 64 * |E| - 8 * R - (R % 8) * (8 - R % 8)`. -/
lemma sum_sq_le_of_deficit_nat {α : Type*} [DecidableEq α] (E : Finset α)
    (a : α → ℝ) (ha : ∀ z ∈ E, 0 ≤ a z ∧ a z ≤ 8) (R : ℕ)
    (hsum : ∑ z ∈ E, (8 - a z) = (R : ℝ)) (hR : R ≤ 8 * E.card) :
    ∑ z ∈ E, (a z) ^ 2 ≤
      64 * (E.card : ℝ) - 8 * (R : ℝ) -
        ((R % 8 : ℕ) : ℝ) * (8 - ((R % 8 : ℕ) : ℝ)) := by
  have hS : ∑ z ∈ E, a z = 8 * (E.card : ℝ) - (R : ℝ) := by
    have h1 := hsum
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h1
    linarith
  set q := R / 8
  set r := R % 8
  have hqr : 8 * q + r = R := Nat.div_add_mod R 8
  have hr_lt : r < 8 := Nat.mod_lt R (by decide)
  by_cases hr0 : r = 0
  · have hq_le : q ≤ E.card := by omega
    have hsum_eq : ∑ z ∈ E, a z = ((E.card - q : ℕ) : ℝ) * 8 + 0 := by
      rw [Nat.cast_sub hq_le, hS]
      have hqrR : (R : ℝ) = 8 * (q : ℝ) := by exact_mod_cast (by omega : R = 8 * q)
      linarith
    have hpw := sum_sq_le_piecewise E 8 (by norm_num) (E.card - q) 0 (by norm_num) (by norm_num)
      a ha hsum_eq
    rw [Nat.cast_sub hq_le] at hpw
    have hqrR : (R : ℝ) = 8 * (q : ℝ) := by exact_mod_cast (by omega : R = 8 * q)
    rw [hr0]; push_cast; linarith
  · have hq1_le : q + 1 ≤ E.card := by omega
    set θ : ℝ := 8 - (r : ℝ)
    have hθ0 : 0 ≤ θ := by
      have : (r : ℝ) ≤ 8 := by exact_mod_cast (by omega : r ≤ 8)
      linarith
    have hθ8 : θ ≤ 8 := by
      have : (0 : ℝ) ≤ (r : ℝ) := by positivity
      linarith
    have hsum_eq : ∑ z ∈ E, a z = ((E.card - q - 1 : ℕ) : ℝ) * 8 + θ := by
      have hsub : ((E.card - q - 1 : ℕ) : ℝ) = (E.card : ℝ) - (q : ℝ) - 1 := by
        have h1 : E.card - q - 1 = E.card - (q + 1) := by omega
        rw [h1, Nat.cast_sub hq1_le]; push_cast; ring
      rw [hsub, hS]
      have hqrR : (R : ℝ) = 8 * (q : ℝ) + (r : ℝ) := by exact_mod_cast hqr.symm
      simp only [θ]; linarith
    have hpw := sum_sq_le_piecewise E 8 (by norm_num) (E.card - q - 1) θ hθ0 hθ8 a ha hsum_eq
    have hsub : ((E.card - q - 1 : ℕ) : ℝ) = (E.card : ℝ) - (q : ℝ) - 1 := by
      have h1 : E.card - q - 1 = E.card - (q + 1) := by omega
      rw [h1, Nat.cast_sub hq1_le]; push_cast; ring
    rw [hsub] at hpw
    have hqrR : (R : ℝ) = 8 * (q : ℝ) + (r : ℝ) := by exact_mod_cast hqr.symm
    simp only [θ] at hpw
    nlinarith

/-- Helper: extract an even `ℕ` representation of a sum of bounded even real numbers. -/
lemma exists_even_nat_sum {α : Type*} (E : Finset α) (f : α → ℝ)
    (hf : ∀ z ∈ E, ∃ k : ℕ, f z = 2 * (k : ℝ)) :
    ∃ K : ℕ, ∑ z ∈ E, f z = 2 * (K : ℝ) := by
  classical
  induction E using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert x s hx ih =>
    rcases hf x (Finset.mem_insert_self x s) with ⟨kx, hkx⟩
    rcases ih (fun z hz => hf z (Finset.mem_insert_of_mem hz)) with ⟨Ks, hKs⟩
    refine ⟨kx + Ks, ?_⟩
    rw [Finset.sum_insert hx, hkx, hKs]; push_cast; ring

/-- Helper: if `|w z| ≤ 8` and `w z = 2 * k`, then `|w z| ∈ {0, 2, 4, 6, 8}` as `2 * m` (`m ≤ 4`). -/
lemma even_nat_le_four_of_abs_le_eight {x : ℝ} (hbd : |x| ≤ 8) (hev : ∃ k : ℤ, x = 2 * (k : ℝ)) :
    ∃ m : ℕ, m ≤ 4 ∧ |x| = 2 * (m : ℝ) := by
  rcases hev with ⟨k, hk⟩
  have ha : |(k : ℝ)| = (k.natAbs : ℝ) := by
    rcases Int.natAbs_eq k with h | h
    · conv_lhs => rw [h, Int.cast_natCast]
      exact abs_of_nonneg (Nat.cast_nonneg k.natAbs)
    · conv_lhs => rw [h, Int.cast_neg, Int.cast_natCast]
      rw [abs_neg]
      exact abs_of_nonneg (Nat.cast_nonneg k.natAbs)
  refine ⟨k.natAbs, ?_, ?_⟩
  · have h1 : (2 : ℝ) * (k.natAbs : ℝ) ≤ 8 := by
      rw [hk, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), ha] at hbd
      exact hbd
    have h2 : (k.natAbs : ℝ) ≤ 4 := by linarith
    exact_mod_cast h2
  · rw [hk, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), ha]

/-- Helper: if `∑_{z ∈ E} r z = 2 * M` (`r z = 2 * m_z ≤ 8`) and `∑ r(8 - r) ≤ 12` with `M % 4 = 3`,
    then there exists a UNIQUE point `y ∈ E` with `r y = 6`, and `r z ∈ {0, 8}` for all `z ≠ y`! -/
lemma unique_six_of_deficit_mod8_six {α : Type*} [DecidableEq α] (E : Finset α)
    (r : α → ℕ) (hr_ev : ∀ z ∈ E, ∃ m : ℕ, m ≤ 4 ∧ r z = 2 * m)
    (hsum_mod : (∑ z ∈ E, r z) % 8 = 6)
    (hpen : ∑ z ∈ E, r z * (8 - r z) ≤ 12) :
    ∃ y ∈ E, r y = 6 ∧ ∀ z ∈ E, z ≠ y → r z = 0 ∨ r z = 8 := by
  let I : Finset α := E.filter (fun z => r z ≠ 0 ∧ r z ≠ 8)
  have hI_pen : ∀ z ∈ I, 12 ≤ r z * (8 - r z) := fun z hz => by
    have hzE : z ∈ E := (Finset.mem_filter.mp hz).1
    have hne := (Finset.mem_filter.mp hz).2
    rcases hr_ev z hzE with ⟨m, hm, hr⟩
    have : m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rw [hr]
    rcases this with rfl | rfl | rfl <;> norm_num
  have hI_card_le1 : I.card ≤ 1 := by
    by_contra hgt
    have h2 : 2 ≤ I.card := by omega
    have hsum_I : ∑ z ∈ I, r z * (8 - r z) ≤ ∑ z ∈ E, r z * (8 - r z) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ E) (fun _ _ _ => Nat.zero_le _)
    have hlb : 12 * I.card ≤ ∑ z ∈ I, r z * (8 - r z) := by
      calc 12 * I.card = ∑ _z ∈ I, 12 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ z ∈ I, r z * (8 - r z) := Finset.sum_le_sum hI_pen
    omega
  have hI_nonempty : I.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h8dvd : ∀ z ∈ E, 8 ∣ r z := fun z hz => by
      have hnot : z ∉ I := by rw [hemp]; exact Finset.notMem_empty z
      simp only [I, Finset.mem_filter, hz, true_and, not_and_or, not_not] at hnot
      rcases hnot with h0 | h8
      · simp [h0]
      · simp [h8]
    have hdvd : 8 ∣ ∑ z ∈ E, r z := Finset.dvd_sum h8dvd
    omega
  have hI_card1 : I.card = 1 := le_antisymm hI_card_le1 (Finset.card_pos.mpr hI_nonempty)
  rcases Finset.card_eq_one.mp hI_card1 with ⟨y, hy_eq⟩
  have hyI : y ∈ I := by rw [hy_eq]; simp
  have hyE : y ∈ E := (Finset.mem_filter.mp hyI).1
  have hrest : ∀ z ∈ E, z ≠ y → r z = 0 ∨ r z = 8 := by
    intro z hz hne
    have hnot : z ∉ I := by rw [hy_eq]; simp [hne]
    simp only [I, Finset.mem_filter, hz, true_and, not_and_or, not_not] at hnot
    exact hnot
  have h8rest : 8 ∣ ∑ z ∈ E.erase y, r z := by
    refine Finset.dvd_sum fun z hz => ?_
    rcases hrest z (Finset.mem_of_mem_erase hz) (Finset.ne_of_mem_erase hz) with h0 | h8
    · simp [h0]
    · simp [h8]
  have hsum_split : ∑ z ∈ E, r z = r y + ∑ z ∈ E.erase y, r z :=
    (Finset.add_sum_erase E r hyE).symm
  rcases hr_ev y hyE with ⟨my, hmy, hry⟩
  have hry6 : r y = 6 := by
    rcases h8rest with ⟨t, ht⟩
    omega
  exact ⟨y, hyE, hry6, hrest⟩

/-! ### Part 1: Single-Flip Bent Even-Lattice Elimination (Crediting `@chatgpt-dot-review`, `iis:2611.00036`) -/

/-- Normalized single-flip bent even-lattice elimination (`W B 0 = 8`, `B x₀ = 0`).
    Explicitly formalizes `@chatgpt-dot-review`'s `iis:2611.00036` mod-8 congruence proof
    at the unique surviving boundary `(A_S = 6, R₁ = 0)`. -/
lemma e9_single_flip_even_lattice_norm
    (B : Vec 6 → ZMod 2) (hB : IsBent (m := 3) B) (hB0 : W B 0 = 8)
    (x₀ : Vec 6) (hx₀ : B x₀ = 0)
    (w : Vec 6 → ℝ) (hwP : InPolytope 3 8 8 w) (heven : IsEvenInt w)
    (hwS : HasSign (fun z => B z + if z = x₀ then 1 else 0) w) :
    448 < ∑ z : Vec 6, ((8 : ℝ) ^ 2 - (w z) ^ 2) := by
  classical
  let g : Vec 6 → ZMod 2 := fun z => B z + if z = x₀ then 1 else 0
  let E₁ : Finset (Vec 6) := Finset.univ.filter (fun z => B z = 1)
  let E₀ : Finset (Vec 6) := (Finset.univ.filter (fun z => B z = 0)).erase x₀
  have hE₁_card : E₁.card = 28 := by
    have hwt := W_zero_eq B
    rw [hB0] at hwt
    have hcard : (E₁.card : ℤ) = (wt B : ℤ) := rfl
    norm_num at hwt; omega
  have hE₀_card : E₀.card = 35 := by
    have h01 : (Finset.univ.filter (fun z : Vec 6 => B z = 0)).card + E₁.card = 64 := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Vec 6)))
        (p := fun z => B z = 0)
      have hne : Finset.univ.filter (fun z : Vec 6 => ¬B z = 0) = E₁ := by
        ext z; simp only [E₁, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases zmod2_cases (B z) with h1 | h1 <;> simp [h1]
      rw [hne, Finset.card_univ, card_vec] at h; norm_num at h; exact h
    have hx₀_mem : x₀ ∈ Finset.univ.filter (fun z : Vec 6 => B z = 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀⟩
    have hcard_er := Finset.card_erase_of_mem hx₀_mem
    change E₀.card = (Finset.univ.filter (fun z : Vec 6 => B z = 0)).card - 1 at hcard_er
    omega
  have hpart : ∀ f : Vec 6 → ℝ, ∑ z : Vec 6, f z = (∑ z ∈ E₀, f z) + f x₀ + (∑ z ∈ E₁, f z) := by
    intro f
    have h01 : ∑ z : Vec 6, f z =
        (∑ z ∈ Finset.univ.filter (fun z => B z = 0), f z) + (∑ z ∈ E₁, f z) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z => B z = 0) f]
      congr 2; ext z; simp only [E₁, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases zmod2_cases (B z) with h1 | h1 <;> simp [h1]
    have hx₀_mem : x₀ ∈ Finset.univ.filter (fun z : Vec 6 => B z = 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀⟩
    rw [h01, ← Finset.add_sum_erase _ f hx₀_mem]; ring
  let a : Vec 6 → ℝ := fun z => |w z|
  have ha_bd : ∀ z : Vec 6, 0 ≤ a z ∧ a z ≤ 8 := fun z => ⟨abs_nonneg _, hwP.1 z⟩
  have hw_E₀ : ∀ z ∈ E₀, w z = a z := fun z hz => by
    have hne : z ≠ x₀ := Finset.ne_of_mem_erase hz
    have hBz : B z = 0 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hz)).2
    have hs := abs_eq_sgnR_mul_of_hasSign hwS z
    simp only [hBz, if_neg hne, add_zero, sgnR_zero, one_mul] at hs; exact hs.symm
  have hw_x₀ : w x₀ = -a x₀ := by
    have hs := abs_eq_sgnR_mul_of_hasSign hwS x₀
    simp only [hx₀, ↓reduceIte, zero_add, sgnR_one] at hs; simp only [a]; linarith
  have hw_E₁ : ∀ z ∈ E₁, w z = -a z := fun z hz => by
    have hBz : B z = 1 := (Finset.mem_filter.mp hz).2
    have hne : z ≠ x₀ := fun h => by rw [h, hx₀] at hBz; exact (by decide : (0 : ZMod 2) ≠ 1) hBz
    have hs := abs_eq_sgnR_mul_of_hasSign hwS z
    simp only [hBz, if_neg hne, add_zero, sgnR_one] at hs; linarith
  let A₀ : ℝ := ∑ z ∈ E₀, a z
  let A₁ : ℝ := ∑ z ∈ E₁, a z
  let A_S : ℝ := a x₀
  let R₁ : ℝ := ∑ z ∈ E₁, (8 - a z)
  have hzero : A₀ = A₁ + A_S := by
    have h0 := hwP.2.1
    rw [hpart w, Finset.sum_congr rfl hw_E₀, hw_x₀, Finset.sum_congr rfl hw_E₁,
      Finset.sum_neg_distrib] at h0
    linarith
  have hR₁_eq : A₁ = 224 - R₁ := by
    simp only [R₁, A₁, Finset.sum_sub_distrib, Finset.sum_const, hE₁_card, nsmul_eq_mul]; norm_num
  -- Step 1: Bent single-flip dual `h z := 3/4 + (1/4)*sgnR (B z) - 2*δ_{x₀}` gives `4 * A_S - R₁ ≤ 28`!
  have hAS_bd : 4 * A_S - R₁ ≤ 28 := by
    let ind₀ : Vec 6 → ℝ := fun z => if z = x₀ then 1 else 0
    let h : Vec 6 → ℝ := fun z => (3 / 4 : ℝ) + (1 / 4 : ℝ) * sgnR (B z) - 2 * ind₀ z
    have hhw : ∑ z : Vec 6, h z * w z = (1 / 2 : ℝ) * A₁ + 2 * A_S := by
      rw [hpart (fun z => h z * w z)]
      have h1 : ∑ z ∈ E₀, h z * w z = A₀ := Finset.sum_congr rfl fun z hz => by
        have hne : z ≠ x₀ := Finset.ne_of_mem_erase hz
        have hBz : B z = 0 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hz)).2
        rw [hw_E₀ z hz]; simp only [h, ind₀, if_neg hne, hBz, sgnR_zero]; ring
      have h2 : h x₀ * w x₀ = A_S := by
        rw [hw_x₀]; simp only [h, ind₀, ↓reduceIte, hx₀, sgnR_zero, A_S]; ring
      have h3 : ∑ z ∈ E₁, h z * w z = -(1 / 2 : ℝ) * A₁ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z hz => ?_
        have hBz : B z = 1 := (Finset.mem_filter.mp hz).2
        have hne : z ≠ x₀ := fun h => by rw [h, hx₀] at hBz; exact (by decide : (0 : ZMod 2) ≠ 1) hBz
        rw [hw_E₁ z hz]; simp only [h, ind₀, if_neg hne, hBz, sgnR_one]; ring
      rw [h1, h2, h3, hzero]; ring
    have hwalsh_h : ∀ ω : Vec 6, ω ≠ 0 →
        |walshR h ω| = 2 - (1 / 4 : ℝ) * (W B ω : ℝ) * sgnR (dotProduct ω x₀) := by
      intro ω hω
      have hWB8 : |W B ω| = 8 := by simpa using hB ω
      have hWsq : ((W B ω : ℝ) / 8) ^ 2 = 1 := by
        have : (W B ω : ℝ) ^ 2 = 64 := by
          have h1 : (W B ω) ^ 2 = 64 := by rw [← sq_abs, hWB8]; norm_num
          exact_mod_cast h1
        nlinarith
      have hwh : walshR h ω = (1 / 4 : ℝ) * (W B ω : ℝ) - 2 * sgnR (dotProduct ω x₀) := by
        have hind : walshR ind₀ ω = sgnR (dotProduct ω x₀) := by
          simp [walshR, ind₀]
        rw [show h = fun z => ((3 / 4 : ℝ) + (1 / 4 : ℝ) * sgnR (B z)) - 2 * ind₀ z from rfl,
          walshR_sub, walshR_add, walshR_const, if_neg hω, zero_add, walshR_smul, walshR_sgn,
          walshR_smul, hind]
      rw [hwh]
      have hfac : (1 / 4 : ℝ) * (W B ω : ℝ) - 2 * sgnR (dotProduct ω x₀) =
          -sgnR (dotProduct ω x₀) * (2 - (1 / 4 : ℝ) * (W B ω : ℝ) * sgnR (dotProduct ω x₀)) := by
        have hsq := sgnR_mul_self (dotProduct ω x₀)
        linear_combination -((1 / 4 : ℝ) * (W B ω : ℝ)) * hsq
      have hnn : 0 ≤ 2 - (1 / 4 : ℝ) * (W B ω : ℝ) * sgnR (dotProduct ω x₀) := by
        have habs : |(1 / 4 : ℝ) * (W B ω : ℝ) * sgnR (dotProduct ω x₀)| = 2 := by
          rw [abs_mul, abs_mul, abs_sgnR, mul_one, abs_of_nonneg (by norm_num)]
          have hR : |(W B ω : ℝ)| = 8 := by exact_mod_cast hWB8
          rw [hR]; norm_num
        linarith [(abs_le.mp (le_of_eq habs)).2]
      rw [hfac, abs_mul, abs_neg, abs_sgnR, one_mul, abs_of_nonneg hnn]
    have hsum_habs : ∑ ω ∈ Finset.univ.erase (0 : Vec 6), |walshR h ω| = 112 := by
      rw [Finset.sum_congr rfl fun ω hω => hwalsh_h ω (Finset.ne_of_mem_erase hω)]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, card_vec, nsmul_eq_mul]
      have hsum_all : ∑ ω : Vec 6, (W B ω : ℝ) * sgnR (dotProduct ω x₀) = 64 := by
        have hinv := walshR_walshR (fun z => sgnR (B z)) x₀
        have hfun : walshR (fun z => sgnR (B z)) = fun ω => (W B ω : ℝ) := funext (walshR_sgn B)
        rw [hfun] at hinv
        have hcomm : ∑ ω : Vec 6, (W B ω : ℝ) * sgnR (dotProduct ω x₀) =
            walshR (fun ω => (W B ω : ℝ)) x₀ :=
          Finset.sum_congr rfl fun ω _ => by rw [dotProduct_comm_vec]
        rw [hcomm, hinv, hx₀, sgnR_zero]; norm_num
      have hsp := Finset.add_sum_erase Finset.univ
        (fun ω : Vec 6 => (W B ω : ℝ) * sgnR (dotProduct ω x₀)) (Finset.mem_univ 0)
      have h0 : (W B 0 : ℝ) * sgnR (dotProduct 0 x₀) = 8 := by
        rw [hB0, zero_dotProduct, sgnR_zero]; norm_num
      have hsum_er : ∑ ω ∈ Finset.univ.erase (0 : Vec 6), (W B ω : ℝ) * sgnR (dotProduct ω x₀) = 56 := by
        linarith
      have hmul : ∑ ω ∈ Finset.univ.erase (0 : Vec 6),
          (1 / 4 : ℝ) * (W B ω : ℝ) * sgnR (dotProduct ω x₀) = 14 := by
        have : ∑ ω ∈ Finset.univ.erase (0 : Vec 6), (1 / 4 : ℝ) * (W B ω : ℝ) * sgnR (dotProduct ω x₀) =
            (1 / 4 : ℝ) * ∑ ω ∈ Finset.univ.erase (0 : Vec 6), (W B ω : ℝ) * sgnR (dotProduct ω x₀) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        rw [this, hsum_er]; norm_num
      rw [hmul]; norm_num
    have hpl := sum_walshR_mul h w
    have h0w : ∑ ω : Vec 6, walshR h ω * walshR w ω =
        ∑ ω ∈ Finset.univ.erase 0, walshR h ω * walshR w ω := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), walshR_zero w, hwP.2.1, mul_zero, zero_add]
    have hle : ∑ ω ∈ Finset.univ.erase (0 : Vec 6), walshR h ω * walshR w ω ≤ 72 * 112 := by
      rw [← hsum_habs, Finset.mul_sum]
      refine Finset.sum_le_sum fun ω hω => ?_
      have hspec : |walshR w ω| ≤ 72 := by
        have := hwP.2.2 ω (Finset.ne_of_mem_erase hω); norm_num at this; exact this
      calc walshR h ω * walshR w ω ≤ |walshR h ω * walshR w ω| := le_abs_self _
        _ = |walshR h ω| * |walshR w ω| := abs_mul _ _
        _ ≤ |walshR h ω| * 72 := mul_le_mul_of_nonneg_left hspec (abs_nonneg _)
        _ = 72 * |walshR h ω| := mul_comm _ _
    have h64 : (2 : ℝ) ^ 6 * ∑ z : Vec 6, h z * w z ≤ 72 * 112 := by linarith
    rw [hhw, hR₁_eq] at h64; norm_num at h64; linarith
  -- Step 2: Even-integer representations `A_S = 2 * mS` (`mS ≤ 4`), `R₁ = 2 * mR₁`!
  rcases even_nat_le_four_of_abs_le_eight (hwP.1 x₀) (heven x₀) with ⟨mS, hmS, hAS_nat⟩
  have hR₁_ev : ∃ mR₁ : ℕ, R₁ = 2 * (mR₁ : ℝ) := by
    apply exists_even_nat_sum E₁ (fun z => 8 - a z)
    intro z _
    rcases even_nat_le_four_of_abs_le_eight (hwP.1 z) (heven z) with ⟨m, hm, haz⟩
    exact ⟨4 - m, by simp only [a]; rw [Nat.cast_sub hm, haz]; push_cast; ring⟩
  rcases hR₁_ev with ⟨mR₁, hmR₁⟩
  -- Rewrite goal as `∑ w² < 3648`!
  suffices hsq_lt : ∑ z : Vec 6, (w z) ^ 2 < 3648 by
    have h64 : ∑ _z : Vec 6, (8 : ℝ) ^ 2 = 4096 := by
      rw [Finset.sum_const, Finset.card_univ, card_vec]; norm_num
    rw [Finset.sum_sub_distrib, h64]; linarith
  have hsq_part : ∑ z : Vec 6, (w z) ^ 2 = (∑ z ∈ E₀, (a z) ^ 2) + A_S ^ 2 + (∑ z ∈ E₁, (a z) ^ 2) := by
    rw [hpart (fun z => (w z) ^ 2)]
    have h1 : ∀ z, (w z) ^ 2 = (a z) ^ 2 := fun z => (sq_abs (w z)).symm
    simp_rw [h1]; rfl
  have hE₁_lin : ∑ z ∈ E₁, (a z) ^ 2 ≤ 1792 - 8 * R₁ := by
    have h1 : ∑ z ∈ E₁, (a z) ^ 2 ≤ 8 * A₁ := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun z _ => by nlinarith [(ha_bd z).1, (ha_bd z).2]
    linarith [hR₁_eq]
  have hE₀_lin : ∑ z ∈ E₀, (a z) ^ 2 ≤ 8 * A₀ := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun z _ => by nlinarith [(ha_bd z).1, (ha_bd z).2]
  have hAS_int : 4 * mS ≤ 14 + mR₁ := by
    have : 4 * (2 * (mS : ℝ)) - 2 * (mR₁ : ℝ) ≤ 28 := by linarith [hAS_bd, hAS_nat, hmR₁]
    have : (4 * mS : ℝ) ≤ (14 + mR₁ : ℝ) := by linarith
    exact_mod_cast this
  -- Case split on `mR₁`: `mR₁ ≥ 3`, `mR₁ = 2`, `mR₁ = 1`, `mR₁ = 0`!
  by_cases hmR₁_ge3 : 3 ≤ mR₁
  · -- `R₁ ≥ 6`: linear bounds on BOTH `E₀` and `E₁` already give `∑ w² ≤ 3616 < 3648`!
    have hR₁_ge6 : (6 : ℝ) ≤ R₁ := by
      have : (3 : ℝ) ≤ (mR₁ : ℝ) := by exact_mod_cast hmR₁_ge3
      linarith
    have hAS_le8 : A_S ≤ 8 := (ha_bd x₀).2
    have hAS_nn : 0 ≤ A_S := (ha_bd x₀).1
    nlinarith [hsq_part, hE₀_lin, hE₁_lin, hzero, hR₁_eq]
  · have hmR₁_cases : mR₁ = 0 ∨ mR₁ = 1 ∨ mR₁ = 2 := by omega
    rcases hmR₁_cases with rfl | rfl | rfl
    · -- `R₁ = 0`: `4 * mS ≤ 14 ⟹ mS ≤ 3`!
      have hR₁_zero : R₁ = 0 := by simp [hmR₁]
      by_cases hmS3 : mS = 3
      · -- THE UNIQUE BOUNDARY `(A_S = 6, R₁ = 0)`: `@chatgpt-dot-review` mod-8 congruence!
        subst hmS3
        have hAS6 : A_S = 6 := by simp only [A_S, a, hAS_nat]; norm_num
        by_contra hge
        push Not at hge
        -- First: `R₁ = 0` forces `a z = 8` on ALL of `E₁`!
        have ha_E₁ : ∀ z ∈ E₁, a z = 8 := by
          have hnn : ∀ z ∈ E₁, 0 ≤ 8 - a z := fun z _ => by linarith [(ha_bd z).2]
          intro z hz
          have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hR₁_zero z hz
          linarith
        -- On `E₀`: `A₀ = 230` and `∑_{E₀} a² ≥ 1820`, so `∑_{E₀} a(8 - a) ≤ 20`!
        have hA₀_230 : A₀ = 230 := by linarith [hzero, hR₁_eq, hR₁_zero, hAS6]
        have hE₀_sq_ge : 1820 ≤ ∑ z ∈ E₀, (a z) ^ 2 := by
          have hASsq : A_S ^ 2 = 36 := by rw [hAS6]; norm_num
          linarith [hsq_part, hE₁_lin, hR₁_zero, hASsq]
        -- Extract `aNat : Vec 6 → ℕ` with `a z = (aNat z : ℝ)` on `E₀`!
        choose mNat hmNat_le hmNat_eq using fun z => even_nat_le_four_of_abs_le_eight (hwP.1 z) (heven z)
        let rNat : Vec 6 → ℕ := fun z => 8 - 2 * mNat z
        have hr_ev : ∀ z ∈ E₀, ∃ m : ℕ, m ≤ 4 ∧ rNat z = 2 * m := fun z _ =>
          ⟨4 - mNat z, by omega, by simp only [rNat]; omega⟩
        have hr_real : ∀ z : Vec 6, (rNat z : ℝ) = 8 - a z := fun z => by
          have h1 : 2 * mNat z ≤ 8 := by have := hmNat_le z; omega
          simp only [rNat, Nat.cast_sub h1, a, hmNat_eq z]; push_cast; ring
        have hsum_rR : ∑ z ∈ E₀, (rNat z : ℝ) = 50 := by
          simp_rw [hr_real, Finset.sum_sub_distrib, Finset.sum_const, hE₀_card, nsmul_eq_mul]
          change 35 * 8 - A₀ = 50; linarith
        have hsum_rN : ∑ z ∈ E₀, rNat z = 50 := by exact_mod_cast hsum_rR
        have hpen_R : ∑ z ∈ E₀, ((rNat z * (8 - rNat z) : ℕ) : ℝ) ≤ 20 := by
          have hpt : ∀ z ∈ E₀, ((rNat z * (8 - rNat z) : ℕ) : ℝ) = 8 * a z - (a z) ^ 2 := fun z _ => by
            have hle : rNat z ≤ 8 := by simp [rNat]
            rw [Nat.cast_mul, Nat.cast_sub hle, hr_real z]; push_cast; ring
          rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
          change 8 * A₀ - ∑ z ∈ E₀, (a z) ^ 2 ≤ 20; linarith
        have hpen_N : ∑ z ∈ E₀, rNat z * (8 - rNat z) ≤ 20 := by exact_mod_cast hpen_R
        -- Actually `rNat z * (8 - rNat z)` is 0, 12, or 16; since `∑ rNat = 50 ≡ 2 (mod 8)`,
        -- use `aNat z = 2 * mNat z` whose sum is `230 ≡ 6 (mod 8)`!
        let aNat : Vec 6 → ℕ := fun z => 2 * mNat z
        have haN_ev : ∀ z ∈ E₀, ∃ m : ℕ, m ≤ 4 ∧ aNat z = 2 * m := fun z _ => ⟨mNat z, hmNat_le z, rfl⟩
        have haN_sumR : ∑ z ∈ E₀, (aNat z : ℝ) = 230 := by
          have hpt : ∀ z ∈ E₀, (aNat z : ℝ) = a z := fun z _ => by simp [aNat, a, hmNat_eq z]
          rw [Finset.sum_congr rfl hpt]; exact hA₀_230
        have haN_sum : ∑ z ∈ E₀, aNat z = 230 := by exact_mod_cast haN_sumR
        have haN_pen : ∑ z ∈ E₀, aNat z * (8 - aNat z) ≤ 20 := by
          have heq : ∀ z ∈ E₀, aNat z * (8 - aNat z) = rNat z * (8 - rNat z) := fun z _ => by
            have := hmNat_le z; simp only [aNat, rNat]
            interval_cases (mNat z) <;> rfl
          rw [Finset.sum_congr rfl heq]; exact hpen_N
        -- Since `aNat` has `aNat*(8 - aNat) ∈ {0, 12, 16}` and `∑ aNat = 230 ≡ 6 (mod 8)`:
        -- if `∑ aNat*(8 - aNat) ≤ 20`, at most ONE `y ∈ E₀` has `aNat y ∉ {0, 8}` (since `12+12 = 24 > 20`),
        -- so `aNat y = 6` (`rNat y = 2`) and `aNat z ∈ {0, 8}` for all other `z ∈ E₀`!
        let I₀ : Finset (Vec 6) := E₀.filter (fun z => aNat z ≠ 0 ∧ aNat z ≠ 8)
        have hI₀_card_le1 : I₀.card ≤ 1 := by
          by_contra hgt
          have h2 : 2 ≤ I₀.card := by omega
          have hlb : 12 * I₀.card ≤ ∑ z ∈ I₀, aNat z * (8 - aNat z) := by
            calc 12 * I₀.card = ∑ _z ∈ I₀, 12 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
              _ ≤ ∑ z ∈ I₀, aNat z * (8 - aNat z) := Finset.sum_le_sum fun z hz => by
                  have hne := (Finset.mem_filter.mp hz).2
                  have hm := hmNat_le z
                  simp only [aNat] at hne ⊢
                  have : mNat z = 1 ∨ mNat z = 2 ∨ mNat z = 3 := by omega
                  rcases this with h | h | h <;> simp [h]
          have hle := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset (fun z => aNat z ≠ 0 ∧ aNat z ≠ 8) E₀)
            (fun _ _ _ => Nat.zero_le _) (f := fun z => aNat z * (8 - aNat z))
          change ∑ z ∈ I₀, aNat z * (8 - aNat z) ≤ ∑ z ∈ E₀, aNat z * (8 - aNat z) at hle
          omega
        have hI₀_ne : I₀.Nonempty := by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have h8 : 8 ∣ ∑ z ∈ E₀, aNat z := Finset.dvd_sum fun z hz => by
            have hnot : z ∉ I₀ := by rw [hemp]; exact Finset.notMem_empty z
            simp only [I₀, Finset.mem_filter, hz, true_and, not_and_or, not_not] at hnot
            rcases hnot with h0 | h8
            · simp [h0]
            · simp [h8]
          omega
        rcases Finset.card_eq_one.mp (le_antisymm hI₀_card_le1 (Finset.card_pos.mpr hI₀_ne)) with ⟨y, hy_eq⟩
        have hyE₀ : y ∈ E₀ := (Finset.mem_filter.mp (by rw [hy_eq]; simp : y ∈ I₀)).1
        have hy_ne_x₀ : y ≠ x₀ := Finset.ne_of_mem_erase hyE₀
        have hBy : B y = 0 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hyE₀)).2
        have hrest_a : ∀ z ∈ E₀, z ≠ y → aNat z = 0 ∨ aNat z = 8 := fun z hz hne => by
          have hnot : z ∉ I₀ := by rw [hy_eq]; simp [hne]
          simp only [I₀, Finset.mem_filter, hz, true_and, not_and_or, not_not] at hnot; exact hnot
        have hay6 : aNat y = 6 := by
          have h8rest : 8 ∣ ∑ z ∈ E₀.erase y, aNat z := Finset.dvd_sum fun z hz => by
            rcases hrest_a z (Finset.mem_of_mem_erase hz) (Finset.ne_of_mem_erase hz) with h0 | h8
            · simp [h0]
            · simp [h8]
          have hsp := (Finset.add_sum_erase E₀ aNat hyE₀).symm
          rcases h8rest with ⟨t, ht⟩
          have hm := hmNat_le y
          have hy_ev : aNat y = 2 * mNat y := rfl
          omega
        -- Define integer error `e : Vec 6 → ℤ` with `(e z : ℝ) = 8 * sgnR (B z) - w z`!
        let e : Vec 6 → ℤ := fun z =>
          if z = x₀ then 14 else if z = y then 2 else if z ∈ E₀ then 8 - (aNat z : ℤ) else 0
        have he_real : ∀ z : Vec 6, (e z : ℝ) = 8 * sgnR (B z) - w z := by
          intro z
          by_cases hzx : z = x₀
          · subst z; simp only [e, ↓reduceIte, hx₀, sgnR_zero, hw_x₀]; rw [show a x₀ = 6 from hAS6]; norm_num
          · by_cases hzy : z = y
            · subst z
              have hwy : w y = 6 := by rw [hw_E₀ y hyE₀]; simp only [a, hmNat_eq y]; exact_mod_cast hay6
              simp only [e, if_neg hzx, ↓reduceIte, hBy, sgnR_zero, hwy]; norm_num
            · by_cases hzE₀ : z ∈ E₀
              · have hBz : B z = 0 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hzE₀)).2
                have hwz : w z = (aNat z : ℝ) := by rw [hw_E₀ z hzE₀]; simp [aNat, a, hmNat_eq z]
                simp only [e, if_neg hzx, if_neg hzy, if_pos hzE₀, hBz, sgnR_zero, hwz]; push_cast; ring
              · have hzE₁ : z ∈ E₁ := by
                  simp only [E₁, Finset.mem_filter, Finset.mem_univ, true_and]
                  rcases zmod2_cases (B z) with h0 | h1
                  · exfalso; apply hzE₀
                    exact Finset.mem_erase.mpr ⟨hzx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
                  · exact h1
                have hBz : B z = 1 := (Finset.mem_filter.mp hzE₁).2
                have hwz : w z = -8 := by rw [hw_E₁ z hzE₁, ha_E₁ z hzE₁]
                simp only [e, if_neg hzx, if_neg hzy, if_neg hzE₀, hBz, sgnR_one, hwz]; norm_num
        -- Exact Walsh-domain sum over `T_neg := {ω : sgn (ω · x₀) * W B ω = -8}`!
        let T_neg : Finset (Vec 6) := Finset.univ.filter (fun ω => sgn (dotProduct ω x₀) * W B ω = -8)
        have h0_not_T_neg : (0 : Vec 6) ∉ T_neg := by simp [T_neg, hB0, sgn_zero]
        -- Mod-8 congruence: `sgn (ω · x₀) * walsh e ω ≡ 14 + 2 * sgn (ω · (x₀ + y)) [MOD 8]`!
        have he_mod8 : ∀ ω : Vec 6,
            (8 : ℤ) ∣ (sgn (dotProduct ω x₀) * walsh e ω - (14 + 2 * sgn (dotProduct ω (x₀ + y)))) := by
          intro ω
          have hrew : sgn (dotProduct ω x₀) * walsh e ω =
              ∑ z : Vec 6, e z * sgn (dotProduct ω (z + x₀)) := by
            simp only [walsh, Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ => by rw [dotProduct_add, sgn_add]; ring
          rw [hrew]
          let f8 : Vec 6 → ℤ := fun z =>
            if z = x₀ then 0 else if z = y then 0 else e z * sgn (dotProduct ω (z + x₀))
          have hsplit : ∑ z : Vec 6, e z * sgn (dotProduct ω (z + x₀)) =
              14 + 2 * sgn (dotProduct ω (x₀ + y)) + ∑ z : Vec 6, f8 z := by
            have hpt : ∀ z : Vec 6, e z * sgn (dotProduct ω (z + x₀)) =
                (if z = x₀ then 14 else 0) +
                (if z = y then 2 * sgn (dotProduct ω (x₀ + y)) else 0) + f8 z := fun z => by
              by_cases hzx : z = x₀
              · subst z; simp [e, f8, vec_add_self, sgn_zero, hy_ne_x₀.symm]
              · by_cases hzy : z = y
                · subst z; simp [e, f8, hzx, add_comm y x₀]
                · simp [f8, hzx, hzy]
            simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [hsplit]
          have hsub : 14 + 2 * sgn (dotProduct ω (x₀ + y)) + (∑ z : Vec 6, f8 z) -
              (14 + 2 * sgn (dotProduct ω (x₀ + y))) = ∑ z : Vec 6, f8 z := by ring
          rw [hsub]
          refine Finset.dvd_sum fun z _ => ?_
          by_cases hzx : z = x₀
          · simp [f8, hzx]
          · by_cases hzy : z = y
            · simp [f8, hzy]
            · simp only [f8, e, if_neg hzx, if_neg hzy]
              by_cases hzE₀ : z ∈ E₀
              · rw [if_pos hzE₀]
                rcases hrest_a z hzE₀ hzy with h0 | h8
                · simp [h0]
                · simp [h8]
              · simp [if_neg hzE₀]
        -- Pointwise upper bound on `T_neg`: `≤ 8` always, and `≤ 4` whenever `ω · (x₀ + y) = 1`!
        have he_ub : ∀ ω ∈ T_neg, sgn (dotProduct ω x₀) * walsh e ω ≤ 8 := by
          intro ω hω
          have hω0 : ω ≠ 0 := fun h => h0_not_T_neg (h ▸ hω)
          have hWB : sgn (dotProduct ω x₀) * W B ω = -8 := (Finset.mem_filter.mp hω).2
          have hwR : (walsh e ω : ℝ) = 8 * (W B ω : ℝ) - walshR w ω := by
            rw [← walshR_int]
            have : (fun z => (e z : ℝ)) = fun z => 8 * sgnR (B z) - w z := funext he_real
            rw [this, walshR_sub, walshR_smul, walshR_sgn]
          have hspec : |walshR w ω| ≤ 72 := by
            have := hwP.2.2 ω hω0; norm_num at this; exact this
          have hR : ((sgn (dotProduct ω x₀) * walsh e ω : ℤ) : ℝ) ≤ 8 := by
            push_cast; rw [hwR]
            have hWB_R : sgnR (dotProduct ω x₀) * (W B ω : ℝ) = -8 := by
              have hC : ((sgn (dotProduct ω x₀) * W B ω : ℤ) : ℝ) = (-8 : ℝ) := by exact_mod_cast hWB
              simpa [sgnR] using hC
            have habs : |sgnR (dotProduct ω x₀) * walshR w ω| ≤ 72 := by
              rw [abs_mul, abs_sgnR, one_mul]; exact hspec
            have hge := (abs_le.mp habs).1
            change sgnR (dotProduct ω x₀) * (8 * (W B ω : ℝ) - walshR w ω) ≤ 8
            linarith
          exact_mod_cast hR
        let T_neg1 : Finset (Vec 6) := T_neg.filter (fun ω => dotProduct ω (x₀ + y) = 1)
        have he_ub4 : ∀ ω ∈ T_neg1, sgn (dotProduct ω x₀) * walsh e ω ≤ 4 := by
          intro ω hω
          have hmem : ω ∈ T_neg := (Finset.mem_filter.mp hω).1
          have hdot1 : dotProduct ω (x₀ + y) = 1 := (Finset.mem_filter.mp hω).2
          have hle8 := he_ub ω hmem
          rcases he_mod8 ω with ⟨t, ht⟩
          rw [hdot1, sgn_one] at ht
          omega
        -- Exact cardinalities: `T_neg.card = 28` and `T_neg1.card = 16`!
        have hT_neg_card : T_neg.card = 28 := by
          have hsum_WB : ∑ ω : Vec 6, sgn (dotProduct ω x₀) * W B ω = 64 := by
            have hinv := walsh_walsh (fun z => sgn (B z)) x₀
            have hcomm : ∑ ω : Vec 6, sgn (dotProduct ω x₀) * W B ω =
                walsh (walsh (fun z => sgn (B z))) x₀ :=
              Finset.sum_congr rfl fun ω _ => by rw [dotProduct_comm_vec, mul_comm]; rfl
            rw [hcomm, hinv, hx₀, sgn_zero]; norm_num
          have hpt : ∀ ω : Vec 6, sgn (dotProduct ω x₀) * W B ω = if ω ∈ T_neg then -8 else 8 := fun ω => by
            have habs : |sgn (dotProduct ω x₀) * W B ω| = 8 := by
              rw [abs_mul, abs_sgn, one_mul]; simpa using hB ω
            rcases eq_or_eq_neg_of_abs_eq habs with hp | hn
            · rw [if_neg (by simp [T_neg, hp]), hp]
            · have hmem : ω ∈ T_neg := Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hn⟩
              rw [if_pos hmem, hn]
          simp_rw [hpt, Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul] at hsum_WB
          have hcomp : (Finset.univ.filter (fun ω : Vec 6 => ω ∉ T_neg)).card + T_neg.card = 64 := by
            have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Vec 6)))
              (p := fun ω => ω ∈ T_neg)
            simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_univ, card_vec] at this
            norm_num at this; omega
          omega
        have hT_neg1_card : T_neg1.card = 16 := by
          let H1 : Finset (Vec 6) := Finset.univ.filter (fun ω => dotProduct ω (x₀ + y) = 1)
          have hxy_ne : x₀ + y ≠ 0 := by
            intro h0
            have : x₀ = y := by
              have h1 := congrArg (· + y) h0
              simpa [add_assoc, vec_add_self] using h1
            exact hy_ne_x₀ this.symm
          have hH1_card : H1.card = 32 := by
            have hs := sum_sgn_dotProduct (x₀ + y)
            rw [if_neg hxy_ne] at hs
            have hpt : ∀ ω : Vec 6, sgn (dotProduct ω (x₀ + y)) = if ω ∈ H1 then -1 else 1 := fun ω => by
              rcases zmod2_cases (dotProduct ω (x₀ + y)) with h0 | h1
              · have hnot : ω ∉ H1 := fun hm => by
                  have h1 := (Finset.mem_filter.mp hm).2; rw [h0] at h1; exact (by decide : (0 : ZMod 2) ≠ 1) h1
                rw [h0, sgn_zero, if_neg hnot]
              · have hmem : ω ∈ H1 := Finset.mem_filter.mpr ⟨Finset.mem_univ ω, h1⟩
                rw [h1, sgn_one, if_pos hmem]
            simp_rw [hpt, Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
              Finset.sum_const, nsmul_eq_mul] at hs
            have hcomp : (Finset.univ.filter (fun ω : Vec 6 => ω ∉ H1)).card + H1.card = 64 := by
              have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Vec 6)))
                (p := fun ω => ω ∈ H1)
              simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_univ, card_vec] at this
              norm_num at this; omega
            omega
          have hsum_H1 : ∑ ω ∈ H1, sgn (dotProduct ω x₀) * W B ω = 0 := by
            have h2 : 2 * ∑ ω ∈ H1, sgn (dotProduct ω x₀) * W B ω =
                ∑ ω : Vec 6, (1 - sgn (dotProduct ω (x₀ + y))) * (sgn (dotProduct ω x₀) * W B ω) := by
              have hpt : ∀ ω : Vec 6,
                  (1 - sgn (dotProduct ω (x₀ + y))) * (sgn (dotProduct ω x₀) * W B ω) =
                    if ω ∈ H1 then 2 * (sgn (dotProduct ω x₀) * W B ω) else 0 := fun ω => by
                rcases zmod2_cases (dotProduct ω (x₀ + y)) with h0 | h1
                · have hnot : ω ∉ H1 := fun hm => by
                    have h1 := (Finset.mem_filter.mp hm).2; rw [h0] at h1; exact (by decide : (0 : ZMod 2) ≠ 1) h1
                  rw [if_neg hnot, h0, sgn_zero]; ring
                · have hmem : ω ∈ H1 := Finset.mem_filter.mpr ⟨Finset.mem_univ ω, h1⟩
                  rw [if_pos hmem, h1, sgn_one]; ring
              simp_rw [hpt, Finset.sum_ite, Finset.sum_const_zero, add_zero,
                Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]
            have hexp : ∑ ω : Vec 6, (1 - sgn (dotProduct ω (x₀ + y))) * (sgn (dotProduct ω x₀) * W B ω) =
                (∑ ω : Vec 6, W B ω * sgn (dotProduct x₀ ω)) -
                (∑ ω : Vec 6, W B ω * sgn (dotProduct y ω)) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun ω _ => ?_
              have hxy : sgn (dotProduct ω (x₀ + y)) * sgn (dotProduct ω x₀) = sgn (dotProduct y ω) := by
                rw [dotProduct_add, sgn_add, dotProduct_comm_vec y ω]
                have hsq := sgn_mul_self (dotProduct ω x₀)
                linear_combination sgn (dotProduct ω y) * hsq
              rw [dotProduct_comm_vec x₀ ω]
              linear_combination -W B ω * hxy
            rw [hexp] at h2
            change 2 * ∑ ω ∈ H1, sgn (dotProduct ω x₀) * W B ω =
              walsh (walsh (fun z => sgn (B z))) x₀ - walsh (walsh (fun z => sgn (B z))) y at h2
            rw [walsh_walsh, walsh_walsh, hx₀, hBy] at h2; omega
          have hT_neg1_eq : H1.filter (fun ω => ω ∈ T_neg) = T_neg1 := by
            ext ω; simp [T_neg1, H1, T_neg, and_comm]
          have hpt : ∀ ω ∈ H1, sgn (dotProduct ω x₀) * W B ω = if ω ∈ T_neg then -8 else 8 := fun ω _ => by
            have habs : |sgn (dotProduct ω x₀) * W B ω| = 8 := by
              rw [abs_mul, abs_sgn, one_mul]; simpa using hB ω
            rcases eq_or_eq_neg_of_abs_eq habs with hp | hn
            · rw [if_neg (by simp [T_neg, hp]), hp]
            · have hmem : ω ∈ T_neg := Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hn⟩
              rw [if_pos hmem, hn]
          rw [Finset.sum_congr rfl hpt, Finset.sum_ite, hT_neg1_eq, Finset.sum_const, Finset.sum_const,
            nsmul_eq_mul, nsmul_eq_mul] at hsum_H1
          have hcomp : T_neg1.card + (H1.filter (fun ω => ω ∉ T_neg)).card = 32 := by
            rw [← hT_neg1_eq, ← hH1_card]
            exact Finset.card_filter_add_card_filter_not (s := H1) (p := fun ω => ω ∈ T_neg)
          omega
        -- Upper bound: `∑_{ω ∈ T_neg} sgn(ω·x₀) * walsh e ω ≤ 12 * 8 + 16 * 4 = 160`!
        have hupper : ∑ ω ∈ T_neg, sgn (dotProduct ω x₀) * walsh e ω ≤ 160 := by
          rw [← Finset.sum_filter_add_sum_filter_not T_neg (fun ω => dotProduct ω (x₀ + y) = 1)]
          have h1 : ∑ ω ∈ T_neg1, sgn (dotProduct ω x₀) * walsh e ω ≤ 64 := by
            calc ∑ ω ∈ T_neg1, sgn (dotProduct ω x₀) * walsh e ω
                ≤ ∑ _ω ∈ T_neg1, (4 : ℤ) := Finset.sum_le_sum he_ub4
              _ = 64 := by rw [Finset.sum_const, hT_neg1_card, nsmul_eq_mul]; norm_num
          have h2 : ∑ ω ∈ T_neg.filter (fun ω => ¬dotProduct ω (x₀ + y) = 1),
              sgn (dotProduct ω x₀) * walsh e ω ≤ 96 := by
            have hc : (T_neg.filter (fun ω => ¬dotProduct ω (x₀ + y) = 1)).card = 12 := by
              have h := Finset.card_filter_add_card_filter_not (s := T_neg)
                (p := fun ω => dotProduct ω (x₀ + y) = 1)
              change T_neg1.card + (T_neg.filter (fun ω => ¬dotProduct ω (x₀ + y) = 1)).card = T_neg.card at h
              omega
            calc ∑ ω ∈ T_neg.filter (fun ω => ¬dotProduct ω (x₀ + y) = 1),
                  sgn (dotProduct ω x₀) * walsh e ω
                ≤ ∑ _ω ∈ T_neg.filter (fun ω => ¬dotProduct ω (x₀ + y) = 1), (8 : ℤ) :=
                    Finset.sum_le_sum fun ω hω => he_ub ω (Finset.mem_filter.mp hω).1
              _ = 96 := by rw [Finset.sum_const, hc, nsmul_eq_mul]; norm_num
          exact add_le_add h1 h2
        -- Exact Plancherel value: `∑_{ω ∈ T_neg} sgn(ω·x₀) * walsh e ω = 32 * 14 - 4 * 64 = 192`!
        have hexact : ∑ ω ∈ T_neg, sgn (dotProduct ω x₀) * walsh e ω = 192 := by
          have h16 : 16 * ∑ ω ∈ T_neg, sgn (dotProduct ω x₀) * walsh e ω =
              ∑ ω : Vec 6, (8 * sgn (dotProduct ω x₀) - W B ω) * walsh e ω := by
            have hpt : ∀ ω : Vec 6, (8 * sgn (dotProduct ω x₀) - W B ω) * walsh e ω =
                if ω ∈ T_neg then 16 * (sgn (dotProduct ω x₀) * walsh e ω) else 0 := fun ω => by
              have habs : |sgn (dotProduct ω x₀) * W B ω| = 8 := by
                rw [abs_mul, abs_sgn, one_mul]; simpa using hB ω
              have hsq := sgn_mul_self (dotProduct ω x₀)
              rcases eq_or_eq_neg_of_abs_eq habs with hp | hn
              · rw [if_neg (by simp [T_neg, hp])]
                have hWB : W B ω = 8 * sgn (dotProduct ω x₀) := by
                  linear_combination sgn (dotProduct ω x₀) * hp - W B ω * hsq
                rw [hWB]; ring
              · have hmem : ω ∈ T_neg := Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hn⟩
                rw [if_pos hmem]
                have hWB : W B ω = -8 * sgn (dotProduct ω x₀) := by
                  linear_combination sgn (dotProduct ω x₀) * hn - W B ω * hsq
                rw [hWB]; ring
            simp_rw [hpt, Finset.sum_ite, Finset.sum_const_zero, add_zero,
              Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]
          have hpart1 : ∑ ω : Vec 6, sgn (dotProduct ω x₀) * walsh e ω = 64 * 14 := by
            have hcomm : ∑ ω : Vec 6, sgn (dotProduct ω x₀) * walsh e ω = walsh (walsh e) x₀ :=
              Finset.sum_congr rfl fun ω _ => by rw [dotProduct_comm_vec, mul_comm]
            rw [hcomm, walsh_walsh]; simp [e]
          have hpart2 : ∑ ω : Vec 6, W B ω * walsh e ω = 64 * 64 := by
            have hpl := sum_walsh_mul (fun z => sgn (B z)) e
            change ∑ ω : Vec 6, W B ω * walsh e ω = (2 : ℤ) ^ 6 * ∑ z : Vec 6, sgn (B z) * e z at hpl
            rw [hpl]
            have hsum_seR : ((∑ z : Vec 6, sgn (B z) * e z : ℤ) : ℝ) = 64 := by
              push_cast
              have hpt : ∀ z : Vec 6, sgnR (B z) * (e z : ℝ) = 8 - sgnR (B z) * w z := fun z => by
                rw [he_real z]; have hsq := sgnR_mul_self (B z); linear_combination 8 * hsq
              change ∑ z : Vec 6, sgnR (B z) * (e z : ℝ) = 64
              simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_vec,
                nsmul_eq_mul]
              -- Wait: `∑ sgnR (B z) * w z`!
              have hsw : ∑ z : Vec 6, sgnR (B z) * w z = A₀ - A_S + A₁ := by
                rw [hpart (fun z => sgnR (B z) * w z)]
                have h1 : ∑ z ∈ E₀, sgnR (B z) * w z = A₀ := Finset.sum_congr rfl fun z hz => by
                  rw [hw_E₀ z hz, (Finset.mem_filter.mp (Finset.mem_of_mem_erase hz)).2, sgnR_zero, one_mul]
                have h2 : sgnR (B x₀) * w x₀ = -A_S := by rw [hx₀, sgnR_zero, one_mul, hw_x₀]
                have h3 : ∑ z ∈ E₁, sgnR (B z) * w z = A₁ := Finset.sum_congr rfl fun z hz => by
                  rw [hw_E₁ z hz, (Finset.mem_filter.mp hz).2, sgnR_one]; ring
                rw [h1, h2, h3]; ring
              rw [hsw]; norm_num; linarith [hA₀_230, hR₁_eq, hR₁_zero, hAS6]
            have hsum_se : ∑ z : Vec 6, sgn (B z) * e z = 64 := by exact_mod_cast hsum_seR
            rw [hsum_se]; norm_num
          have hsub : ∑ ω : Vec 6, (8 * sgn (dotProduct ω x₀) - W B ω) * walsh e ω =
              8 * (∑ ω : Vec 6, sgn (dotProduct ω x₀) * walsh e ω) - ∑ ω : Vec 6, W B ω * walsh e ω := by
            simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
          rw [hsub, hpart1, hpart2] at h16; omega
        omega
      · -- `R₁ = 0`, `mS ≤ 2` (`A_S ≤ 4`): `A₀ ≤ 228 = 28*8 + 4 ⟹ ∑_{E₀} a² ≤ 1808`, total `≤ 3616 < 3648`!
        have hmS2 : mS ≤ 2 := by omega
        have hAS_le4 : A_S ≤ 4 := by
          have : (mS : ℝ) ≤ 2 := by exact_mod_cast hmS2
          linarith [hAS_nat]
        have hA₀_le : A₀ ≤ 228 := by linarith [hzero, hR₁_eq, hR₁_zero]
        have hE₀_pw : ∑ z ∈ E₀, (a z) ^ 2 ≤ 1808 := by
          by_cases h224 : A₀ ≤ 224
          · linarith [hE₀_lin]
          · push Not at h224
            have hpw := sum_sq_le_piecewise E₀ 8 (by norm_num) 28 (A₀ - 224) (by linarith only [h224]) (by linarith only [hA₀_le])
              a (fun z _ => ha_bd z) (by push_cast; linarith only [])
            push_cast at hpw; nlinarith only [hpw, hA₀_le, h224]
        nlinarith only [hsq_part, hE₁_lin, hR₁_zero, (ha_bd x₀).1, hAS_le4, hE₀_pw]
    · -- `R₁ = 2`: `4 * mS ≤ 15 ⟹ mS ≤ 3` (`A_S ≤ 6`), `A₀ ≤ 228`, `∑_{E₀} ≤ 1808`, `∑_{E₁} ≤ 1776`, total `≤ 3620 < 3648`!
      have hR₁_2 : R₁ = 2 := by simp [hmR₁]
      have hmS3 : mS ≤ 3 := by omega
      have hAS_le6 : A_S ≤ 6 := by
        have : (mS : ℝ) ≤ 3 := by exact_mod_cast hmS3
        linarith [hAS_nat]
      have hA₀_le : A₀ ≤ 228 := by linarith only [hzero, hR₁_eq, hR₁_2, hAS_le6]
      have hE₀_pw : ∑ z ∈ E₀, (a z) ^ 2 ≤ 1808 := by
        by_cases h224 : A₀ ≤ 224
        · linarith only [hE₀_lin, h224]
        · push Not at h224
          have hpw := sum_sq_le_piecewise E₀ 8 (by norm_num) 28 (A₀ - 224) (by linarith only [h224]) (by linarith only [hA₀_le])
            a (fun z _ => ha_bd z) (by push_cast; linarith only [])
          push_cast at hpw; nlinarith only [hpw, hA₀_le, h224]
      nlinarith only [hsq_part, hE₁_lin, hR₁_2, (ha_bd x₀).1, hAS_le6, hE₀_pw]
    · -- `R₁ = 4`: `A_S ≤ 8`, `A₀ ≤ 228`, `∑_{E₀} ≤ 1808`, `∑_{E₁} ≤ 1760`, total `≤ 3632 < 3648`!
      have hR₁_4 : R₁ = 4 := by simp [hmR₁]; norm_num
      have hAS_le8 : A_S ≤ 8 := (ha_bd x₀).2
      have hA₀_le : A₀ ≤ 228 := by linarith only [hzero, hR₁_eq, hR₁_4, hAS_le8]
      have hE₀_pw : ∑ z ∈ E₀, (a z) ^ 2 ≤ 1808 := by
        by_cases h224 : A₀ ≤ 224
        · linarith only [hE₀_lin, h224]
        · push Not at h224
          have hpw := sum_sq_le_piecewise E₀ 8 (by norm_num) 28 (A₀ - 224) (by linarith only [h224]) (by linarith only [hA₀_le])
            a (fun z _ => ha_bd z) (by push_cast; linarith only [])
          push_cast at hpw; nlinarith only [hpw, hA₀_le, h224]
      nlinarith only [hsq_part, hE₁_lin, hR₁_4, (ha_bd x₀).1, hAS_le8, hE₀_pw]

/-- **Single-Flip Bent Even-Lattice Elimination** *(crediting `@chatgpt-dot-review`, `iis:2611.00036`)*:
    For EVERY 6-variable bent function `B : Vec 6 → ZMod 2`, EVERY point `x₀ : Vec 6`, and
    EVERY even-integer vector `w ∈ 𝒫_3(8, 8) ∩ (2ℤ)⁶⁴` sign-compatible with `B ⊕ δ_{x₀}`:
      `448 < ∑ z, (8² - (w z)²)`. -/
theorem e9_single_flip_even_lattice
    (B : Vec 6 → ZMod 2) (hB : IsBent (m := 3) B) (x₀ : Vec 6)
    (w : Vec 6 → ℝ) (hwP : InPolytope 3 8 8 w) (heven : IsEvenInt w)
    (hwS : HasSign (fun z => B z + if z = x₀ then 1 else 0) w) :
    448 < ∑ z : Vec 6, ((8 : ℝ) ^ 2 - (w z) ^ 2) := by
  have hWB0 : |W B 0| = 8 := by simpa using hB 0
  rcases eq_or_eq_neg_of_abs_eq hWB0 with hpos | hneg
  · rcases zmod2_cases (B x₀) with h0 | h1
    · exact e9_single_flip_even_lattice_norm B hB hpos x₀ h0 w hwP heven hwS
    · -- `B x₀ = 1` with `W B 0 = 8` gives `W g 0 = 10 ⟹ deficit ≥ 640 > 448`!
      let g : Vec 6 → ZMod 2 := fun z => B z + if z = x₀ then 1 else 0
      have hWg0 : W g 0 = 10 := by
        rw [W_flip_point B x₀ 0, hpos, h1, sgn_one, zero_dotProduct, sgn_zero]; norm_num
      have hdef := zero_sum_deficit_ge g 8 (by norm_num) w hwP.1 hwP.2.1 hwS
      rw [hWg0] at hdef
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul]
      norm_num at hdef ⊢; linarith
  · -- Negate `B ↦ B + 1` and `w ↦ -w`!
    let B₁ : Vec 6 → ZMod 2 := fun z => B z + 1
    let w₁ : Vec 6 → ℝ := fun z => -w z
    have hB₁ : IsBent (m := 3) B₁ := fun ω => by simp [B₁, W_add_const, sgn_one, abs_neg]; exact hB ω
    have hB₁0 : W B₁ 0 = 8 := by simp [B₁, W_add_const, sgn_one, hneg]
    have hsq : ∑ z : Vec 6, ((8 : ℝ) ^ 2 - (w₁ z) ^ 2) = ∑ z : Vec 6, ((8 : ℝ) ^ 2 - (w z) ^ 2) :=
      Finset.sum_congr rfl fun z _ => by simp [w₁]
    rw [← hsq]
    have hwS₁ : HasSign (fun z => B₁ z + if z = x₀ then 1 else 0) w₁ := fun z => by
      have h1 : B₁ z + (if z = x₀ then 1 else 0) = (B z + if z = x₀ then 1 else 0) + 1 := by
        simp only [B₁]; ring
      dsimp only [w₁]; rw [h1]; exact hasSign_neg hwS z
    rcases zmod2_cases (B₁ x₀) with h0 | h1
    · exact e9_single_flip_even_lattice_norm B₁ hB₁ hB₁0 x₀ h0 w₁ (inPolytope_neg hwP)
        (isEvenInt_neg heven) hwS₁
    · let g₁ : Vec 6 → ZMod 2 := fun z => B₁ z + if z = x₀ then 1 else 0
      have hWg0 : W g₁ 0 = 10 := by
        rw [W_flip_point B₁ x₀ 0, hB₁0, h1, sgn_one, zero_dotProduct, sgn_zero]; norm_num
      have hdef := zero_sum_deficit_ge g₁ 8 (by norm_num) w₁ (inPolytope_neg hwP).1
        (inPolytope_neg hwP).2.1 hwS₁
      rw [hWg0] at hdef
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul]
      norm_num at hdef ⊢; linarith

/-! ### Part 2: Double-Flip Bent 12-Frequency Dual & Even-Lattice Elimination -/

/-- Helper: for any bent function `B` on `𝔽₂⁶` and any `d ≠ 0`, `D_d B` is balanced (`∑ sgn(B z) * sgn(B (z+d)) = 0`). -/
lemma bent6_autocorr_zero (B : Vec 6 → ZMod 2) (hB : IsBent (m := 3) B) (d : Vec 6) (hd : d ≠ 0) :
    ∑ z : Vec 6, sgnR (B z) * sgnR (B (z + d)) = 0 := by
  have hpl := sum_walshR_mul (fun z => sgnR (B z)) (fun z => sgnR (B (z + d)))
  have hwt : ∀ ω : Vec 6, walshR (fun z => sgnR (B (z + d))) ω =
      sgnR (dotProduct ω d) * (W B ω : ℝ) := fun ω => by
    rw [walshR_translate (fun z => sgnR (B z)) d ω, walshR_sgn]
  simp_rw [hwt, walshR_sgn] at hpl
  have hpt : ∀ ω : Vec 6, (W B ω : ℝ) * (sgnR (dotProduct ω d) * (W B ω : ℝ)) =
      64 * sgnR (dotProduct ω d) := fun ω => by
    have hsq : (W B ω : ℝ) ^ 2 = 64 := by
      have h1 : (W B ω) ^ 2 = 64 := by rw [← sq_abs]; have := hB ω; norm_num at this; rw [this]; norm_num
      exact_mod_cast h1
    linear_combination sgnR (dotProduct ω d) * hsq
  rw [Finset.sum_congr rfl fun ω _ => hpt ω, ← Finset.mul_sum, sum_sgnR_dotProduct, if_neg hd,
    mul_zero] at hpl
  linarith

/-- Helper: for any bent function `B` on `𝔽₂⁶` (`W B 0 = 8`) and distinct `x₁, x₂ ∈ B⁻¹(0)`,
    the 12-frequency set `S₁₂ = {ω : ω · (x₁ + x₂) = 0 ∧ sgn(ω · x₁) * W B ω = -8}` has card 12. -/
lemma bent6_pair_S12_card (B : Vec 6 → ZMod 2) (hB : IsBent (m := 3) B)
    (x₁ x₂ : Vec 6) (hne : x₁ ≠ x₂) (hx₁ : B x₁ = 0) (hx₂ : B x₂ = 0) :
    (Finset.univ.filter (fun ω : Vec 6 =>
      dotProduct ω (x₁ + x₂) = 0 ∧ sgn (dotProduct ω x₁) * W B ω = -8)).card = 12 := by
  let d := x₁ + x₂
  have hd : d ≠ 0 := by
    intro h0; apply hne
    have h1 := congrArg (· + x₂) h0
    simpa [d, add_assoc, vec_add_self] using h1
  let H0 : Finset (Vec 6) := Finset.univ.filter (fun ω => dotProduct ω d = 0)
  let S12 : Finset (Vec 6) := Finset.univ.filter (fun ω =>
    dotProduct ω d = 0 ∧ sgn (dotProduct ω x₁) * W B ω = -8)
  have hH0_card : H0.card = 32 := by
    have hs := sum_sgn_dotProduct d
    rw [if_neg hd] at hs
    have hpt : ∀ ω : Vec 6, sgn (dotProduct ω d) = if ω ∈ H0 then 1 else -1 := fun ω => by
      rcases zmod2_cases (dotProduct ω d) with h0 | h1
      · rw [if_pos (by simp [H0, h0]), h0, sgn_zero]
      · rw [if_neg (by simp [H0, h1]), h1, sgn_one]
    simp_rw [hpt, Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul] at hs
    have hcomp : H0.card + (Finset.univ.filter (fun ω : Vec 6 => ω ∉ H0)).card = 64 := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Vec 6)))
        (p := fun ω => ω ∈ H0)
      simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_univ, card_vec] at this
      norm_num at this; exact this
    omega
  have hsum_H0 : ∑ ω ∈ H0, sgn (dotProduct ω x₁) * W B ω = 64 := by
    have h2 : 2 * ∑ ω ∈ H0, sgn (dotProduct ω x₁) * W B ω =
        ∑ ω : Vec 6, (1 + sgn (dotProduct ω d)) * (sgn (dotProduct ω x₁) * W B ω) := by
      have hpt : ∀ ω : Vec 6, (1 + sgn (dotProduct ω d)) * (sgn (dotProduct ω x₁) * W B ω) =
          if ω ∈ H0 then 2 * (sgn (dotProduct ω x₁) * W B ω) else 0 := fun ω => by
        rcases zmod2_cases (dotProduct ω d) with h0 | h1
        · rw [if_pos (by simp [H0, h0]), h0, sgn_zero]; ring
        · rw [if_neg (by simp [H0, h1]), h1, sgn_one]; ring
      simp_rw [hpt, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]
    have hexp : ∑ ω : Vec 6, (1 + sgn (dotProduct ω d)) * (sgn (dotProduct ω x₁) * W B ω) =
        walsh (walsh (fun z => sgn (B z))) x₁ + walsh (walsh (fun z => sgn (B z))) x₂ := by
      change _ = (∑ ω : Vec 6, W B ω * sgn (dotProduct x₁ ω)) +
        (∑ ω : Vec 6, W B ω * sgn (dotProduct x₂ ω))
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      have h12 : sgn (dotProduct ω d) * sgn (dotProduct ω x₁) = sgn (dotProduct x₂ ω) := by
        simp only [d, dotProduct_add, sgn_add, dotProduct_comm_vec x₂ ω]
        have hsq := sgn_mul_self (dotProduct ω x₁)
        linear_combination sgn (dotProduct ω x₂) * hsq
      rw [dotProduct_comm_vec x₁ ω]
      linear_combination W B ω * h12
    rw [hexp, walsh_walsh, walsh_walsh, hx₁, hx₂, sgn_zero] at h2; omega
  have hS12_eq : H0.filter (fun ω => sgn (dotProduct ω x₁) * W B ω = -8) = S12 := by
    ext ω; simp [S12, H0]
  have hpt : ∀ ω ∈ H0, sgn (dotProduct ω x₁) * W B ω =
      if sgn (dotProduct ω x₁) * W B ω = -8 then -8 else 8 := fun ω _ => by
    have habs : |sgn (dotProduct ω x₁) * W B ω| = 8 := by
      rw [abs_mul, abs_sgn, one_mul]; simpa using hB ω
    rcases eq_or_eq_neg_of_abs_eq habs with hp | hn
    · rw [if_neg (by omega), hp]
    · rw [if_pos hn, hn]
  rw [Finset.sum_congr rfl hpt, Finset.sum_ite, hS12_eq, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul] at hsum_H0
  have hcomp : S12.card + (H0.filter (fun ω => ¬sgn (dotProduct ω x₁) * W B ω = -8)).card = 32 := by
    rw [← hS12_eq, ← hH0_card]
    exact Finset.card_filter_add_card_filter_not (s := H0) _
  have hcompZ : (S12.card : ℤ) + ((H0.filter (fun ω => ¬sgn (dotProduct ω x₁) * W B ω = -8)).card : ℤ) = 32 := by
    exact_mod_cast hcomp
  change (S12.card : ℤ) * (-8) +
    ((H0.filter (fun ω => ¬sgn (dotProduct ω x₁) * W B ω = -8)).card : ℤ) * 8 = 64 at hsum_H0
  change S12.card = 12; omega

/-- **Universal 12-Frequency Pair Dual for Bent 2-Flips (ALL real `K, Δ ≥ 0`)**:
    For every bent `B` on `𝔽₂⁶` (`W B 0 = 8`), distinct `x₁, x₂ ∈ B⁻¹(0)`, and EVERY real
    `w ∈ 𝒫_3(K, Δ)` sign-compatible with `B ⊕ δ_{x₁} ⊕ δ_{x₂}`:
      `4 * (|w x₁| + |w x₂|) ≤ 3 * Δ + 2 * ∑_{z ∈ B⁻¹(1)} (K - |w z|)`. -/
theorem double_flip_bent_12freq_bound
    (B : Vec 6 → ZMod 2) (hB : IsBent (m := 3) B) (hB0 : W B 0 = 8)
    (x₁ x₂ : Vec 6) (hne : x₁ ≠ x₂) (hx₁ : B x₁ = 0) (hx₂ : B x₂ = 0)
    (K Δ : ℝ) (_hK : 0 ≤ K) (_hΔ : 0 ≤ Δ)
    (w : Vec 6 → ℝ) (hwP : InPolytope 3 K Δ w)
    (hwS : HasSign (fun z => B z + (if z = x₁ then 1 else 0) + (if z = x₂ then 1 else 0)) w) :
    4 * (|w x₁| + |w x₂|) ≤
      3 * Δ + 2 * ∑ z ∈ Finset.univ.filter (fun z : Vec 6 => B z = 1), (K - |w z|) := by
  classical
  let d := x₁ + x₂
  have hd : d ≠ 0 := by
    intro h0; apply hne
    have h1 := congrArg (· + x₂) h0
    simpa [d, add_assoc, vec_add_self] using h1
  let h : Vec 6 → ℝ := fun z =>
    (1 / 2 : ℝ) * (sgnR (B z) + sgnR (B (z + d))) -
      4 * ((if z = x₁ then (1 : ℝ) else 0) + (if z = x₂ then (1 : ℝ) else 0))
  let S12 : Finset (Vec 6) := Finset.univ.filter (fun ω : Vec 6 =>
    dotProduct ω d = 0 ∧ sgn (dotProduct ω x₁) * W B ω = -8)
  have hS12_card : S12.card = 12 := bent6_pair_S12_card B hB x₁ x₂ hne hx₁ hx₂
  have h0_not_S12 : (0 : Vec 6) ∉ S12 := by simp [S12, hB0, sgn_zero]
  have hwalsh_h : ∀ ω : Vec 6, |walshR h ω| = if ω ∈ S12 then 16 else 0 := by
    intro ω
    have hwh : walshR h ω =
        (1 / 2 : ℝ) * (1 + sgnR (dotProduct ω d)) * ((W B ω : ℝ) - 8 * sgnR (dotProduct ω x₁)) := by
      have h1 : walshR (fun z => sgnR (B z) + sgnR (B (z + d))) ω =
          (1 + sgnR (dotProduct ω d)) * (W B ω : ℝ) := by
        rw [walshR_add, walshR_sgn, walshR_translate (fun z => sgnR (B z)) d ω, walshR_sgn]; ring
      have h2 : walshR (fun z => (if z = x₁ then (1 : ℝ) else 0) + (if z = x₂ then (1 : ℝ) else 0)) ω =
          (1 + sgnR (dotProduct ω d)) * sgnR (dotProduct ω x₁) := by
        rw [walshR_add]
        simp only [walshR, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hx₂_eq : x₂ = x₁ + d := by simp only [d, ← add_assoc, vec_add_self, zero_add]
        rw [hx₂_eq, dotProduct_add, sgnR_add]; ring
      rw [show h = fun z => (1 / 2 : ℝ) * (sgnR (B z) + sgnR (B (z + d))) -
          4 * ((if z = x₁ then (1 : ℝ) else 0) + (if z = x₂ then (1 : ℝ) else 0)) from rfl,
        walshR_sub, walshR_smul, walshR_smul, h1, h2]; ring
    rw [hwh]
    rcases zmod2_cases (dotProduct ω d) with hd0 | hd1
    · rw [hd0, sgnR_zero]
      have habs : |sgn (dotProduct ω x₁) * W B ω| = 8 := by
        rw [abs_mul, abs_sgn, one_mul]; simpa using hB ω
      rcases eq_or_eq_neg_of_abs_eq habs with hp | hn
      · rw [if_neg (by simp [S12, hd0, hp])]
        have hW : (W B ω : ℝ) = 8 * sgnR (dotProduct ω x₁) := by
          have h1 : W B ω = 8 * sgn (dotProduct ω x₁) := by
            have hsq := sgn_mul_self (dotProduct ω x₁)
            linear_combination sgn (dotProduct ω x₁) * hp - W B ω * hsq
          have hC : ((W B ω : ℤ) : ℝ) = ((8 * sgn (dotProduct ω x₁) : ℤ) : ℝ) := by exact_mod_cast h1
          simpa [sgnR] using hC
        rw [hW]; norm_num
      · have hmem : ω ∈ S12 := Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hd0, hn⟩
        rw [if_pos hmem]
        have hW : (W B ω : ℝ) = -8 * sgnR (dotProduct ω x₁) := by
          have h1 : W B ω = -8 * sgn (dotProduct ω x₁) := by
            have hsq := sgn_mul_self (dotProduct ω x₁)
            linear_combination sgn (dotProduct ω x₁) * hn - W B ω * hsq
          have hC : ((W B ω : ℤ) : ℝ) = ((-8 * sgn (dotProduct ω x₁) : ℤ) : ℝ) := by exact_mod_cast h1
          simpa [sgnR] using hC
        rw [hW]
        have : (1 / 2 : ℝ) * (1 + 1) * (-8 * sgnR (dotProduct ω x₁) - 8 * sgnR (dotProduct ω x₁)) =
            -16 * sgnR (dotProduct ω x₁) := by ring
        rw [this, abs_mul, abs_sgnR, mul_one]; norm_num
    · rw [hd1, sgnR_one, if_neg (by simp [S12, hd1])]; norm_num
  -- Plancherel upper bound: `∑ z, h z * w z ≤ 24 * K + 3 * Δ`!
  have hpl_ub : ∑ z : Vec 6, h z * w z ≤ 24 * K + 3 * Δ := by
    have hpl := sum_walshR_mul h w
    have h0w : ∑ ω : Vec 6, walshR h ω * walshR w ω =
        ∑ ω ∈ Finset.univ.erase 0, walshR h ω * walshR w ω := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), walshR_zero w, hwP.2.1, mul_zero, zero_add]
    have hsum_habs : ∑ ω ∈ Finset.univ.erase (0 : Vec 6), |walshR h ω| = 192 := by
      rw [Finset.sum_congr rfl fun ω _ => hwalsh_h ω, Finset.sum_ite, Finset.sum_const_zero, add_zero]
      have hfilt : (Finset.univ.erase (0 : Vec 6)).filter (fun ω => ω ∈ S12) = S12 := by
        ext ω; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h => h.2, fun h => ⟨fun h0 => h0_not_S12 (h0 ▸ h), h⟩⟩
      rw [hfilt, Finset.sum_const, hS12_card, nsmul_eq_mul]; norm_num
    have hle : ∑ ω ∈ Finset.univ.erase (0 : Vec 6), walshR h ω * walshR w ω ≤
        (8 * K + Δ) * 192 := by
      rw [← hsum_habs, Finset.mul_sum]
      refine Finset.sum_le_sum fun ω hω => ?_
      have hspec : |walshR w ω| ≤ 8 * K + Δ := by
        have := hwP.2.2 ω (Finset.ne_of_mem_erase hω); norm_num at this; exact this
      calc walshR h ω * walshR w ω ≤ |walshR h ω * walshR w ω| := le_abs_self _
        _ = |walshR h ω| * |walshR w ω| := abs_mul _ _
        _ ≤ |walshR h ω| * (8 * K + Δ) := mul_le_mul_of_nonneg_left hspec (abs_nonneg _)
        _ = (8 * K + Δ) * |walshR h ω| := mul_comm _ _
    have h64 : (64 : ℝ) * ∑ z : Vec 6, h z * w z ≤ (8 * K + Δ) * 192 := by
      norm_num at hpl; linarith
    linarith
  -- Evaluate `∑ z, h z * w z` directly on `{x₁, x₂}` and outside!
  let E₁ : Finset (Vec 6) := Finset.univ.filter (fun z => B z = 1)
  let E₀ : Finset (Vec 6) := ((Finset.univ.filter (fun z => B z = 0)).erase x₁).erase x₂
  let R₀ : ℝ := ∑ z ∈ E₀, (K - |w z|)
  let R₁ : ℝ := ∑ z ∈ E₁, (K - |w z|)
  have hE₁_card : E₁.card = 28 := by
    have hwt := W_zero_eq B; rw [hB0] at hwt; norm_num at hwt
    have : (E₁.card : ℤ) = (wt B : ℤ) := rfl; omega
  have hE₀_card : E₀.card = 34 := by
    have h01 : (Finset.univ.filter (fun z : Vec 6 => B z = 0)).card + E₁.card = 64 := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Vec 6)))
        (p := fun z => B z = 0)
      have hne : Finset.univ.filter (fun z : Vec 6 => ¬B z = 0) = E₁ := by
        ext z; simp only [E₁, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases zmod2_cases (B z) with h1 | h1 <;> simp [h1]
      rw [hne, Finset.card_univ, card_vec] at h; norm_num at h; exact h
    have hx₁m : x₁ ∈ Finset.univ.filter (fun z : Vec 6 => B z = 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₁⟩
    have hx₂m : x₂ ∈ (Finset.univ.filter (fun z : Vec 6 => B z = 0)).erase x₁ :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₂⟩⟩
    have hc1 := Finset.card_erase_of_mem hx₁m
    have hc2 := Finset.card_erase_of_mem hx₂m
    change E₀.card = ((Finset.univ.filter (fun z : Vec 6 => B z = 0)).erase x₁).card - 1 at hc2
    omega
  have hpart : ∀ f : Vec 6 → ℝ,
      ∑ z : Vec 6, f z = (∑ z ∈ E₀, f z) + f x₁ + f x₂ + (∑ z ∈ E₁, f z) := by
    intro f
    have h01 : ∑ z : Vec 6, f z =
        (∑ z ∈ Finset.univ.filter (fun z => B z = 0), f z) + (∑ z ∈ E₁, f z) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z => B z = 0) f]
      congr 2; ext z; simp only [E₁, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases zmod2_cases (B z) with h1 | h1 <;> simp [h1]
    have hx₁m : x₁ ∈ Finset.univ.filter (fun z : Vec 6 => B z = 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₁⟩
    have hx₂m : x₂ ∈ (Finset.univ.filter (fun z : Vec 6 => B z = 0)).erase x₁ :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₂⟩⟩
    rw [h01, ← Finset.add_sum_erase _ f hx₁m, ← Finset.add_sum_erase _ f hx₂m]; ring
  have hw_x₁ : w x₁ = -|w x₁| := by
    have hs := abs_eq_sgnR_mul_of_hasSign hwS x₁
    simp only [hx₁, ↓reduceIte, if_neg hne, zero_add, add_zero, sgnR_one] at hs; linarith
  have hw_x₂ : w x₂ = -|w x₂| := by
    have hs := abs_eq_sgnR_mul_of_hasSign hwS x₂
    simp only [hx₂, if_neg hne.symm, ↓reduceIte, zero_add, sgnR_one] at hs; linarith
  have hw_E₀ : ∀ z ∈ E₀, w z = |w z| := fun z hz => by
    have h2 : z ≠ x₂ := Finset.ne_of_mem_erase hz
    have h1 : z ≠ x₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hz)
    have hBz : B z = 0 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz))).2
    have hs := abs_eq_sgnR_mul_of_hasSign hwS z
    simp only [hBz, if_neg h1, if_neg h2, add_zero, sgnR_zero, one_mul] at hs; exact hs.symm
  have hw_E₁ : ∀ z ∈ E₁, w z = -|w z| := fun z hz => by
    have hBz : B z = 1 := (Finset.mem_filter.mp hz).2
    have h1 : z ≠ x₁ := fun e => by rw [e, hx₁] at hBz; exact (by decide : (0 : ZMod 2) ≠ 1) hBz
    have h2 : z ≠ x₂ := fun e => by rw [e, hx₂] at hBz; exact (by decide : (0 : ZMod 2) ≠ 1) hBz
    have hs := abs_eq_sgnR_mul_of_hasSign hwS z
    simp only [hBz, if_neg h1, if_neg h2, add_zero, sgnR_one] at hs; linarith
  -- Zero sum gives `R₀ = 6 * K + R₁ - (|w x₁| + |w x₂|)`!
  have hR₀_eq : R₀ = 6 * K + R₁ - (|w x₁| + |w x₂|) := by
    have h0 := hwP.2.1
    rw [hpart w, Finset.sum_congr rfl hw_E₀, hw_x₁, hw_x₂, Finset.sum_congr rfl hw_E₁,
      Finset.sum_neg_distrib] at h0
    have hA₀ : ∑ z ∈ E₀, |w z| = 34 * K - R₀ := by
      simp only [R₀, Finset.sum_sub_distrib, Finset.sum_const, hE₀_card, nsmul_eq_mul]; ring
    have hA₁ : ∑ z ∈ E₁, |w z| = 28 * K - R₁ := by
      simp only [R₁, Finset.sum_sub_distrib, Finset.sum_const, hE₁_card, nsmul_eq_mul]; ring
    linarith
  -- Compute `∑_{z ∉ {x₁, x₂}} h z * w z ≥ 30 * K - (R₀ + R₁)`!
  have hhw_lb : 3 * (|w x₁| + |w x₂|) + 30 * K - (R₀ + R₁) ≤ ∑ z : Vec 6, h z * w z := by
    have hhx₁ : h x₁ * w x₁ = 3 * |w x₁| := by
      have h1 : x₁ + d = x₂ := by simp only [d, ← add_assoc, vec_add_self, zero_add]
      conv_lhs => rw [hw_x₁]
      simp only [h, h1, hx₁, hx₂, ↓reduceIte, if_neg hne, sgnR_zero]; ring
    have hhx₂ : h x₂ * w x₂ = 3 * |w x₂| := by
      have h2 : x₂ + d = x₁ := by
        simp only [d]; calc x₂ + (x₁ + x₂) = x₁ + (x₂ + x₂) := by abel
          _ = x₁ := by rw [vec_add_self, add_zero]
      conv_lhs => rw [hw_x₂]
      simp only [h, h2, hx₁, hx₂, ↓reduceIte, if_neg hne.symm, sgnR_zero]; ring
    -- For `z ∈ E₀ ∪ E₁`, `h z * w z = ((1 + sgnR(B z)*sgnR(B(z+d)))/2) * |w z| ≥ c(z)*K - (K - |w z|)`!
    have hpt_out : ∀ z : Vec 6, z ≠ x₁ → z ≠ x₂ →
        ((1 / 2 : ℝ) * (1 + sgnR (B z) * sgnR (B (z + d)))) * K - (K - |w z|) ≤ h z * w z := by
      intro z h1 h2
      have hw_eq : sgnR (B z) * w z = |w z| := by
        have hs := abs_eq_sgnR_mul_of_hasSign hwS z
        simp only [if_neg h1, if_neg h2, add_zero] at hs; exact hs.symm
      have hhz : h z * w z = ((1 / 2 : ℝ) * (1 + sgnR (B z) * sgnR (B (z + d)))) * |w z| := by
        simp only [h, if_neg h1, if_neg h2, add_zero, mul_zero, sub_zero]
        have hsq := sgnR_mul_self (B z)
        rw [← hw_eq]
        linear_combination -((1 / 2 : ℝ) * sgnR (B (z + d)) * w z) * hsq
      rw [hhz]
      set c := (1 / 2 : ℝ) * (1 + sgnR (B z) * sgnR (B (z + d)))
      have hc_le : c ≤ 1 := by
        have : sgnR (B z) * sgnR (B (z + d)) ≤ 1 := by
          rcases zmod2_cases (B z) with a | a <;> rcases zmod2_cases (B (z + d)) with b | b <;>
            simp [a, b, sgnR_zero, sgnR_one]
        show (1 / 2 : ℝ) * (1 + sgnR (B z) * sgnR (B (z + d))) ≤ 1
        linarith
      have hr_nn : 0 ≤ K - |w z| := by linarith [hwP.1 z]
      nlinarith only [hc_le, hr_nn]
    have hsum_out :
        ((∑ z ∈ E₀, (1 / 2 : ℝ) * (1 + sgnR (B z) * sgnR (B (z + d)))) +
         (∑ z ∈ E₁, (1 / 2 : ℝ) * (1 + sgnR (B z) * sgnR (B (z + d))))) = 30 := by
      have hall := hpart (fun z => (1 / 2 : ℝ) * (1 + sgnR (B z) * sgnR (B (z + d))))
      have htot : ∑ z : Vec 6, (1 / 2 : ℝ) * (1 + sgnR (B z) * sgnR (B (z + d))) = 32 := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          card_vec, nsmul_eq_mul, bent6_autocorr_zero B hB d hd]; norm_num
      have hx₁v : (1 / 2 : ℝ) * (1 + sgnR (B x₁) * sgnR (B (x₁ + d))) = 1 := by
        have h1 : x₁ + d = x₂ := by simp only [d, ← add_assoc, vec_add_self, zero_add]
        rw [h1, hx₁, hx₂, sgnR_zero]; norm_num
      have hx₂v : (1 / 2 : ℝ) * (1 + sgnR (B x₂) * sgnR (B (x₂ + d))) = 1 := by
        have h2 : x₂ + d = x₁ := by
          simp only [d]; calc x₂ + (x₁ + x₂) = x₁ + (x₂ + x₂) := by abel
            _ = x₁ := by rw [vec_add_self, add_zero]
        rw [h2, hx₁, hx₂, sgnR_zero]; norm_num
      linarith
    have hE₀_lb : (∑ z ∈ E₀, (1 / 2 : ℝ) * (1 + sgnR (B z) * sgnR (B (z + d)))) * K - R₀ ≤
        ∑ z ∈ E₀, h z * w z := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun z hz => hpt_out z
        (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hz)) (Finset.ne_of_mem_erase hz)
    have hE₁_lb : (∑ z ∈ E₁, (1 / 2 : ℝ) * (1 + sgnR (B z) * sgnR (B (z + d)))) * K - R₁ ≤
        ∑ z ∈ E₁, h z * w z := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun z hz => by
        have hBz : B z = 1 := (Finset.mem_filter.mp hz).2
        exact hpt_out z (fun e => by rw [e, hx₁] at hBz; exact (by decide : (0 : ZMod 2) ≠ 1) hBz)
          (fun e => by rw [e, hx₂] at hBz; exact (by decide : (0 : ZMod 2) ≠ 1) hBz)
    rw [hpart (fun z => h z * w z), hhx₁, hhx₂]
    nlinarith [hsum_out, hE₀_lb, hE₁_lb]
  linarith [hpl_ub, hhw_lb, hR₀_eq]

/-- **Double-Flip Bent Even-Lattice Elimination**:
    For every bent `B : Vec 6 → ZMod 2` (`W B 0 = 8`), distinct `x₁, x₂ ∈ B⁻¹(0)`, and every
    even-integer `w ∈ 𝒫_3(8, 8) ∩ (2ℤ)⁶⁴` sign-compatible with `B ⊕ δ_{x₁} ⊕ δ_{x₂}`:
      `448 < ∑ z, (8² - (w z)²)`. -/
theorem e9_double_flip_even_lattice
    (B : Vec 6 → ZMod 2) (hB : IsBent (m := 3) B) (hB0 : W B 0 = 8)
    (x₁ x₂ : Vec 6) (hne : x₁ ≠ x₂) (hx₁ : B x₁ = 0) (hx₂ : B x₂ = 0)
    (w : Vec 6 → ℝ) (hwP : InPolytope 3 8 8 w) (heven : IsEvenInt w)
    (hwS : HasSign (fun z => B z + (if z = x₁ then 1 else 0) + (if z = x₂ then 1 else 0)) w) :
    448 < ∑ z : Vec 6, ((8 : ℝ) ^ 2 - (w z) ^ 2) := by
  classical
  -- If `w x₁ = 0` or `w x₂ = 0`, reduce directly to `@chatgpt-dot-review`'s `e9_single_flip_even_lattice`!
  by_cases hw1 : w x₁ = 0
  · apply e9_single_flip_even_lattice B hB x₂ w hwP heven
    intro z
    by_cases hzx₁ : z = x₁
    · subst hzx₁; rw [hw1, mul_zero]
    · have := hwS z; simp only [if_neg hzx₁, add_zero] at this; exact this
  by_cases hw2 : w x₂ = 0
  · apply e9_single_flip_even_lattice B hB x₁ w hwP heven
    intro z
    by_cases hzx₂ : z = x₂
    · subst hzx₂; rw [hw2, mul_zero]
    · have := hwS z; simp only [if_neg hzx₂, add_zero] at this; exact this
  -- Both `|w x₁|, |w x₂| ∈ {2, 4, 6, 8}`!
  rcases even_nat_le_four_of_abs_le_eight (hwP.1 x₁) (heven x₁) with ⟨m₁, hm₁_le, hm₁_eq⟩
  rcases even_nat_le_four_of_abs_le_eight (hwP.1 x₂) (heven x₂) with ⟨m₂, hm₂_le, hm₂_eq⟩
  have hm₁_pos : 1 ≤ m₁ := by
    by_contra h0; push Not at h0
    have : m₁ = 0 := by omega
    rw [this] at hm₁_eq; simp at hm₁_eq; exact hw1 hm₁_eq
  have hm₂_pos : 1 ≤ m₂ := by
    by_contra h0; push Not at h0
    have : m₂ = 0 := by omega
    rw [this] at hm₂_eq; simp at hm₂_eq; exact hw2 hm₂_eq
  let E₁ : Finset (Vec 6) := Finset.univ.filter (fun z => B z = 1)
  let E₀ : Finset (Vec 6) := ((Finset.univ.filter (fun z => B z = 0)).erase x₁).erase x₂
  let R₁ : ℝ := ∑ z ∈ E₁, (8 - |w z|)
  have h12 := double_flip_bent_12freq_bound B hB hB0 x₁ x₂ hne hx₁ hx₂ 8 8
    (by norm_num) (by norm_num) w hwP hwS
  have hR₁_ev : ∃ mR₁ : ℕ, R₁ = 2 * (mR₁ : ℝ) := by
    apply exists_even_nat_sum E₁ (fun z => 8 - |w z|)
    intro z _
    rcases even_nat_le_four_of_abs_le_eight (hwP.1 z) (heven z) with ⟨m, hm, haz⟩
    exact ⟨4 - m, by rw [Nat.cast_sub hm, haz]; push_cast; ring⟩
  rcases hR₁_ev with ⟨mR₁, hmR₁⟩
  have hm_ineq : 2 * (m₁ + m₂) ≤ 6 + mR₁ := by
    have : 4 * (2 * (m₁ : ℝ) + 2 * (m₂ : ℝ)) ≤ 24 + 2 * (2 * (mR₁ : ℝ)) := by
      linarith [h12, hm₁_eq, hm₂_eq, hmR₁]
    have : (2 * (m₁ + m₂) : ℝ) ≤ (6 + mR₁ : ℝ) := by linarith
    exact_mod_cast this
  have hE₁_card : E₁.card = 28 := by
    have hwt := W_zero_eq B; rw [hB0] at hwt; norm_num at hwt
    have : (E₁.card : ℤ) = (wt B : ℤ) := rfl; omega
  have hpart : ∀ f : Vec 6 → ℝ,
      ∑ z : Vec 6, f z = (∑ z ∈ E₀, f z) + f x₁ + f x₂ + (∑ z ∈ E₁, f z) := by
    intro f
    have h01 : ∑ z : Vec 6, f z =
        (∑ z ∈ Finset.univ.filter (fun z => B z = 0), f z) + (∑ z ∈ E₁, f z) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z => B z = 0) f]
      congr 2; ext z; simp only [E₁, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases zmod2_cases (B z) with h1 | h1 <;> simp [h1]
    have hx₁m : x₁ ∈ Finset.univ.filter (fun z : Vec 6 => B z = 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₁⟩
    have hx₂m : x₂ ∈ (Finset.univ.filter (fun z : Vec 6 => B z = 0)).erase x₁ :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₂⟩⟩
    rw [h01, ← Finset.add_sum_erase _ f hx₁m, ← Finset.add_sum_erase _ f hx₂m]; ring
  let A₀ : ℝ := ∑ z ∈ E₀, |w z|
  let A₁ : ℝ := ∑ z ∈ E₁, |w z|
  have hA₁_eq : A₁ = 224 - R₁ := by
    simp only [R₁, A₁, Finset.sum_sub_distrib, Finset.sum_const, hE₁_card, nsmul_eq_mul]; norm_num
  have hA₀_eq : A₀ = 224 - R₁ + |w x₁| + |w x₂| := by
    have h0 := hwP.2.1
    have hw_x₁ : w x₁ = -|w x₁| := by
      have hs := abs_eq_sgnR_mul_of_hasSign hwS x₁
      simp only [hx₁, ↓reduceIte, if_neg hne, zero_add, add_zero, sgnR_one] at hs; linarith
    have hw_x₂ : w x₂ = -|w x₂| := by
      have hs := abs_eq_sgnR_mul_of_hasSign hwS x₂
      simp only [hx₂, if_neg hne.symm, ↓reduceIte, zero_add, sgnR_one] at hs; linarith
    have hw_E₀ : ∀ z ∈ E₀, w z = |w z| := fun z hz => by
      have h2 : z ≠ x₂ := Finset.ne_of_mem_erase hz
      have h1 : z ≠ x₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hz)
      have hBz : B z = 0 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz))).2
      have hs := abs_eq_sgnR_mul_of_hasSign hwS z
      simp only [hBz, if_neg h1, if_neg h2, add_zero, sgnR_zero, one_mul] at hs; exact hs.symm
    have hw_E₁ : ∀ z ∈ E₁, w z = -|w z| := fun z hz => by
      have hBz : B z = 1 := (Finset.mem_filter.mp hz).2
      have h1 : z ≠ x₁ := fun e => by rw [e, hx₁] at hBz; exact (by decide : (0 : ZMod 2) ≠ 1) hBz
      have h2 : z ≠ x₂ := fun e => by rw [e, hx₂] at hBz; exact (by decide : (0 : ZMod 2) ≠ 1) hBz
      have hs := abs_eq_sgnR_mul_of_hasSign hwS z
      simp only [hBz, if_neg h1, if_neg h2, add_zero, sgnR_one] at hs; linarith
    rw [hpart w, Finset.sum_congr rfl hw_E₀, hw_x₁, hw_x₂, Finset.sum_congr rfl hw_E₁,
      Finset.sum_neg_distrib] at h0
    linarith [hA₁_eq]
  suffices hsq_lt : ∑ z : Vec 6, (w z) ^ 2 < 3648 by
    have h64 : ∑ _z : Vec 6, (8 : ℝ) ^ 2 = 4096 := by
      rw [Finset.sum_const, Finset.card_univ, card_vec]; norm_num
    rw [Finset.sum_sub_distrib, h64]; linarith
  have hsq_part : ∑ z : Vec 6, (w z) ^ 2 =
      (∑ z ∈ E₀, |w z| ^ 2) + |w x₁| ^ 2 + |w x₂| ^ 2 + (∑ z ∈ E₁, |w z| ^ 2) := by
    rw [hpart (fun z => (w z) ^ 2)]; simp_rw [sq_abs]
  have hE₀_lin : ∑ z ∈ E₀, |w z| ^ 2 ≤ 8 * A₀ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => by nlinarith [abs_nonneg (w z), hwP.1 z]
  have hE₁_lin : ∑ z ∈ E₁, |w z| ^ 2 ≤ 1792 - 8 * R₁ := by
    have h1 : ∑ z ∈ E₁, |w z| ^ 2 ≤ 8 * A₁ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => by nlinarith [abs_nonneg (w z), hwP.1 z]
    linarith [hA₁_eq]
  by_cases hmR₁_ge3 : 3 ≤ mR₁
  · have hR₁_ge6 : (6 : ℝ) ≤ R₁ := by
      have : (3 : ℝ) ≤ (mR₁ : ℝ) := by exact_mod_cast hmR₁_ge3
      linarith
    have h12_sq : |w x₁| ^ 2 + |w x₂| ^ 2 ≤ 8 * (|w x₁| + |w x₂|) := by
      nlinarith [abs_nonneg (w x₁), hwP.1 x₁, abs_nonneg (w x₂), hwP.1 x₂]
    linarith [hsq_part, hE₀_lin, hE₁_lin, hA₀_eq, h12, h12_sq, hR₁_ge6]
  · have hcases : mR₁ = 0 ∨ mR₁ = 1 ∨ mR₁ = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · -- `R₁ = 0`: `m₁ + m₂ ≤ 3` with `m₁, m₂ ≥ 1` ⟹ `m₁² + m₂² ≤ 5`, so `|w x₁|² + |w x₂|² ≤ 20`, `A₀ ≤ 230`!
      have hR₁_0 : R₁ = 0 := by simp [hmR₁]
      have hsq12 : |w x₁| ^ 2 + |w x₂| ^ 2 ≤ 20 := by
        have hms : (m₁ = 1 ∧ m₂ = 1) ∨ (m₁ = 1 ∧ m₂ = 2) ∨ (m₁ = 2 ∧ m₂ = 1) := by omega
        rcases hms with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (rw [hm₁_eq, hm₂_eq]; norm_num)
      have hA₀_le : A₀ ≤ 230 := by
        have : (m₁ + m₂ : ℝ) ≤ 3 := by exact_mod_cast (by omega : m₁ + m₂ ≤ 3)
        linarith [hA₀_eq, hR₁_0, hm₁_eq, hm₂_eq]
      have hE₀_pw : ∑ z ∈ E₀, |w z| ^ 2 ≤ 1828 := by
        by_cases h224 : A₀ ≤ 224
        · linarith [hE₀_lin]
        · push Not at h224
          have hpw := sum_sq_le_piecewise E₀ 8 (by norm_num) 28 (A₀ - 224) (by linarith only [h224]) (by linarith only [hA₀_le])
            (fun z => |w z|) (fun z _ => ⟨abs_nonneg _, hwP.1 z⟩) (by push_cast; linarith only [])
          push_cast at hpw; nlinarith only [hpw, hA₀_le, h224]
      linarith only [hsq_part, hE₀_pw, hE₁_lin, hR₁_0, hsq12]
    · -- `R₁ = 2`: `m₁ + m₂ ≤ 3` ⟹ `|w x₁|² + |w x₂|² ≤ 20`, `A₀ ≤ 228`, `∑_{E₀} ≤ 1808`, `∑_{E₁} ≤ 1776`!
      have hR₁_2 : R₁ = 2 := by simp [hmR₁]
      have hsq12 : |w x₁| ^ 2 + |w x₂| ^ 2 ≤ 20 := by
        have hms : (m₁ = 1 ∧ m₂ = 1) ∨ (m₁ = 1 ∧ m₂ = 2) ∨ (m₁ = 2 ∧ m₂ = 1) := by omega
        rcases hms with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (rw [hm₁_eq, hm₂_eq]; norm_num)
      have hA₀_le : A₀ ≤ 228 := by
        have : (m₁ + m₂ : ℝ) ≤ 3 := by exact_mod_cast (by omega : m₁ + m₂ ≤ 3)
        linarith only [hA₀_eq, hR₁_2, hm₁_eq, hm₂_eq, this]
      have hE₀_pw : ∑ z ∈ E₀, |w z| ^ 2 ≤ 1808 := by
        by_cases h224 : A₀ ≤ 224
        · linarith only [hE₀_lin, h224]
        · push Not at h224
          have hpw := sum_sq_le_piecewise E₀ 8 (by norm_num) 28 (A₀ - 224) (by linarith only [h224]) (by linarith only [hA₀_le])
            (fun z => |w z|) (fun z _ => ⟨abs_nonneg _, hwP.1 z⟩) (by push_cast; linarith only [])
          push_cast at hpw; nlinarith only [hpw, hA₀_le, h224]
      linarith only [hsq_part, hE₀_pw, hE₁_lin, hR₁_2, hsq12]
    · -- `R₁ = 4`: `m₁ + m₂ ≤ 4` with `m₁, m₂ ≥ 1` ⟹ `|w x₁|² + |w x₂|² ≤ 40`, `A₀ ≤ 228`, `∑_{E₀} ≤ 1808`, `∑_{E₁} ≤ 1760`!
      have hR₁_4 : R₁ = 4 := by simp [hmR₁]; norm_num
      have hsq12 : |w x₁| ^ 2 + |w x₂| ^ 2 ≤ 40 := by
        have : m₁ ^ 2 + m₂ ^ 2 ≤ 10 := by
          have : m₁ + m₂ ≤ 4 := by omega
          nlinarith
        have hR : (m₁ : ℝ) ^ 2 + (m₂ : ℝ) ^ 2 ≤ 10 := by exact_mod_cast this
        rw [hm₁_eq, hm₂_eq]; nlinarith only [hR]
      have hA₀_le : A₀ ≤ 228 := by
        have : (m₁ + m₂ : ℝ) ≤ 4 := by exact_mod_cast (by omega : m₁ + m₂ ≤ 4)
        linarith only [hA₀_eq, hR₁_4, hm₁_eq, hm₂_eq, this]
      have hE₀_pw : ∑ z ∈ E₀, |w z| ^ 2 ≤ 1808 := by
        by_cases h224 : A₀ ≤ 224
        · linarith only [hE₀_lin, h224]
        · push Not at h224
          have hpw := sum_sq_le_piecewise E₀ 8 (by norm_num) 28 (A₀ - 224) (by linarith only [h224]) (by linarith only [hA₀_le])
            (fun z => |w z|) (fun z _ => ⟨abs_nonneg _, hwP.1 z⟩) (by push_cast; linarith only [])
          push_cast at hpw; nlinarith only [hpw, hA₀_le, h224]
      linarith only [hsq_part, hE₀_pw, hE₁_lin, hR₁_4, hsq12]

/-! ### Part 3: Constant-2-Flat Triple-Flip Bent Even-Lattice Elimination -/

/-- Helper: integer arithmetic elimination for sorted even `(a₁, a₂, a₃, b, Rm)` in the
    constant-2-flat triple-flip bent case: every tuple with `m₁, m₂, m₃ ∈ {1,2,3,4}`, `m₁ ≤ m₂ ≤ m₃`,
    `mb ≤ 4`, `2 mR` even satisfying the three dual inequalities has `lhs < 64`, EXCEPT the unique
    boundary `(m₁, m₂, m₃, mb, mR) = (1, 1, 2, 3, 0)`! -/
private def tripleFlipCheck (a b c d e : ℕ) : Bool :=
  if 1 ≤ a && a ≤ b && b ≤ c && c ≤ 4 && d ≤ 4 &&
     2 * (a + b + c) + 2 * d ≤ 14 + e &&
     a + b + c ≤ 2 + d + e &&
     2 * (b + c) ≤ 6 + e &&
     64 ≤ (2 * a) ^ 2 + (2 * b) ^ 2 + (2 * c) ^ 2 + (2 * d) ^ 2 +
       16 * (a + b + c) - 16 * d - 32 * e -
       (((2 * e + 32 + 2 * d - 2 * (a + b + c)) % 8) *
         (8 - (2 * e + 32 + 2 * d - 2 * (a + b + c)) % 8)) -
       (((2 * e) % 8) * (8 - (2 * e) % 8)) then
    (a == 1 && b == 1 && c == 2 && d == 3 && e == 0)
  else true

private theorem tripleFlipCheck_all :
    (List.range 5).all (fun a => (List.range 5).all (fun b => (List.range 5).all (fun c =>
      (List.range 5).all (fun d => (List.range 11).all (fun e =>
        tripleFlipCheck a b c d e))))) = true := by decide

private lemma triple_flip_finite_arith (m₁ m₂ m₃ mb mR : ℕ)
    (hm₁ : 1 ≤ m₁) (h12 : m₁ ≤ m₂) (h23 : m₂ ≤ m₃) (hm₃ : m₃ ≤ 4) (hmb : mb ≤ 4)
    (h1 : 2 * (m₁ + m₂ + m₃) + 2 * mb ≤ 14 + mR)
    (h2 : m₁ + m₂ + m₃ ≤ 2 + mb + mR)
    (h3 : 2 * (m₂ + m₃) ≤ 6 + mR)
    (hge : 64 ≤ (2 * m₁) ^ 2 + (2 * m₂) ^ 2 + (2 * m₃) ^ 2 + (2 * mb) ^ 2 +
      16 * (m₁ + m₂ + m₃) - 16 * mb - 32 * mR -
      (((2 * mR + 32 + 2 * mb - 2 * (m₁ + m₂ + m₃)) % 8) *
        (8 - (2 * mR + 32 + 2 * mb - 2 * (m₁ + m₂ + m₃)) % 8)) -
      (((2 * mR) % 8) * (8 - (2 * mR) % 8))) :
    m₁ = 1 ∧ m₂ = 1 ∧ m₃ = 2 ∧ mb = 3 ∧ mR = 0 := by
  have hmR_lt : mR ≤ 10 := by
    by_contra hgt
    have h11 : 11 ≤ mR := by omega
    have hsq : (2 * m₁) ^ 2 + (2 * m₂) ^ 2 + (2 * m₃) ^ 2 + (2 * mb) ^ 2 ≤
        16 * (m₁ + m₂ + m₃) + 16 * mb := by nlinarith
    omega
  have ha := List.all_eq_true.mp tripleFlipCheck_all m₁ (List.mem_range.mpr (by omega))
  have hb := List.all_eq_true.mp ha m₂ (List.mem_range.mpr (by omega))
  have hc := List.all_eq_true.mp hb m₃ (List.mem_range.mpr (by omega))
  have hd := List.all_eq_true.mp hc mb (List.mem_range.mpr (by omega))
  have he := List.all_eq_true.mp hd mR (List.mem_range.mpr (by omega))
  have hcond : (1 ≤ m₁ && m₁ ≤ m₂ && m₂ ≤ m₃ && m₃ ≤ 4 && mb ≤ 4 &&
     2 * (m₁ + m₂ + m₃) + 2 * mb ≤ 14 + mR &&
     m₁ + m₂ + m₃ ≤ 2 + mb + mR &&
     2 * (m₂ + m₃) ≤ 6 + mR &&
     64 ≤ (2 * m₁) ^ 2 + (2 * m₂) ^ 2 + (2 * m₃) ^ 2 + (2 * mb) ^ 2 +
       16 * (m₁ + m₂ + m₃) - 16 * mb - 32 * mR -
       (((2 * mR + 32 + 2 * mb - 2 * (m₁ + m₂ + m₃)) % 8) *
         (8 - (2 * mR + 32 + 2 * mb - 2 * (m₁ + m₂ + m₃)) % 8)) -
       (((2 * mR) % 8) * (8 - (2 * mR) % 8))) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨hm₁, h12⟩, h23⟩, hm₃⟩, hmb⟩, h1⟩, h2⟩, h3⟩, hge⟩
  simp only [tripleFlipCheck, hcond, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at he
  exact ⟨he.1.1.1.1, he.1.1.1.2, he.1.1.2, he.1.2, he.2⟩

private lemma mod8_triple_flip_case (d1 d2 dq : ZMod 2)
    (h : (8 : ℤ) ∣ (2 + 10 * sgn d1 + 10 * sgn d2 + 12 * sgn (d1 + d2) + 6 * sgn dq)) :
    sgnR (dq + (d1 + d2)) = 1 := by
  rcases zmod2_cases d1 with rfl | rfl <;>
  rcases zmod2_cases d2 with rfl | rfl <;>
  rcases zmod2_cases dq with rfl | rfl <;>
  simp only [add_zero, zero_add, zmod2_add_self, sgn_zero, sgn_one, sgnR_zero, sgnR_one] at h ⊢ <;>
  omega

set_option maxHeartbeats 800000 in
/-- **Constant-2-Flat Triple-Flip Bent Even-Lattice Elimination**:
    For every bent `B : Vec 6 → ZMod 2` (`W B 0 = 8`), every affine 2-flat
    `F₄ = {x₀, p₁, p₂, p₃} ⊆ B⁻¹(0)` (`p₁ + p₂ + p₃ = x₀`, pairwise distinct), and every
    even-integer `w ∈ 𝒫_3(8, 8) ∩ (2ℤ)⁶⁴` sign-compatible with `B ⊕ 1_{p₁, p₂, p₃}`:
      `448 < ∑ z, (8² - (w z)²)`. -/
theorem e9_triple_flip_flat_even_lattice
    (B : Vec 6 → ZMod 2) (hB : IsBent (m := 3) B) (hB0 : W B 0 = 8)
    (x₀ p₁ p₂ p₃ : Vec 6)
    (hflat : p₁ + p₂ + p₃ = x₀)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    (hx1 : x₀ ≠ p₁) (hx2 : x₀ ≠ p₂) (hx3 : x₀ ≠ p₃)
    (hBx₀ : B x₀ = 0) (hBp₁ : B p₁ = 0) (hBp₂ : B p₂ = 0) (hBp₃ : B p₃ = 0)
    (w : Vec 6 → ℝ) (hwP : InPolytope 3 8 8 w) (heven : IsEvenInt w)
    (hwS : HasSign (fun z => B z + (if z = p₁ ∨ z = p₂ ∨ z = p₃ then 1 else 0)) w) :
    448 < ∑ z : Vec 6, ((8 : ℝ) ^ 2 - (w z) ^ 2) := by
  classical
  -- Step 0: If ANY `w pᵢ = 0`, reduce directly to `e9_double_flip_even_lattice`!
  by_cases hwp₁ : w p₁ = 0
  · apply e9_double_flip_even_lattice B hB hB0 p₂ p₃ h23 hBp₂ hBp₃ w hwP heven
    intro z
    by_cases hz1 : z = p₁
    · subst hz1; rw [hwp₁, mul_zero]
    · have := hwS z
      have heq : (B z + if z = p₁ ∨ z = p₂ ∨ z = p₃ then 1 else 0) =
          (B z + (if z = p₂ then 1 else 0) + (if z = p₃ then 1 else 0)) := by
        by_cases hz2 : z = p₂
        · subst hz2; simp [hz1, h23]
        · by_cases hz3 : z = p₃
          · subst hz3; simp [hz1, hz2]
          · simp [hz1, hz2, hz3]
      dsimp only; rw [← heq]; exact this
  by_cases hwp₂ : w p₂ = 0
  · apply e9_double_flip_even_lattice B hB hB0 p₁ p₃ h13 hBp₁ hBp₃ w hwP heven
    intro z
    by_cases hz2 : z = p₂
    · subst hz2; rw [hwp₂, mul_zero]
    · have := hwS z
      have heq : (B z + if z = p₁ ∨ z = p₂ ∨ z = p₃ then 1 else 0) =
          (B z + (if z = p₁ then 1 else 0) + (if z = p₃ then 1 else 0)) := by
        by_cases hz1 : z = p₁
        · subst hz1; simp [hz2, h13]
        · by_cases hz3 : z = p₃
          · subst hz3; simp [hz1, hz2]
          · simp [hz1, hz2, hz3]
      dsimp only; rw [← heq]; exact this
  by_cases hwp₃ : w p₃ = 0
  · apply e9_double_flip_even_lattice B hB hB0 p₁ p₂ h12 hBp₁ hBp₂ w hwP heven
    intro z
    by_cases hz3 : z = p₃
    · subst hz3; rw [hwp₃, mul_zero]
    · have := hwS z
      have heq : (B z + if z = p₁ ∨ z = p₂ ∨ z = p₃ then 1 else 0) =
          (B z + (if z = p₁ then 1 else 0) + (if z = p₂ then 1 else 0)) := by
        by_cases hz1 : z = p₁
        · subst hz1; simp [hz3, h12]
        · by_cases hz2 : z = p₂
          · subst hz2; simp [hz1, hz3]
          · simp [hz1, hz2, hz3]
      dsimp only; rw [← heq]; exact this
  -- Step 1: WLOG sort `(p₁, p₂, p₃)` so `|w p₁| ≤ |w p₂| ≤ |w p₃|`!
  suffices hsorted : ∀ (q₁ q₂ q₃ : Vec 6),
      q₁ + q₂ + q₃ = x₀ →
      q₁ ≠ q₂ → q₁ ≠ q₃ → q₂ ≠ q₃ →
      x₀ ≠ q₁ → x₀ ≠ q₂ → x₀ ≠ q₃ →
      B q₁ = 0 → B q₂ = 0 → B q₃ = 0 →
      w q₁ ≠ 0 → w q₂ ≠ 0 → w q₃ ≠ 0 →
      |w q₁| ≤ |w q₂| → |w q₂| ≤ |w q₃| →
      HasSign (fun z => B z + (if z = q₁ ∨ z = q₂ ∨ z = q₃ then 1 else 0)) w →
      448 < ∑ z : Vec 6, ((8 : ℝ) ^ 2 - (w z) ^ 2) by
    have hperm : ∀ (q₁ q₂ q₃ : Vec 6),
        ({q₁, q₂, q₃} : Finset (Vec 6)) = {p₁, p₂, p₃} →
        HasSign (fun z => B z + (if z = q₁ ∨ z = q₂ ∨ z = q₃ then 1 else 0)) w := fun q₁ q₂ q₃ hset z => by
      have hiff : (z = q₁ ∨ z = q₂ ∨ z = q₃) ↔ (z = p₁ ∨ z = p₂ ∨ z = p₃) := by
        have := Finset.ext_iff.mp hset z
        simpa [Finset.mem_insert, Finset.mem_singleton] using this
      simpa [hiff] using hwS z
    by_cases h12le : |w p₁| ≤ |w p₂|
    · by_cases h23le : |w p₂| ≤ |w p₃|
      · exact hsorted p₁ p₂ p₃ hflat h12 h13 h23 hx1 hx2 hx3 hBp₁ hBp₂ hBp₃ hwp₁ hwp₂ hwp₃ h12le h23le hwS
      · by_cases h13le : |w p₁| ≤ |w p₃|
        · exact hsorted p₁ p₃ p₂ (by rw [← hflat]; abel) h13 h12 h23.symm hx1 hx3 hx2 hBp₁ hBp₃ hBp₂
            hwp₁ hwp₃ hwp₂ h13le (le_of_not_ge h23le) (hperm p₁ p₃ p₂ (by ext z; simp [or_comm]))
        · exact hsorted p₃ p₁ p₂ (by rw [← hflat]; abel) h13.symm h23.symm h12 hx3 hx1 hx2 hBp₃ hBp₁ hBp₂
            hwp₃ hwp₁ hwp₂ (le_of_not_ge h13le) h12le (hperm p₃ p₁ p₂ (by ext z; simp [or_comm, or_left_comm]))
    · by_cases h13le : |w p₁| ≤ |w p₃|
      · exact hsorted p₂ p₁ p₃ (by rw [← hflat]; abel) h12.symm h23 h13 hx2 hx1 hx3 hBp₂ hBp₁ hBp₃
          hwp₂ hwp₁ hwp₃ (le_of_not_ge h12le) h13le (hperm p₂ p₁ p₃ (by ext z; simp [or_left_comm]))
      · by_cases h23le : |w p₂| ≤ |w p₃|
        · exact hsorted p₂ p₃ p₁ (by rw [← hflat]; abel) h23 h12.symm h13.symm hx2 hx3 hx1 hBp₂ hBp₃ hBp₁
            hwp₂ hwp₃ hwp₁ h23le (le_of_not_ge h13le) (hperm p₂ p₃ p₁ (by ext z; simp [or_comm, or_left_comm]))
        · exact hsorted p₃ p₂ p₁ (by rw [← hflat]; abel) h23.symm h13.symm h12.symm hx3 hx2 hx1 hBp₃ hBp₂ hBp₁
            hwp₃ hwp₂ hwp₁ (le_of_not_ge h23le) (le_of_not_ge h12le)
            (hperm p₃ p₂ p₁ (by ext z; simp [or_comm, or_left_comm]))
  clear hflat h12 h13 h23 hx1 hx2 hx3 hBp₁ hBp₂ hBp₃ hwp₁ hwp₂ hwp₃ hwS
  intro p₁ p₂ p₃ hflat h12 h13 h23 hx1 hx2 hx3 hBp₁ hBp₂ hBp₃ hwp₁ hwp₂ hwp₃ ha12 ha23 hwS
  -- Set up the partition `Vec 6 = E₀* ⊔ {x₀, p₁, p₂, p₃} ⊔ E₁`!
  let F₄ : Finset (Vec 6) := {x₀, p₁, p₂, p₃}
  have hF₄_card : F₄.card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton] <;> simp [hx1, hx2, hx3, h12, h13, h23]
  let E₁ : Finset (Vec 6) := Finset.univ.filter (fun z => B z = 1)
  let E₀ : Finset (Vec 6) := (Finset.univ.filter (fun z => B z = 0)) \ F₄
  have hE₁_card : E₁.card = 28 := by
    have hwt := W_zero_eq B; rw [hB0] at hwt; norm_num at hwt
    have : (E₁.card : ℤ) = (wt B : ℤ) := rfl; omega
  have hF₄_sub : F₄ ⊆ Finset.univ.filter (fun z => B z = 0) := by
    intro z hz
    simp only [F₄, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> simp [hBx₀, hBp₁, hBp₂, hBp₃]
  have hE₀_card : E₀.card = 32 := by
    have h01 : (Finset.univ.filter (fun z : Vec 6 => B z = 0)).card + E₁.card = 64 := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Vec 6)))
        (p := fun z => B z = 0)
      have hne : Finset.univ.filter (fun z : Vec 6 => ¬B z = 0) = E₁ := by
        ext z; simp only [E₁, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases zmod2_cases (B z) with h1 | h1 <;> simp [h1]
      rw [hne, Finset.card_univ, card_vec] at h; norm_num at h; exact h
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hF₄_sub, hF₄_card]; omega
  have hpart : ∀ f : Vec 6 → ℝ,
      ∑ z : Vec 6, f z = (∑ z ∈ E₀, f z) + f x₀ + f p₁ + f p₂ + f p₃ + (∑ z ∈ E₁, f z) := by
    intro f
    have h01 : ∑ z : Vec 6, f z =
        (∑ z ∈ Finset.univ.filter (fun z => B z = 0), f z) + (∑ z ∈ E₁, f z) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z => B z = 0) f]
      congr 2; ext z; simp only [E₁, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases zmod2_cases (B z) with h1 | h1 <;> simp [h1]
    have hsd : ∑ z ∈ Finset.univ.filter (fun z => B z = 0), f z =
        (∑ z ∈ E₀, f z) + (∑ z ∈ F₄, f z) := (Finset.sum_sdiff hF₄_sub).symm
    have hF₄_sum : ∑ z ∈ F₄, f z = f x₀ + f p₁ + f p₂ + f p₃ := by
      simp only [F₄]
      rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
      · ring
      all_goals simp [hx1, hx2, hx3, h12, h13, h23]
    linarith
  have hw_x₀ : w x₀ = |w x₀| := by
    have hs := abs_eq_sgnR_mul_of_hasSign hwS x₀
    have hne : ¬(x₀ = p₁ ∨ x₀ = p₂ ∨ x₀ = p₃) := by simp [hx1, hx2, hx3]
    simp only [hBx₀, if_neg hne, add_zero, sgnR_zero, one_mul] at hs; exact hs.symm
  have hw_p₁ : w p₁ = -|w p₁| := by
    have hs := abs_eq_sgnR_mul_of_hasSign hwS p₁
    simp only [hBp₁, true_or, ↓reduceIte, zero_add, sgnR_one] at hs; linarith
  have hw_p₂ : w p₂ = -|w p₂| := by
    have hs := abs_eq_sgnR_mul_of_hasSign hwS p₂
    simp only [hBp₂, or_true, true_or, ↓reduceIte, zero_add, sgnR_one] at hs; linarith
  have hw_p₃ : w p₃ = -|w p₃| := by
    have hs := abs_eq_sgnR_mul_of_hasSign hwS p₃
    simp only [hBp₃, or_true, ↓reduceIte, zero_add, sgnR_one] at hs; linarith
  have hw_E₀ : ∀ z ∈ E₀, w z = |w z| := fun z hz => by
    have hBz : B z = 0 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hz).1).2
    have hnot : z ∉ F₄ := (Finset.mem_sdiff.mp hz).2
    have hne : ¬(z = p₁ ∨ z = p₂ ∨ z = p₃) := fun h => hnot (by simp [F₄, h])
    have hs := abs_eq_sgnR_mul_of_hasSign hwS z
    simp only [hBz, if_neg hne, add_zero, sgnR_zero, one_mul] at hs; exact hs.symm
  have hw_E₁ : ∀ z ∈ E₁, w z = -|w z| := fun z hz => by
    have hBz : B z = 1 := (Finset.mem_filter.mp hz).2
    have hne : ¬(z = p₁ ∨ z = p₂ ∨ z = p₃) := by
      rintro (rfl | rfl | rfl)
      · rw [hBp₁] at hBz; exact (by decide : (0 : ZMod 2) ≠ 1) hBz
      · rw [hBp₂] at hBz; exact (by decide : (0 : ZMod 2) ≠ 1) hBz
      · rw [hBp₃] at hBz; exact (by decide : (0 : ZMod 2) ≠ 1) hBz
    have hs := abs_eq_sgnR_mul_of_hasSign hwS z
    simp only [hBz, if_neg hne, add_zero, sgnR_one] at hs; linarith
  let a₁ := |w p₁|; let a₂ := |w p₂|; let a₃ := |w p₃|; let b := |w x₀|
  let R₀ : ℝ := ∑ z ∈ E₀, (8 - |w z|)
  let R₁ : ℝ := ∑ z ∈ E₁, (8 - |w z|)
  -- Zero-sum equation: `R₀ - R₁ = 32 - (a₁ + a₂ + a₃) + b`!
  have hR₀_eq : R₀ - R₁ = 32 - (a₁ + a₂ + a₃) + b := by
    have h0 := hwP.2.1
    rw [hpart w, Finset.sum_congr rfl hw_E₀, hw_x₀, hw_p₁, hw_p₂, hw_p₃,
      Finset.sum_congr rfl hw_E₁, Finset.sum_neg_distrib] at h0
    have hA₀ : ∑ z ∈ E₀, |w z| = 256 - R₀ := by
      simp only [R₀, Finset.sum_sub_distrib, Finset.sum_const, hE₀_card, nsmul_eq_mul]; norm_num
    have hA₁ : ∑ z ∈ E₁, |w z| = 224 - R₁ := by
      simp only [R₁, Finset.sum_sub_distrib, Finset.sum_const, hE₁_card, nsmul_eq_mul]; norm_num
    linarith
  -- Subspace `V₂ = {0, p₁+x₀, p₂+x₀, p₃+x₀}` and dual annihilator `V₂^⊥`!
  let v₁ := p₁ + x₀; let v₂ := p₂ + x₀; let v₃ := p₃ + x₀
  have hv3_eq : v₁ + v₂ = v₃ := by
    simp only [v₁, v₂, v₃]
    calc p₁ + x₀ + (p₂ + x₀) = (p₁ + p₂) + (x₀ + x₀) := by abel
      _ = p₁ + p₂ := by rw [vec_add_self, add_zero]
      _ = (p₁ + p₂) + (p₃ + p₃) := by rw [vec_add_self, add_zero]
      _ = p₃ + (p₁ + p₂ + p₃) := by abel
      _ = p₃ + x₀ := by rw [hflat]
  have hF₄_eq_V₂ : ∀ z : Vec 6, z ∈ F₄ ↔ z = x₀ ∨ z = x₀ + v₁ ∨ z = x₀ + v₂ ∨ z = x₀ + v₃ := fun z => by
    have h1 : x₀ + v₁ = p₁ := by simp only [v₁]; abel_nf; simp [two_smul, vec_add_self]
    have h2 : x₀ + v₂ = p₂ := by simp only [v₂]; abel_nf; simp [two_smul, vec_add_self]
    have h3 : x₀ + v₃ = p₃ := by simp only [v₃]; abel_nf; simp [two_smul, vec_add_self]
    rw [h1, h2, h3]; simp [F₄]
  let V₂p : Finset (Vec 6) := Finset.univ.filter (fun ω => dotProduct ω v₁ = 0 ∧ dotProduct ω v₂ = 0)
  have hV₂p_v3 : ∀ ω ∈ V₂p, dotProduct ω v₃ = 0 := fun ω hω => by
    have h := (Finset.mem_filter.mp hω).2
    rw [← hv3_eq, dotProduct_add, h.1, h.2, add_zero]
  have hwalsh_F₄ : ∀ ω : Vec 6,
      walshR (fun z => if z ∈ F₄ then (1 : ℝ) else 0) ω =
        if ω ∈ V₂p then 4 * sgnR (dotProduct ω x₀) else 0 := by
    intro ω
    have hsum : walshR (fun z => if z ∈ F₄ then (1 : ℝ) else 0) ω =
        ∑ z ∈ F₄, sgnR (dotProduct ω z) := by
      simp only [walshR, ite_mul, one_mul, zero_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hsum]
    simp only [F₄]
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · have hp1 : p₁ = x₀ + v₁ := by simp only [v₁]; abel_nf; simp [two_smul, vec_add_self]
      have hp2 : p₂ = x₀ + v₂ := by simp only [v₂]; abel_nf; simp [two_smul, vec_add_self]
      have hp3 : p₃ = x₀ + v₃ := by simp only [v₃]; abel_nf; simp [two_smul, vec_add_self]
      have hd1 : dotProduct ω p₁ = dotProduct ω x₀ + dotProduct ω v₁ := by rw [hp1, dotProduct_add]
      have hd2 : dotProduct ω p₂ = dotProduct ω x₀ + dotProduct ω v₂ := by rw [hp2, dotProduct_add]
      have hd3 : dotProduct ω p₃ = dotProduct ω x₀ + (dotProduct ω v₁ + dotProduct ω v₂) := by
        rw [hp3, ← hv3_eq, dotProduct_add, dotProduct_add]
      rw [hd1, hd2, hd3, sgnR_add, sgnR_add, sgnR_add, sgnR_add]
      by_cases hmem : ω ∈ V₂p
      · rw [if_pos hmem]
        have h := (Finset.mem_filter.mp hmem).2
        rw [h.1, h.2, sgnR_zero]; ring
      · rw [if_neg hmem]
        simp only [V₂p, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or] at hmem
        rcases zmod2_cases (dotProduct ω v₁) with h1 | h1 <;>
        rcases zmod2_cases (dotProduct ω v₂) with h2 | h2
        · exfalso; rcases hmem with hn | hn <;> [exact hn h1; exact hn h2]
        all_goals (rw [h1, h2]; simp [sgnR_zero, sgnR_one])
    all_goals simp [hx1, hx2, hx3, h12, h13, h23]
  have hV₂p_card : V₂p.card = 16 := by
    have hP := parsevalR (fun z : Vec 6 => if z ∈ F₄ then (1 : ℝ) else 0)
    have hsq : ∑ z : Vec 6, (if z ∈ F₄ then (1 : ℝ) else 0) ^ 2 = 4 := by
      have hpt : ∀ z : Vec 6, (if z ∈ F₄ then (1 : ℝ) else 0) ^ 2 = if z ∈ F₄ then 1 else 0 := fun z => by
        split_ifs <;> norm_num
      simp_rw [hpt, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter,
        Finset.univ_inter, Finset.sum_const, hF₄_card, nsmul_eq_mul]; norm_num
    have hlw : ∑ ω : Vec 6, (walshR (fun z => if z ∈ F₄ then (1 : ℝ) else 0) ω) ^ 2 = 16 * (V₂p.card : ℝ) := by
      have hpt : ∀ ω : Vec 6, (walshR (fun z => if z ∈ F₄ then (1 : ℝ) else 0) ω) ^ 2 =
          if ω ∈ V₂p then 16 else 0 := fun ω => by
        rw [hwalsh_F₄ ω]; split_ifs
        · rw [mul_pow, sgnR_sq]; norm_num
        · norm_num
      simp_rw [hpt, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter,
        Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]; ring
    rw [hlw, hsq] at hP; norm_num at hP
    have : (V₂p.card : ℝ) = 16 := by linarith
    exact_mod_cast this
  -- Exact counts of `S₁₆ = {ω ∈ V₂p : sgn(ω·x₀) * W B ω = -8}` (card 4) and `S₁₀ = {ω ∉ V₂p : sgn(ω·x₀) * W B ω = +8}` (card 24)!
  let S16 : Finset (Vec 6) := V₂p.filter (fun ω => sgn (dotProduct ω x₀) * W B ω = -8)
  let S10 : Finset (Vec 6) := (Finset.univ \ V₂p).filter (fun ω => sgn (dotProduct ω x₀) * W B ω = 8)
  have hsum_V₂p : ∑ ω ∈ V₂p, sgn (dotProduct ω x₀) * W B ω = 64 := by
    have hpl := sum_walshR_mul (fun z : Vec 6 => if z ∈ F₄ then (1 : ℝ) else 0) (fun z => sgnR (B z))
    simp_rw [hwalsh_F₄, walshR_sgn] at hpl
    have hL : ∑ ω : Vec 6, (if ω ∈ V₂p then 4 * sgnR (dotProduct ω x₀) else 0) * (W B ω : ℝ) =
        4 * ∑ ω ∈ V₂p, sgnR (dotProduct ω x₀) * (W B ω : ℝ) := by
      simp_rw [ite_mul, zero_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.filter_mem_eq_inter, Finset.univ_inter, mul_assoc, ← Finset.mul_sum]
    have hR : ∑ z : Vec 6, (if z ∈ F₄ then (1 : ℝ) else 0) * sgnR (B z) = 4 := by
      simp_rw [ite_mul, one_mul, zero_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
      have h1 : ∀ z ∈ F₄, sgnR (B z) = 1 := fun z hz => by
        have := (Finset.mem_filter.mp (hF₄_sub hz)).2; rw [this, sgnR_zero]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, hF₄_card, nsmul_eq_mul]; norm_num
    rw [hL, hR] at hpl; norm_num at hpl
    have hR2 : ((∑ ω ∈ V₂p, sgn (dotProduct ω x₀) * W B ω : ℤ) : ℝ) = 64 := by
      push_cast; change ∑ ω ∈ V₂p, sgnR (dotProduct ω x₀) * (W B ω : ℝ) = 64; linarith
    exact_mod_cast hR2
  have hS16_card : S16.card = 4 := by
    have hpt : ∀ ω ∈ V₂p, sgn (dotProduct ω x₀) * W B ω =
        if sgn (dotProduct ω x₀) * W B ω = -8 then -8 else 8 := fun ω _ => by
      have habs : |sgn (dotProduct ω x₀) * W B ω| = 8 := by
        rw [abs_mul, abs_sgn, one_mul]; simpa using hB ω
      rcases eq_or_eq_neg_of_abs_eq habs with hp | hn
      · rw [if_neg (by omega), hp]
      · rw [if_pos hn, hn]
    rw [Finset.sum_congr rfl hpt, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul] at hsum_V₂p
    have hcomp := Finset.card_filter_add_card_filter_not (s := V₂p)
      (p := fun ω => sgn (dotProduct ω x₀) * W B ω = -8)
    rw [hV₂p_card] at hcomp; change S16.card + _ = 16 at hcomp
    change (S16.card : ℤ) * (-8) + _ = 64 at hsum_V₂p; omega
  have hS10_card : S10.card = 24 := by
    have hsum_all : ∑ ω : Vec 6, sgn (dotProduct ω x₀) * W B ω = 64 := by
      have hinv := walsh_walsh (fun z => sgn (B z)) x₀
      have hcomm : ∑ ω : Vec 6, sgn (dotProduct ω x₀) * W B ω =
          walsh (walsh (fun z => sgn (B z))) x₀ :=
        Finset.sum_congr rfl fun ω _ => by rw [dotProduct_comm_vec, mul_comm]; rfl
      rw [hcomm, hinv, hBx₀, sgn_zero]; norm_num
    have hsum_out : ∑ ω ∈ Finset.univ \ V₂p, sgn (dotProduct ω x₀) * W B ω = 0 := by
      have hsd := Finset.sum_sdiff (Finset.subset_univ V₂p) (f := fun ω => sgn (dotProduct ω x₀) * W B ω)
      linarith
    have hpt : ∀ ω ∈ Finset.univ \ V₂p, sgn (dotProduct ω x₀) * W B ω =
        if sgn (dotProduct ω x₀) * W B ω = 8 then 8 else -8 := fun ω _ => by
      have habs : |sgn (dotProduct ω x₀) * W B ω| = 8 := by
        rw [abs_mul, abs_sgn, one_mul]; simpa using hB ω
      rcases eq_or_eq_neg_of_abs_eq habs with hp | hn
      · rw [if_pos hp, hp]
      · rw [if_neg (by omega), hn]
    rw [Finset.sum_congr rfl hpt, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul] at hsum_out
    have hcard_out : (Finset.univ \ V₂p).card = 48 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ V₂p), Finset.card_univ, card_vec, hV₂p_card]; norm_num
    have hcomp := Finset.card_filter_add_card_filter_not (s := Finset.univ \ V₂p)
      (p := fun ω => sgn (dotProduct ω x₀) * W B ω = 8)
    rw [hcard_out] at hcomp; change S10.card + _ = 48 at hcomp
    change (S10.card : ℤ) * 8 + _ = 0 at hsum_out; omega
  -- Inequality (1): 28-frequency dual `m16 z := sgnR (B z) + 8*δ_{x₀} - 4*1_{F₄}`!
  let m16 : Vec 6 → ℝ := fun z =>
    sgnR (B z) + (if z = x₀ then 8 else 0) - (if z ∈ F₄ then 4 else 0)
  have hwalsh_m16 : ∀ ω : Vec 6,
      walshR m16 ω = if ω ∈ S10 ∪ S16 then 2 * (W B ω : ℝ) else 0 := by
    intro ω
    have hm16_w : walshR m16 ω =
        (W B ω : ℝ) + 8 * sgnR (dotProduct ω x₀) -
          4 * (if ω ∈ V₂p then 4 * sgnR (dotProduct ω x₀) else 0) := by
      have h1 : walshR (fun z : Vec 6 => if z = x₀ then (8 : ℝ) else 0) ω =
          8 * sgnR (dotProduct ω x₀) := by
        simp [walshR]
      have h2 : walshR (fun z : Vec 6 => if z ∈ F₄ then (4 : ℝ) else 0) ω =
          4 * walshR (fun z : Vec 6 => if z ∈ F₄ then (1 : ℝ) else 0) ω := by
        rw [← walshR_smul]; congr 1; ext z; split_ifs <;> ring
      rw [show m16 = fun z => (sgnR (B z) + (if z = x₀ then 8 else 0)) - (if z ∈ F₄ then 4 else 0) from rfl,
        walshR_sub, walshR_add, walshR_sgn, h1, h2, hwalsh_F₄]
    rw [hm16_w]
    have habs : |sgn (dotProduct ω x₀) * W B ω| = 8 := by
      rw [abs_mul, abs_sgn, one_mul]; simpa using hB ω
    have hsq := sgn_mul_self (dotProduct ω x₀)
    by_cases hV : ω ∈ V₂p
    · rw [if_pos hV]
      rcases eq_or_eq_neg_of_abs_eq habs with hp | hn
      · have hnot : ω ∉ S10 ∪ S16 := by simp [S10, S16, hV, hp]
        rw [if_neg hnot]
        have hW : (W B ω : ℝ) = 8 * sgnR (dotProduct ω x₀) := by
          have : W B ω = 8 * sgn (dotProduct ω x₀) := by linear_combination sgn (dotProduct ω x₀) * hp - W B ω * hsq
          have hC : ((W B ω : ℤ) : ℝ) = ((8 * sgn (dotProduct ω x₀) : ℤ) : ℝ) := by exact_mod_cast this
          simpa [sgnR] using hC
        rw [hW]; ring
      · have hmem : ω ∈ S10 ∪ S16 := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hV, hn⟩)
        rw [if_pos hmem]
        have hW : (W B ω : ℝ) = -8 * sgnR (dotProduct ω x₀) := by
          have : W B ω = -8 * sgn (dotProduct ω x₀) := by linear_combination sgn (dotProduct ω x₀) * hn - W B ω * hsq
          have hC : ((W B ω : ℤ) : ℝ) = ((-8 * sgn (dotProduct ω x₀) : ℤ) : ℝ) := by exact_mod_cast this
          simpa [sgnR] using hC
        rw [hW]; ring
    · rw [if_neg hV]
      rcases eq_or_eq_neg_of_abs_eq habs with hp | hn
      · have hmem : ω ∈ S10 ∪ S16 := Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hV⟩, hp⟩)
        rw [if_pos hmem]
        have hW : (W B ω : ℝ) = 8 * sgnR (dotProduct ω x₀) := by
          have : W B ω = 8 * sgn (dotProduct ω x₀) := by linear_combination sgn (dotProduct ω x₀) * hp - W B ω * hsq
          have hC : ((W B ω : ℤ) : ℝ) = ((8 * sgn (dotProduct ω x₀) : ℤ) : ℝ) := by exact_mod_cast this
          simpa [sgnR] using hC
        rw [hW]; ring
      · have hnot : ω ∉ S10 ∪ S16 := by simp [S10, S16, hV, hn]
        rw [if_neg hnot]
        have hW : (W B ω : ℝ) = -8 * sgnR (dotProduct ω x₀) := by
          have : W B ω = -8 * sgn (dotProduct ω x₀) := by linear_combination sgn (dotProduct ω x₀) * hn - W B ω * hsq
          have hC : ((W B ω : ℤ) : ℝ) = ((-8 * sgn (dotProduct ω x₀) : ℤ) : ℝ) := by exact_mod_cast this
          simpa [sgnR] using hC
        rw [hW]; ring
  have h0_not_S1016 : (0 : Vec 6) ∉ S10 ∪ S16 := by
    have h0V : (0 : Vec 6) ∈ V₂p := by simp [V₂p]
    simp [S10, S16, h0V, hB0, sgn_zero]
  have hS1016_card : (S10 ∪ S16).card = 28 := by
    have hdisj : Disjoint S10 S16 := Finset.disjoint_left.mpr fun ω h1 h2 =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
    rw [Finset.card_union_of_disjoint hdisj, hS10_card, hS16_card]
  have hm16_eval : ∑ z : Vec 6, m16 z * w z = 5 * b + 3 * (a₁ + a₂ + a₃) + 480 - R₀ - R₁ := by
    rw [hpart (fun z => m16 z * w z)]
    have hE₀_s : ∑ z ∈ E₀, m16 z * w z = 256 - R₀ := by
      have h1 : ∑ z ∈ E₀, m16 z * w z = ∑ z ∈ E₀, |w z| := Finset.sum_congr rfl fun z hz => by
        have hBz : B z = 0 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hz).1).2
        have hnotF : z ∉ F₄ := (Finset.mem_sdiff.mp hz).2
        have hzx : z ≠ x₀ := fun h => hnotF (by simp [F₄, h])
        conv_lhs => rw [hw_E₀ z hz]
        simp only [m16, hBz, sgnR_zero, if_neg hzx, if_neg hnotF]; ring
      rw [h1]; simp only [R₀, Finset.sum_sub_distrib, Finset.sum_const, hE₀_card, nsmul_eq_mul]; norm_num
    have hE₁_s : ∑ z ∈ E₁, m16 z * w z = 224 - R₁ := by
      have h1 : ∑ z ∈ E₁, m16 z * w z = ∑ z ∈ E₁, |w z| := Finset.sum_congr rfl fun z hz => by
        have hBz : B z = 1 := (Finset.mem_filter.mp hz).2
        have hnotF : z ∉ F₄ := fun h => by
          have := (Finset.mem_filter.mp (hF₄_sub h)).2; rw [hBz] at this; exact (by decide : (1 : ZMod 2) ≠ 0) this
        have hzx : z ≠ x₀ := fun h => hnotF (by simp [F₄, h])
        conv_lhs => rw [hw_E₁ z hz]
        simp only [m16, hBz, sgnR_one, if_neg hzx, if_neg hnotF]; ring
      rw [h1]; simp only [R₁, Finset.sum_sub_distrib, Finset.sum_const, hE₁_card, nsmul_eq_mul]; norm_num
    have hx₀_s : m16 x₀ * w x₀ = 5 * b := by
      rw [hw_x₀]; simp only [m16, hBx₀, sgnR_zero, ↓reduceIte, show x₀ ∈ F₄ by simp [F₄], b]; ring
    have hp₁_s : m16 p₁ * w p₁ = 3 * a₁ := by
      rw [hw_p₁]; simp only [m16, hBp₁, sgnR_zero, if_neg hx1.symm, show p₁ ∈ F₄ by simp [F₄], ↓reduceIte, a₁]; ring
    have hp₂_s : m16 p₂ * w p₂ = 3 * a₂ := by
      rw [hw_p₂]; simp only [m16, hBp₂, sgnR_zero, if_neg hx2.symm, show p₂ ∈ F₄ by simp [F₄], ↓reduceIte, a₂]; ring
    have hp₃_s : m16 p₃ * w p₃ = 3 * a₃ := by
      rw [hw_p₃]; simp only [m16, hBp₃, sgnR_zero, if_neg hx3.symm, show p₃ ∈ F₄ by simp [F₄], ↓reduceIte, a₃]; ring
    rw [hE₀_s, hE₁_s, hx₀_s, hp₁_s, hp₂_s, hp₃_s]; ring
  have hm16_pl : ∑ z : Vec 6, m16 z * w z ≤ 504 := by
    have hpl := sum_walshR_mul m16 w
    have hle : ∑ ω : Vec 6, walshR m16 ω * walshR w ω ≤ 64 * 504 := by
      have hpt : ∀ ω : Vec 6, walshR m16 ω * walshR w ω ≤ if ω ∈ S10 ∪ S16 then 16 * 72 else 0 := fun ω => by
        rw [hwalsh_m16 ω]
        split_ifs with hmem
        · have hω0 : ω ≠ 0 := fun h => h0_not_S1016 (h ▸ hmem)
          have hWB8 : |(W B ω : ℝ)| = 8 := by exact_mod_cast (by simpa using hB ω : |W B ω| = 8)
          have hspec : |walshR w ω| ≤ 72 := by
            have := hwP.2.2 ω hω0; norm_num at this; exact this
          calc 2 * (W B ω : ℝ) * walshR w ω ≤ |2 * (W B ω : ℝ) * walshR w ω| := le_abs_self _
            _ = 2 * |(W B ω : ℝ)| * |walshR w ω| := by rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num)]
            _ ≤ 2 * 8 * 72 := by rw [hWB8]; linarith
            _ = 16 * 72 := by norm_num
        · norm_num
      calc ∑ ω : Vec 6, walshR m16 ω * walshR w ω
          ≤ ∑ ω : Vec 6, if ω ∈ S10 ∪ S16 then (16 * 72 : ℝ) else 0 := Finset.sum_le_sum fun ω _ => hpt ω
        _ = (S10 ∪ S16).card * (16 * 72 : ℝ) := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter,
              Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        _ = 64 * 504 := by rw [hS1016_card]; norm_num
    norm_num at hpl; linarith
  have hineq1 : 3 * (a₁ + a₂ + a₃) + 5 * b ≤ 24 + R₀ + R₁ := by linarith [hm16_eval, hm16_pl]
  -- Inequality (2): 4-frequency `V₂`-average dual `h4 z := sbar_B z - 2*1_{F₄} z`!
  let sbar : Vec 6 → ℝ := fun z =>
    (1 / 4 : ℝ) * (sgnR (B z) + sgnR (B (z + v₁)) + sgnR (B (z + v₂)) + sgnR (B (z + v₃)))
  let h4 : Vec 6 → ℝ := fun z => sbar z - if z ∈ F₄ then 2 else 0
  have hwalsh_sbar : ∀ ω : Vec 6, walshR sbar ω = if ω ∈ V₂p then (W B ω : ℝ) else 0 := fun ω => by
    have ht : ∀ v : Vec 6, walshR (fun z => sgnR (B (z + v))) ω = sgnR (dotProduct ω v) * (W B ω : ℝ) := fun v => by
      rw [walshR_translate (fun z => sgnR (B z)) v ω, walshR_sgn]
    have h1 : walshR sbar ω =
        (1 / 4 : ℝ) * (1 + sgnR (dotProduct ω v₁) + sgnR (dotProduct ω v₂) +
          sgnR (dotProduct ω v₃)) * (W B ω : ℝ) := by
      simp only [sbar, walshR_smul, walshR_add, walshR_sgn, ht]; ring
    have hdv3 : dotProduct ω v₃ = dotProduct ω v₁ + dotProduct ω v₂ := by
      rw [← hv3_eq, dotProduct_add]
    rw [h1, hdv3, sgnR_add]
    by_cases hV : ω ∈ V₂p
    · rw [if_pos hV]
      have h := (Finset.mem_filter.mp hV).2; rw [h.1, h.2, sgnR_zero]; ring
    · rw [if_neg hV]
      simp only [V₂p, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or] at hV
      rcases zmod2_cases (dotProduct ω v₁) with a | a <;>
      rcases zmod2_cases (dotProduct ω v₂) with b' | b'
      · exfalso; rcases hV with hn | hn <;> [exact hn a; exact hn b']
      all_goals (rw [a, b']; simp [sgnR_zero, sgnR_one])
  have hwalsh_h4 : ∀ ω : Vec 6, |walshR h4 ω| = if ω ∈ S16 then 16 else 0 := fun ω => by
    have h2 : walshR (fun z : Vec 6 => if z ∈ F₄ then (2 : ℝ) else 0) ω =
        2 * walshR (fun z : Vec 6 => if z ∈ F₄ then (1 : ℝ) else 0) ω := by
      rw [← walshR_smul]; congr 1; ext z; split_ifs <;> ring
    rw [show h4 = fun z => sbar z - (if z ∈ F₄ then 2 else 0) from rfl,
      walshR_sub, hwalsh_sbar, h2, hwalsh_F₄]
    by_cases hV : ω ∈ V₂p
    · rw [if_pos hV, if_pos hV]
      have habs : |sgn (dotProduct ω x₀) * W B ω| = 8 := by
        rw [abs_mul, abs_sgn, one_mul]; simpa using hB ω
      have hsq := sgn_mul_self (dotProduct ω x₀)
      rcases eq_or_eq_neg_of_abs_eq habs with hp | hn
      · rw [if_neg (by simp [S16, hV, hp])]
        have hW : (W B ω : ℝ) = 8 * sgnR (dotProduct ω x₀) := by
          have : W B ω = 8 * sgn (dotProduct ω x₀) := by linear_combination sgn (dotProduct ω x₀) * hp - W B ω * hsq
          have hC : ((W B ω : ℤ) : ℝ) = ((8 * sgn (dotProduct ω x₀) : ℤ) : ℝ) := by exact_mod_cast this
          simpa [sgnR] using hC
        rw [hW]; ring_nf; simp
      · have hmem : ω ∈ S16 := Finset.mem_filter.mpr ⟨hV, hn⟩
        rw [if_pos hmem]
        have hW : (W B ω : ℝ) = -8 * sgnR (dotProduct ω x₀) := by
          have : W B ω = -8 * sgn (dotProduct ω x₀) := by linear_combination sgn (dotProduct ω x₀) * hn - W B ω * hsq
          have hC : ((W B ω : ℤ) : ℝ) = ((-8 * sgn (dotProduct ω x₀) : ℤ) : ℝ) := by exact_mod_cast this
          simpa [sgnR] using hC
        rw [hW]
        have : -8 * sgnR (dotProduct ω x₀) - 2 * (4 * sgnR (dotProduct ω x₀)) =
            -16 * sgnR (dotProduct ω x₀) := by ring
        rw [this, abs_mul, abs_sgnR, mul_one]; norm_num
    · rw [if_neg hV, if_neg hV, if_neg (by simp [S16, hV])]; norm_num
  have hineq2 : a₁ + a₂ + a₃ - b + 24 ≤ R₀ + R₁ := by
    have hpl := sum_walshR_mul h4 w
    have h0_not_S16 : (0 : Vec 6) ∉ S16 := fun h => h0_not_S1016 (Finset.mem_union_right _ h)
    have hpl_ub : ∑ z : Vec 6, h4 z * w z ≤ 72 := by
      have h0w : ∑ ω : Vec 6, walshR h4 ω * walshR w ω =
          ∑ ω ∈ Finset.univ.erase 0, walshR h4 ω * walshR w ω := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), walshR_zero w, hwP.2.1, mul_zero, zero_add]
      have hsum_abs : ∑ ω ∈ Finset.univ.erase (0 : Vec 6), |walshR h4 ω| = 64 := by
        rw [Finset.sum_congr rfl fun ω _ => hwalsh_h4 ω, Finset.sum_ite, Finset.sum_const_zero, add_zero]
        have hf : (Finset.univ.erase (0 : Vec 6)).filter (fun ω => ω ∈ S16) = S16 := by
          ext ω; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
          exact ⟨fun h => h.2, fun h => ⟨fun h0 => h0_not_S16 (h0 ▸ h), h⟩⟩
        rw [hf, Finset.sum_const, hS16_card, nsmul_eq_mul]; norm_num
      have hle : ∑ ω ∈ Finset.univ.erase (0 : Vec 6), walshR h4 ω * walshR w ω ≤ 72 * 64 := by
        rw [← hsum_abs, Finset.mul_sum]
        refine Finset.sum_le_sum fun ω hω => ?_
        have hspec : |walshR w ω| ≤ 72 := by
          have := hwP.2.2 ω (Finset.ne_of_mem_erase hω); norm_num at this; exact this
        calc walshR h4 ω * walshR w ω ≤ |walshR h4 ω * walshR w ω| := le_abs_self _
          _ = |walshR h4 ω| * |walshR w ω| := abs_mul _ _
          _ ≤ |walshR h4 ω| * 72 := mul_le_mul_of_nonneg_left hspec (abs_nonneg _)
          _ = 72 * |walshR h4 ω| := mul_comm _ _
      norm_num at hpl; linarith
    -- Evaluate `∑ z, h4 z * w z` via `∑_{z ∉ F₄} sbar z * sgnR (B z) = 12`!
    have hsbar_F₄ : ∀ z ∈ F₄, sbar z = 1 := fun z hz => by
      have hmem : ∀ u ∈ F₄, B u = 0 := fun u hu => (Finset.mem_filter.mp (hF₄_sub hu)).2
      have hcl : ∀ u ∈ F₄, u + v₁ ∈ F₄ ∧ u + v₂ ∈ F₄ ∧ u + v₃ ∈ F₄ := fun u hu => by
        simp only [hF₄_eq_V₂] at hu ⊢
        rcases hu with rfl | rfl | rfl | rfl
        · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inr rfl))⟩
        · exact ⟨Or.inl (by abel_nf; simp [two_smul, vec_add_self]),
            Or.inr (Or.inr (Or.inr (by rw [← hv3_eq]; abel))),
            Or.inr (Or.inr (Or.inl (by rw [← hv3_eq]; abel_nf; simp [two_smul, vec_add_self])))⟩
        · exact ⟨Or.inr (Or.inr (Or.inr (by rw [← hv3_eq]; abel))),
            Or.inl (by abel_nf; simp [two_smul, vec_add_self]),
            Or.inr (Or.inl (by rw [← hv3_eq]; abel_nf; simp [two_smul, vec_add_self]))⟩
        · exact ⟨Or.inr (Or.inr (Or.inl (by rw [← hv3_eq]; abel_nf; simp [two_smul, vec_add_self]))),
            Or.inr (Or.inl (by rw [← hv3_eq]; abel_nf; simp [two_smul, vec_add_self])),
            Or.inl (by abel_nf; simp [two_smul, vec_add_self])⟩
      rcases hcl z hz with ⟨h1, h2, h3⟩
      simp only [sbar, hmem z hz, hmem _ h1, hmem _ h2, hmem _ h3, sgnR_zero]; norm_num
    have hsbar_bd : ∀ z : Vec 6, |sbar z| ≤ 1 := fun z => by
      simp only [sbar]
      have h1 : |sgnR (B z) + sgnR (B (z + v₁)) + sgnR (B (z + v₂)) + sgnR (B (z + v₃))| ≤ 4 := by
        have ha := abs_add_le (sgnR (B z) + sgnR (B (z + v₁)) + sgnR (B (z + v₂))) (sgnR (B (z + v₃)))
        have hb := abs_add_le (sgnR (B z) + sgnR (B (z + v₁))) (sgnR (B (z + v₂)))
        have hc := abs_add_le (sgnR (B z)) (sgnR (B (z + v₁)))
        simp only [abs_sgnR] at ha hb hc; linarith
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]; linarith
    have hsbar_sum_out : (∑ z ∈ E₀, sbar z * sgnR (B z)) + (∑ z ∈ E₁, sbar z * sgnR (B z)) = 12 := by
      have hpl_s := sum_walshR_mul sbar (fun z => sgnR (B z))
      simp_rw [hwalsh_sbar, walshR_sgn] at hpl_s
      have hL : ∑ ω : Vec 6, (if ω ∈ V₂p then (W B ω : ℝ) else 0) * (W B ω : ℝ) = 1024 := by
        have hpt : ∀ ω : Vec 6, (if ω ∈ V₂p then (W B ω : ℝ) else 0) * (W B ω : ℝ) =
            if ω ∈ V₂p then 64 else 0 := fun ω => by
          split_ifs
          · have : (W B ω) ^ 2 = 64 := by rw [← sq_abs]; have := hB ω; norm_num at this; rw [this]; norm_num
            have hR : (W B ω : ℝ) ^ 2 = 64 := by exact_mod_cast this
            rw [← sq]; exact hR
          · norm_num
        simp_rw [hpt, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter,
          Finset.univ_inter, Finset.sum_const, hV₂p_card, nsmul_eq_mul]; norm_num
      have htot : ∑ z : Vec 6, sbar z * sgnR (B z) = 16 := by rw [hL] at hpl_s; norm_num at hpl_s; linarith
      rw [hpart (fun z => sbar z * sgnR (B z))] at htot
      have hx : sbar x₀ * sgnR (B x₀) = 1 := by rw [hsbar_F₄ x₀ (by simp [F₄]), hBx₀, sgnR_zero]; norm_num
      have h1 : sbar p₁ * sgnR (B p₁) = 1 := by rw [hsbar_F₄ p₁ (by simp [F₄]), hBp₁, sgnR_zero]; norm_num
      have h2 : sbar p₂ * sgnR (B p₂) = 1 := by rw [hsbar_F₄ p₂ (by simp [F₄]), hBp₂, sgnR_zero]; norm_num
      have h3 : sbar p₃ * sgnR (B p₃) = 1 := by rw [hsbar_F₄ p₃ (by simp [F₄]), hBp₃, sgnR_zero]; norm_num
      linarith
    have hpt_out : ∀ z : Vec 6, z ∉ F₄ → sgnR (B z) * w z = |w z| →
        8 * (sbar z * sgnR (B z)) - (8 - |w z|) ≤ h4 z * w z := fun z hnot hs => by
      have heq : h4 z * w z = (sbar z * sgnR (B z)) * |w z| := by
        simp only [h4, if_neg hnot, sub_zero]
        have hsq := sgnR_mul_self (B z)
        rw [← hs]; linear_combination -(sbar z * w z) * hsq
      rw [heq]
      have hle1 : sbar z * sgnR (B z) ≤ 1 := by
        have := abs_le.mp (show |sbar z * sgnR (B z)| ≤ 1 by rw [abs_mul, abs_sgnR, mul_one]; exact hsbar_bd z)
        exact this.2
      have hr_nn : 0 ≤ 8 - |w z| := by linarith only [hwP.1 z]
      nlinarith only [hle1, hr_nn]
    have hE₀_lb : 8 * (∑ z ∈ E₀, sbar z * sgnR (B z)) - R₀ ≤ ∑ z ∈ E₀, h4 z * w z := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun z hz => hpt_out z (Finset.mem_sdiff.mp hz).2 (by
        conv_lhs => rw [hw_E₀ z hz]
        rw [(Finset.mem_filter.mp (Finset.mem_sdiff.mp hz).1).2, sgnR_zero, one_mul])
    have hE₁_lb : 8 * (∑ z ∈ E₁, sbar z * sgnR (B z)) - R₁ ≤ ∑ z ∈ E₁, h4 z * w z := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun z hz => by
        have hBz : B z = 1 := (Finset.mem_filter.mp hz).2
        have hnotF : z ∉ F₄ := fun h => by
          have := (Finset.mem_filter.mp (hF₄_sub h)).2; rw [hBz] at this; exact (by decide : (1 : ZMod 2) ≠ 0) this
        exact hpt_out z hnotF (by
          conv_lhs => rw [hw_E₁ z hz]
          rw [hBz, sgnR_one]; ring)
    have hF₄_eval : h4 x₀ * w x₀ + h4 p₁ * w p₁ + h4 p₂ * w p₂ + h4 p₃ * w p₃ = a₁ + a₂ + a₃ - b := by
      have hx : h4 x₀ * w x₀ = -b := by
        rw [hw_x₀]; simp only [h4, hsbar_F₄ x₀ (by simp [F₄]), show x₀ ∈ F₄ by simp [F₄], ↓reduceIte, b]; ring
      have h1 : h4 p₁ * w p₁ = a₁ := by
        rw [hw_p₁]; simp only [h4, hsbar_F₄ p₁ (by simp [F₄]), show p₁ ∈ F₄ by simp [F₄], ↓reduceIte, a₁]; ring
      have h2 : h4 p₂ * w p₂ = a₂ := by
        rw [hw_p₂]; simp only [h4, hsbar_F₄ p₂ (by simp [F₄]), show p₂ ∈ F₄ by simp [F₄], ↓reduceIte, a₂]; ring
      have h3 : h4 p₃ * w p₃ = a₃ := by
        rw [hw_p₃]; simp only [h4, hsbar_F₄ p₃ (by simp [F₄]), show p₃ ∈ F₄ by simp [F₄], ↓reduceIte, a₃]; ring
      linarith
    rw [hpart (fun z => h4 z * w z)] at hpl_ub
    linarith [hpl_ub, hE₀_lb, hE₁_lb, hsbar_sum_out, hF₄_eval]
  -- Inequality (3): 12-frequency pair dual for `{p₂, p₃}` gives `2*(a₂ + a₃) - 12 ≤ R₁`!
  have hineq3 : 2 * (a₂ + a₃) - 12 ≤ R₁ := by
    let d23 := p₂ + p₃
    have hd23 : d23 ≠ 0 := by
      intro h0; apply h23
      have h1 := congrArg (· + p₃) h0
      simpa [d23, add_assoc, vec_add_self] using h1
    let hpair : Vec 6 → ℝ := fun z =>
      (1 / 2 : ℝ) * (sgnR (B z) + sgnR (B (z + d23))) -
        4 * ((if z = p₂ then (1 : ℝ) else 0) + (if z = p₃ then (1 : ℝ) else 0))
    let S12p : Finset (Vec 6) := Finset.univ.filter (fun ω : Vec 6 =>
      dotProduct ω d23 = 0 ∧ sgn (dotProduct ω p₂) * W B ω = -8)
    have hS12p_card : S12p.card = 12 := bent6_pair_S12_card B hB p₂ p₃ h23 hBp₂ hBp₃
    have h0_not : (0 : Vec 6) ∉ S12p := by simp [S12p, hB0, sgn_zero]
    have hpl_ub : ∑ z : Vec 6, hpair z * w z ≤ 216 := by
      have hwalsh_hpair : ∀ ω : Vec 6, |walshR hpair ω| = if ω ∈ S12p then 16 else 0 := fun ω => by
        have hwh : walshR hpair ω =
            (1 / 2 : ℝ) * (1 + sgnR (dotProduct ω d23)) * ((W B ω : ℝ) - 8 * sgnR (dotProduct ω p₂)) := by
          have h1 : walshR (fun z => sgnR (B z) + sgnR (B (z + d23))) ω =
              (1 + sgnR (dotProduct ω d23)) * (W B ω : ℝ) := by
            rw [walshR_add, walshR_sgn, walshR_translate (fun z => sgnR (B z)) d23 ω, walshR_sgn]; ring
          have h2 : walshR (fun z => (if z = p₂ then (1 : ℝ) else 0) + (if z = p₃ then (1 : ℝ) else 0)) ω =
              (1 + sgnR (dotProduct ω d23)) * sgnR (dotProduct ω p₂) := by
            rw [walshR_add]
            simp only [walshR, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            have hp3_eq : p₃ = p₂ + d23 := by simp only [d23, ← add_assoc, vec_add_self, zero_add]
            rw [hp3_eq, dotProduct_add, sgnR_add]; ring
          rw [show hpair = fun z => (1 / 2 : ℝ) * (sgnR (B z) + sgnR (B (z + d23))) -
              4 * ((if z = p₂ then (1 : ℝ) else 0) + (if z = p₃ then (1 : ℝ) else 0)) from rfl,
            walshR_sub, walshR_smul, walshR_smul, h1, h2]; ring
        rw [hwh]
        rcases zmod2_cases (dotProduct ω d23) with hd0 | hd1
        · rw [hd0, sgnR_zero]
          have habs : |sgn (dotProduct ω p₂) * W B ω| = 8 := by
            rw [abs_mul, abs_sgn, one_mul]; simpa using hB ω
          have hsq := sgn_mul_self (dotProduct ω p₂)
          rcases eq_or_eq_neg_of_abs_eq habs with hp | hn
          · rw [if_neg (by simp [S12p, hd0, hp])]
            have hW : (W B ω : ℝ) = 8 * sgnR (dotProduct ω p₂) := by
              have : W B ω = 8 * sgn (dotProduct ω p₂) := by linear_combination sgn (dotProduct ω p₂) * hp - W B ω * hsq
              have hC : ((W B ω : ℤ) : ℝ) = ((8 * sgn (dotProduct ω p₂) : ℤ) : ℝ) := by exact_mod_cast this
              simpa [sgnR] using hC
            rw [hW]; norm_num
          · have hmem : ω ∈ S12p := Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hd0, hn⟩
            rw [if_pos hmem]
            have hW : (W B ω : ℝ) = -8 * sgnR (dotProduct ω p₂) := by
              have : W B ω = -8 * sgn (dotProduct ω p₂) := by linear_combination sgn (dotProduct ω p₂) * hn - W B ω * hsq
              have hC : ((W B ω : ℤ) : ℝ) = ((-8 * sgn (dotProduct ω p₂) : ℤ) : ℝ) := by exact_mod_cast this
              simpa [sgnR] using hC
            rw [hW]
            have : (1 / 2 : ℝ) * (1 + 1) * (-8 * sgnR (dotProduct ω p₂) - 8 * sgnR (dotProduct ω p₂)) =
                -16 * sgnR (dotProduct ω p₂) := by ring
            rw [this, abs_mul, abs_sgnR, mul_one]; norm_num
        · rw [hd1, sgnR_one, if_neg (by simp [S12p, hd1])]; norm_num
      have hpl := sum_walshR_mul hpair w
      have h0w : ∑ ω : Vec 6, walshR hpair ω * walshR w ω =
          ∑ ω ∈ Finset.univ.erase 0, walshR hpair ω * walshR w ω := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), walshR_zero w, hwP.2.1, mul_zero, zero_add]
      have hsum_abs : ∑ ω ∈ Finset.univ.erase (0 : Vec 6), |walshR hpair ω| = 192 := by
        rw [Finset.sum_congr rfl fun ω _ => hwalsh_hpair ω, Finset.sum_ite, Finset.sum_const_zero, add_zero]
        have hf : (Finset.univ.erase (0 : Vec 6)).filter (fun ω => ω ∈ S12p) = S12p := by
          ext ω; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
          exact ⟨fun h => h.2, fun h => ⟨fun h0 => h0_not (h0 ▸ h), h⟩⟩
        rw [hf, Finset.sum_const, hS12p_card, nsmul_eq_mul]; norm_num
      have hle : ∑ ω ∈ Finset.univ.erase (0 : Vec 6), walshR hpair ω * walshR w ω ≤ 72 * 192 := by
        rw [← hsum_abs, Finset.mul_sum]
        refine Finset.sum_le_sum fun ω hω => ?_
        have hspec : |walshR w ω| ≤ 72 := by
          have := hwP.2.2 ω (Finset.ne_of_mem_erase hω); norm_num at this; exact this
        calc walshR hpair ω * walshR w ω ≤ |walshR hpair ω * walshR w ω| := le_abs_self _
          _ = |walshR hpair ω| * |walshR w ω| := abs_mul _ _
          _ ≤ |walshR hpair ω| * 72 := mul_le_mul_of_nonneg_left hspec (abs_nonneg _)
          _ = 72 * |walshR hpair ω| := mul_comm _ _
      norm_num at hpl; linarith
    -- Evaluate `hpair` on `F₄` (`p₁ + d23 = x₀`!) and outside `F₄`!
    have hp1d : p₁ + d23 = x₀ := by simp only [d23]; rw [← hflat]; abel
    have hx0d : x₀ + d23 = p₁ := by rw [← hp1d, add_assoc, vec_add_self, add_zero]
    have hp2d : p₂ + d23 = p₃ := by simp only [d23, ← add_assoc, vec_add_self, zero_add]
    have hp3d : p₃ + d23 = p₂ := by simp only [d23]; abel_nf; simp [two_smul, vec_add_self]
    have hF₄_hpair : hpair x₀ * w x₀ + hpair p₁ * w p₁ + hpair p₂ * w p₂ + hpair p₃ * w p₃ =
        3 * (a₂ + a₃) - a₁ + b := by
      have hx : hpair x₀ * w x₀ = b := by
        conv_lhs => rw [hw_x₀]
        simp only [hpair, hx0d, hBx₀, hBp₁, sgnR_zero, if_neg hx2, if_neg hx3, b]; ring
      have h1 : hpair p₁ * w p₁ = -a₁ := by
        conv_lhs => rw [hw_p₁]
        simp only [hpair, hp1d, hBp₁, hBx₀, sgnR_zero, if_neg h12, if_neg h13, a₁]; ring
      have h2 : hpair p₂ * w p₂ = 3 * a₂ := by
        conv_lhs => rw [hw_p₂]
        simp only [hpair, hp2d, hBp₂, hBp₃, sgnR_zero, ↓reduceIte, if_neg h23, a₂]; ring
      have h3 : hpair p₃ * w p₃ = 3 * a₃ := by
        conv_lhs => rw [hw_p₃]
        simp only [hpair, hp3d, hBp₃, hBp₂, sgnR_zero, ↓reduceIte, if_neg h23.symm, a₃]; ring
      linarith
    have hsum_out :
        (∑ z ∈ E₀, (1 / 2 : ℝ) * (1 + sgnR (B z) * sgnR (B (z + d23)))) +
        (∑ z ∈ E₁, (1 / 2 : ℝ) * (1 + sgnR (B z) * sgnR (B (z + d23)))) = 28 := by
      have hall := hpart (fun z => (1 / 2 : ℝ) * (1 + sgnR (B z) * sgnR (B (z + d23))))
      have htot : ∑ z : Vec 6, (1 / 2 : ℝ) * (1 + sgnR (B z) * sgnR (B (z + d23))) = 32 := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          card_vec, nsmul_eq_mul, bent6_autocorr_zero B hB d23 hd23]; norm_num
      have hx : (1 / 2 : ℝ) * (1 + sgnR (B x₀) * sgnR (B (x₀ + d23))) = 1 := by
        rw [hx0d, hBx₀, hBp₁, sgnR_zero]; norm_num
      have h1 : (1 / 2 : ℝ) * (1 + sgnR (B p₁) * sgnR (B (p₁ + d23))) = 1 := by
        rw [hp1d, hBp₁, hBx₀, sgnR_zero]; norm_num
      have h2 : (1 / 2 : ℝ) * (1 + sgnR (B p₂) * sgnR (B (p₂ + d23))) = 1 := by
        rw [hp2d, hBp₂, hBp₃, sgnR_zero]; norm_num
      have h3 : (1 / 2 : ℝ) * (1 + sgnR (B p₃) * sgnR (B (p₃ + d23))) = 1 := by
        rw [hp3d, hBp₃, hBp₂, sgnR_zero]; norm_num
      linarith
    have hpt_out : ∀ z : Vec 6, z ∉ F₄ → sgnR (B z) * w z = |w z| →
        8 * ((1 / 2 : ℝ) * (1 + sgnR (B z) * sgnR (B (z + d23)))) - (8 - |w z|) ≤ hpair z * w z := by
      intro z hnot hs
      have hne2 : z ≠ p₂ := fun e => hnot (by simp [F₄, e])
      have hne3 : z ≠ p₃ := fun e => hnot (by simp [F₄, e])
      have heq : hpair z * w z = ((1 / 2 : ℝ) * (1 + sgnR (B z) * sgnR (B (z + d23)))) * |w z| := by
        simp only [hpair, if_neg hne2, if_neg hne3, add_zero, mul_zero, sub_zero]
        have hsq := sgnR_mul_self (B z)
        rw [← hs]; linear_combination -((1 / 2 : ℝ) * sgnR (B (z + d23)) * w z) * hsq
      rw [heq]
      have hle1 : (1 / 2 : ℝ) * (1 + sgnR (B z) * sgnR (B (z + d23))) ≤ 1 := by
        rcases zmod2_cases (B z) with a | a <;> rcases zmod2_cases (B (z + d23)) with b' | b' <;>
          simp [a, b', sgnR_zero, sgnR_one] <;> norm_num
      have hr_nn : 0 ≤ 8 - |w z| := by linarith only [hwP.1 z]
      nlinarith only [hle1, hr_nn]
    have hE₀_lb : 8 * (∑ z ∈ E₀, (1 / 2 : ℝ) * (1 + sgnR (B z) * sgnR (B (z + d23)))) - R₀ ≤
        ∑ z ∈ E₀, hpair z * w z := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun z hz => hpt_out z (Finset.mem_sdiff.mp hz).2 (by
        conv_lhs => rw [hw_E₀ z hz]
        rw [(Finset.mem_filter.mp (Finset.mem_sdiff.mp hz).1).2, sgnR_zero, one_mul])
    have hE₁_lb : 8 * (∑ z ∈ E₁, (1 / 2 : ℝ) * (1 + sgnR (B z) * sgnR (B (z + d23)))) - R₁ ≤
        ∑ z ∈ E₁, hpair z * w z := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun z hz => by
        have hBz : B z = 1 := (Finset.mem_filter.mp hz).2
        have hnotF : z ∉ F₄ := fun h => by
          have := (Finset.mem_filter.mp (hF₄_sub h)).2; rw [hBz] at this; exact (by decide : (1 : ZMod 2) ≠ 0) this
        exact hpt_out z hnotF (by
          conv_lhs => rw [hw_E₁ z hz]
          rw [hBz, sgnR_one]; ring)
    rw [hpart (fun z => hpair z * w z)] at hpl_ub
    linarith [hpl_ub, hE₀_lb, hE₁_lb, hsum_out, hF₄_hpair, hR₀_eq]
  -- Step 2: Integer even-lattice reduction via `triple_flip_finite_arith`!
  suffices hsq_lt : ∑ z : Vec 6, (w z) ^ 2 < 3648 by
    have h64 : ∑ _z : Vec 6, (8 : ℝ) ^ 2 = 4096 := by
      rw [Finset.sum_const, Finset.card_univ, card_vec]; norm_num
    rw [Finset.sum_sub_distrib, h64]; linarith
  by_contra hge
  push Not at hge
  rcases even_nat_le_four_of_abs_le_eight (hwP.1 p₁) (heven p₁) with ⟨m₁, hm₁_le, hm₁_eq⟩
  rcases even_nat_le_four_of_abs_le_eight (hwP.1 p₂) (heven p₂) with ⟨m₂, hm₂_le, hm₂_eq⟩
  rcases even_nat_le_four_of_abs_le_eight (hwP.1 p₃) (heven p₃) with ⟨m₃, hm₃_le, hm₃_eq⟩
  rcases even_nat_le_four_of_abs_le_eight (hwP.1 x₀) (heven x₀) with ⟨mb, hmb_le, hmb_eq⟩
  have hm₁_pos : 1 ≤ m₁ := by
    by_contra h0; push Not at h0; have : m₁ = 0 := by omega
    rw [this] at hm₁_eq; simp at hm₁_eq; exact hwp₁ hm₁_eq
  have hm12 : m₁ ≤ m₂ := by
    have : (m₁ : ℝ) ≤ (m₂ : ℝ) := by linarith [ha12, hm₁_eq, hm₂_eq]
    exact_mod_cast this
  have hm23 : m₂ ≤ m₃ := by
    have : (m₂ : ℝ) ≤ (m₃ : ℝ) := by linarith [ha23, hm₂_eq, hm₃_eq]
    exact_mod_cast this
  have hR₁_ev : ∃ mR : ℕ, R₁ = 2 * (mR : ℝ) := by
    apply exists_even_nat_sum E₁ (fun z => 8 - |w z|)
    intro z _
    rcases even_nat_le_four_of_abs_le_eight (hwP.1 z) (heven z) with ⟨m, hm, haz⟩
    exact ⟨4 - m, by rw [Nat.cast_sub hm, haz]; push_cast; ring⟩
  rcases hR₁_ev with ⟨mR, hmR⟩
  have hR₀_ev : ∃ mR0 : ℕ, R₀ = 2 * (mR0 : ℝ) := by
    apply exists_even_nat_sum E₀ (fun z => 8 - |w z|)
    intro z _
    rcases even_nat_le_four_of_abs_le_eight (hwP.1 z) (heven z) with ⟨m, hm, haz⟩
    exact ⟨4 - m, by rw [Nat.cast_sub hm, haz]; push_cast; ring⟩
  rcases hR₀_ev with ⟨mR0, hmR0⟩
  have hmR0_eq : 2 * mR0 = 2 * mR + 32 + 2 * mb - 2 * (m₁ + m₂ + m₃) := by
    have hR : (2 * mR0 : ℝ) - (2 * mR : ℝ) = 32 - 2 * ((m₁ : ℝ) + m₂ + m₃) + 2 * (mb : ℝ) := by
      linarith [hR₀_eq, hmR0, hmR, hm₁_eq, hm₂_eq, hm₃_eq, hmb_eq]
    have hZ : (2 * (mR0 : ℤ)) - (2 * (mR : ℤ)) = 32 - 2 * ((m₁ : ℤ) + m₂ + m₃) + 2 * (mb : ℤ) := by
      exact_mod_cast hR
    omega
  have hi1 : 2 * (m₁ + m₂ + m₃) + 2 * mb ≤ 14 + mR := by
    have : (2 * (m₁ + m₂ + m₃) + 2 * mb : ℝ) ≤ (14 + mR : ℝ) := by
      linarith [hineq1, hR₀_eq, hmR, hm₁_eq, hm₂_eq, hm₃_eq, hmb_eq]
    exact_mod_cast this
  have hi2 : m₁ + m₂ + m₃ ≤ 2 + mb + mR := by
    have : (m₁ + m₂ + m₃ : ℝ) ≤ (2 + mb + mR : ℝ) := by
      linarith [hineq2, hR₀_eq, hmR, hm₁_eq, hm₂_eq, hm₃_eq, hmb_eq]
    exact_mod_cast this
  have hi3 : 2 * (m₂ + m₃) ≤ 6 + mR := by
    have : (2 * (m₂ + m₃) : ℝ) ≤ (6 + mR : ℝ) := by
      linarith [hineq3, hmR, hm₂_eq, hm₃_eq]
    exact_mod_cast this
  have hE₀_pw := sum_sq_le_of_deficit_nat E₀ (fun z => |w z|)
    (fun z _ => ⟨abs_nonneg _, hwP.1 z⟩) (2 * mR0) (by push_cast; exact hmR0)
    (by
      have hle : R₀ ≤ 8 * (E₀.card : ℝ) := by
        calc R₀ = ∑ z ∈ E₀, (8 - |w z|) := rfl
          _ ≤ ∑ _z ∈ E₀, (8 : ℝ) := Finset.sum_le_sum fun z _ => by linarith [abs_nonneg (w z)]
          _ = 8 * (E₀.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      have : (2 * mR0 : ℝ) ≤ (8 * E₀.card : ℝ) := by linarith [hmR0]
      exact_mod_cast this)
  have hE₁_pw := sum_sq_le_of_deficit_nat E₁ (fun z => |w z|)
    (fun z _ => ⟨abs_nonneg _, hwP.1 z⟩) (2 * mR) (by push_cast; exact hmR)
    (by
      have hle : R₁ ≤ 8 * (E₁.card : ℝ) := by
        calc R₁ = ∑ z ∈ E₁, (8 - |w z|) := rfl
          _ ≤ ∑ _z ∈ E₁, (8 : ℝ) := Finset.sum_le_sum fun z _ => by linarith [abs_nonneg (w z)]
          _ = 8 * (E₁.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      have : (2 * mR : ℝ) ≤ (8 * E₁.card : ℝ) := by linarith [hmR]
      exact_mod_cast this)
  have hsq_part : ∑ z : Vec 6, (w z) ^ 2 =
      (∑ z ∈ E₀, |w z| ^ 2) + b ^ 2 + a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + (∑ z ∈ E₁, |w z| ^ 2) := by
    rw [hpart (fun z => (w z) ^ 2)]; simp only [b, a₁, a₂, a₃, sq_abs]
  have hge_nat : 64 ≤ (2 * m₁) ^ 2 + (2 * m₂) ^ 2 + (2 * m₃) ^ 2 + (2 * mb) ^ 2 +
      16 * (m₁ + m₂ + m₃) - 16 * mb - 32 * mR -
      (((2 * mR + 32 + 2 * mb - 2 * (m₁ + m₂ + m₃)) % 8) *
        (8 - (2 * mR + 32 + 2 * mb - 2 * (m₁ + m₂ + m₃)) % 8)) -
      (((2 * mR) % 8) * (8 - (2 * mR) % 8)) := by
    rw [← hmR0_eq]
    have hR : (64 : ℝ) + ((2 * mR0 % 8 : ℕ) : ℝ) * (8 - ((2 * mR0 % 8 : ℕ) : ℝ)) +
        ((2 * mR % 8 : ℕ) : ℝ) * (8 - ((2 * mR % 8 : ℕ) : ℝ)) + 16 * (mb : ℝ) + 32 * (mR : ℝ) ≤
        ((2 * m₁ : ℝ) ^ 2 + (2 * m₂ : ℝ) ^ 2 + (2 * m₃ : ℝ) ^ 2 + (2 * mb : ℝ) ^ 2 +
          16 * ((m₁ : ℝ) + m₂ + m₃)) := by
      rw [hE₀_card] at hE₀_pw; rw [hE₁_card] at hE₁_pw
      have ha1 : a₁ = 2 * (m₁ : ℝ) := hm₁_eq
      have ha2 : a₂ = 2 * (m₂ : ℝ) := hm₂_eq
      have ha3 : a₃ = 2 * (m₃ : ℝ) := hm₃_eq
      have hbv : b = 2 * (mb : ℝ) := hmb_eq
      push_cast at hE₀_pw hE₁_pw
      have h2mR0 : (2 * (mR0 : ℝ)) = 2 * (mR : ℝ) + 32 - 2 * ((m₁ : ℝ) + m₂ + m₃) + 2 * (mb : ℝ) := by
        linarith [hR₀_eq, hmR0, hmR, ha1, ha2, ha3, hbv]
      nlinarith only [hge, hsq_part, hE₀_pw, hE₁_pw, ha1, ha2, ha3, hbv, h2mR0]
    have hmod0 : 2 * mR0 % 8 ≤ 8 := le_of_lt (Nat.mod_lt _ (by decide))
    have hmod1 : 2 * mR % 8 ≤ 8 := le_of_lt (Nat.mod_lt _ (by decide))
    have hN : 64 + (2 * mR0 % 8) * (8 - 2 * mR0 % 8) +
        (2 * mR % 8) * (8 - 2 * mR % 8) + 16 * mb + 32 * mR ≤
        (2 * m₁) ^ 2 + (2 * m₂) ^ 2 + (2 * m₃) ^ 2 + (2 * mb) ^ 2 +
          16 * (m₁ + m₂ + m₃) := by
      have hcast : ((64 + (2 * mR0 % 8) * (8 - 2 * mR0 % 8) +
          (2 * mR % 8) * (8 - 2 * mR % 8) + 16 * mb + 32 * mR : ℕ) : ℝ) ≤
          (((2 * m₁) ^ 2 + (2 * m₂) ^ 2 + (2 * m₃) ^ 2 + (2 * mb) ^ 2 +
            16 * (m₁ + m₂ + m₃) : ℕ) : ℝ) := by
        push_cast [Nat.cast_sub hmod0, Nat.cast_sub hmod1]
        linarith only [hR]
      exact_mod_cast hcast
    omega
  rcases triple_flip_finite_arith m₁ m₂ m₃ mb mR hm₁_pos hm12 hm23 hm₃_le hmb_le hi1 hi2 hi3 hge_nat with
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  -- Step 3: UNIQUE SURVIVING BOUNDARY `(a₁, a₂, a₃, b) = (2, 2, 4, 6)`, `R₁ = 0`, `R₀ = 30`!
  -- Kill in 3 lines via exact equality in `m16` + mod-8 Walsh translation invariance!
  have ha₁2 : a₁ = 2 := by simp [a₁, hm₁_eq]
  have ha₂2 : a₂ = 2 := by simp [a₂, hm₂_eq]
  have ha₃4 : a₃ = 4 := by simp [a₃, hm₃_eq]; norm_num
  have hb6 : b = 6 := by simp [b, hmb_eq]; norm_num
  have hR₁_0 : R₁ = 0 := by simp [hmR]
  have hR₀_30 : R₀ = 30 := by linarith [hR₀_eq, ha₁2, ha₂2, ha₃4, hb6, hR₁_0]
  -- `R₁ = 0` forces `|w z| = 8` on all of `E₁`!
  have ha_E₁ : ∀ z ∈ E₁, |w z| = 8 := by
    have hnn : ∀ z ∈ E₁, 0 ≤ 8 - |w z| := fun z _ => by linarith [hwP.1 z]
    intro z hz
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hR₁_0 z hz; linarith
  -- On `E₀`: `∑_{E₀} |w|² ≥ 1796`, so `∑_{E₀} r(8 - r) ≤ 12` with `∑ r = 30 ≡ 6 (mod 8)`!
  -- Hence UNIQUE `q₄ ∈ E₀` with `r q₄ = 6` (`w q₄ = 2`) and `r z ∈ {0, 8}` elsewhere on `E₀`!
  choose mNat hmNat_le hmNat_eq using fun z => even_nat_le_four_of_abs_le_eight (hwP.1 z) (heven z)
  let rNat : Vec 6 → ℕ := fun z => 8 - 2 * mNat z
  have hr_ev : ∀ z ∈ E₀, ∃ m : ℕ, m ≤ 4 ∧ rNat z = 2 * m := fun z _ =>
    ⟨4 - mNat z, by omega, by simp only [rNat]; omega⟩
  have hr_real : ∀ z : Vec 6, (rNat z : ℝ) = 8 - |w z| := fun z => by
    have h1 : 2 * mNat z ≤ 8 := by have := hmNat_le z; omega
    simp only [rNat, Nat.cast_sub h1, hmNat_eq z]; push_cast; ring
  have hsum_rN : ∑ z ∈ E₀, rNat z = 30 := by
    have hR : ∑ z ∈ E₀, (rNat z : ℝ) = 30 := by simp_rw [hr_real]; exact hR₀_30
    exact_mod_cast hR
  have hE₀_sq_ge : 1796 ≤ ∑ z ∈ E₀, |w z| ^ 2 := by
    have hE₁_sq : ∑ z ∈ E₁, |w z| ^ 2 = 1792 := by
      have h1 : ∀ z ∈ E₁, |w z| ^ 2 = 64 := fun z hz => by rw [ha_E₁ z hz]; norm_num
      rw [Finset.sum_congr rfl h1, Finset.sum_const, hE₁_card, nsmul_eq_mul]; norm_num
    nlinarith only [hge, hsq_part, hE₁_sq, ha₁2, ha₂2, ha₃4, hb6]
  have hpen_N : ∑ z ∈ E₀, rNat z * (8 - rNat z) ≤ 12 := by
    have hR : ∑ z ∈ E₀, ((rNat z * (8 - rNat z) : ℕ) : ℝ) ≤ 12 := by
      have hpt : ∀ z ∈ E₀, ((rNat z * (8 - rNat z) : ℕ) : ℝ) = 64 - 8 * (8 - |w z|) - |w z| ^ 2 := fun z _ => by
        have hle : rNat z ≤ 8 := by simp [rNat]
        rw [Nat.cast_mul, Nat.cast_sub hle, hr_real z]; push_cast; ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, hE₀_card, nsmul_eq_mul, ← Finset.mul_sum]
      change 32 * 64 - 8 * R₀ - ∑ z ∈ E₀, |w z| ^ 2 ≤ 12; linarith [hR₀_30, hE₀_sq_ge]
    exact_mod_cast hR
  rcases unique_six_of_deficit_mod8_six E₀ rNat hr_ev (by rw [hsum_rN]) hpen_N with
    ⟨q₄, hq₄E₀, hrq₄, hrest_r⟩
  have hq₄_notF : q₄ ∉ F₄ := (Finset.mem_sdiff.mp hq₄E₀).2
  have hq₄_ne_p₃ : q₄ ≠ p₃ := fun e => hq₄_notF (by simp [F₄, e])
  -- EXACT equality in `hm16_pl` (`504 = 504`) forces `walshR w ω = 9 * W B ω` for ALL `ω ∈ S10 ∪ S16`!
  have h504 : ∑ z : Vec 6, m16 z * w z = 504 := by linarith [hm16_eval, ha₁2, ha₂2, ha₃4, hb6, hR₀_30, hR₁_0]
  have hwalsh_w_eq : ∀ ω ∈ S10 ∪ S16, walshR w ω = 9 * (W B ω : ℝ) := by
    have hpl := sum_walshR_mul m16 w
    rw [h504] at hpl
    have hterm_le : ∀ ω ∈ S10 ∪ S16, 0 ≤ 16 * 72 - 2 * (W B ω : ℝ) * walshR w ω := fun ω hω => by
      have hω0 : ω ≠ 0 := fun h => h0_not_S1016 (h ▸ hω)
      have hWB8 : |(W B ω : ℝ)| = 8 := by exact_mod_cast (by simpa using hB ω : |W B ω| = 8)
      have hspec : |walshR w ω| ≤ 72 := by have := hwP.2.2 ω hω0; norm_num at this; exact this
      have : 2 * (W B ω : ℝ) * walshR w ω ≤ 16 * 72 := by
        calc 2 * (W B ω : ℝ) * walshR w ω ≤ |2 * (W B ω : ℝ) * walshR w ω| := le_abs_self _
          _ = 2 * |(W B ω : ℝ)| * |walshR w ω| := by rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num)]
          _ ≤ 2 * 8 * 72 := by rw [hWB8]; linarith
          _ = 16 * 72 := by norm_num
      linarith
    have hsum_zero : ∑ ω ∈ S10 ∪ S16, (16 * 72 - 2 * (W B ω : ℝ) * walshR w ω) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, hS1016_card, nsmul_eq_mul]
      have h1 : ∑ ω ∈ S10 ∪ S16, 2 * (W B ω : ℝ) * walshR w ω =
          ∑ ω : Vec 6, walshR m16 ω * walshR w ω := by
        have hpt : ∀ ω : Vec 6, walshR m16 ω * walshR w ω =
            if ω ∈ S10 ∪ S16 then 2 * (W B ω : ℝ) * walshR w ω else 0 := fun ω => by
          rw [hwalsh_m16 ω]; split_ifs <;> ring
        simp_rw [hpt, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter,
          Finset.univ_inter]
      rw [h1, hpl]; norm_num
    intro ω hω
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_le).mp hsum_zero ω hω
    have hWsq : (W B ω : ℝ) ^ 2 = 64 := by
      have : (W B ω) ^ 2 = 64 := by rw [← sq_abs]; have := hB ω; norm_num at this; rw [this]; norm_num
      exact_mod_cast this
    have hWne : (W B ω : ℝ) ≠ 0 := by intro h; rw [h] at hWsq; norm_num at hWsq
    have hmul0 : (W B ω : ℝ) * (walshR w ω - 9 * (W B ω : ℝ)) = 0 := by
      linear_combination -(1 / 2 : ℝ) * h0 - 9 * hWsq
    have hsub0 := (mul_eq_zero.mp hmul0).resolve_left hWne
    linarith only [hsub0]
  -- Integer error `e z := 8 * sgn (B z) - w z` has `8 ∣ walsh e ω` for ALL `ω ∈ S10 ∪ S16`!
  let e : Vec 6 → ℤ := fun z =>
    if z = x₀ then 2 else if z = p₁ then 10 else if z = p₂ then 10 else if z = p₃ then 12
    else if z ∈ E₀ then (rNat z : ℤ) else 0
  have he_real : ∀ z : Vec 6, (e z : ℝ) = 8 * sgnR (B z) - w z := by
    intro z
    by_cases hzx : z = x₀
    · subst z; rw [hw_x₀]; simp only [e, ↓reduceIte, hBx₀, sgnR_zero]; rw [show |w x₀| = 6 from hb6]; norm_num
    · by_cases hz1 : z = p₁
      · subst z; rw [hw_p₁]; simp only [e, if_neg hzx, ↓reduceIte, hBp₁, sgnR_zero]; rw [show |w p₁| = 2 from ha₁2]; norm_num
      · by_cases hz2 : z = p₂
        · subst z; rw [hw_p₂]; simp only [e, if_neg hzx, if_neg hz1, ↓reduceIte, hBp₂, sgnR_zero]; rw [show |w p₂| = 2 from ha₂2]; norm_num
        · by_cases hz3 : z = p₃
          · subst z; rw [hw_p₃]; simp only [e, if_neg hzx, if_neg hz1, if_neg hz2, ↓reduceIte, hBp₃, sgnR_zero]
            rw [show |w p₃| = 4 from ha₃4]; norm_num
          · by_cases hzE₀ : z ∈ E₀
            · have hBz : B z = 0 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hzE₀).1).2
              rw [hw_E₀ z hzE₀]
              simp only [e, if_neg hzx, if_neg hz1, if_neg hz2, if_neg hz3, if_pos hzE₀, hBz, sgnR_zero]
              rw [Int.cast_natCast, hr_real z]; ring
            · have hzE₁ : z ∈ E₁ := by
                simp only [E₁, Finset.mem_filter, Finset.mem_univ, true_and]
                rcases zmod2_cases (B z) with h0 | h1
                · exfalso; apply hzE₀
                  exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩,
                    by simp [F₄, hzx, hz1, hz2, hz3]⟩
                · exact h1
              have hBz : B z = 1 := (Finset.mem_filter.mp hzE₁).2
              have hwz : w z = -8 := by rw [hw_E₁ z hzE₁, ha_E₁ z hzE₁]
              simp only [e, if_neg hzx, if_neg hz1, if_neg hz2, if_neg hz3, if_neg hzE₀, hBz, sgnR_one, hwz]
              norm_num
  -- For every `ω ∈ S10 ∪ S16`, `walsh e ω = -W B ω`, hence `8 ∣ walsh e ω`!
  have h8_e : ∀ ω ∈ S10 ∪ S16, (8 : ℤ) ∣ walsh e ω := fun ω hω => by
    have hR : (walsh e ω : ℝ) = -(W B ω : ℝ) := by
      rw [← walshR_int]
      have : (fun z => (e z : ℝ)) = fun z => 8 * sgnR (B z) - w z := funext he_real
      rw [this, walshR_sub, walshR_smul, walshR_sgn, hwalsh_w_eq ω hω]; ring
    have heq : walsh e ω = -W B ω := by exact_mod_cast hR
    have hWB8 : |W B ω| = 8 := by simpa using hB ω
    rcases eq_or_eq_neg_of_abs_eq hWB8 with hp | hn
    · rw [heq, hp]; exact ⟨-1, by norm_num⟩
    · rw [heq, hn]; exact ⟨1, by norm_num⟩
  -- Unified mod-8 congruence: `sgn(ω·x₀) * walsh e ω ≡ 2 * (sgn(ω·v₃) - sgn(ω·(q₄ + x₀))) [MOD 8]`!
  -- Hence for EVERY `ω ∈ S10 ∪ S16`, `sgn(ω·(q₄ + p₃)) = 1`!
  have hchar_one : ∀ ω ∈ S10 ∪ S16, sgnR (dotProduct ω (q₄ + p₃)) = 1 := by
    intro ω hω
    have h8 : (8 : ℤ) ∣ (sgn (dotProduct ω x₀) * walsh e ω) := dvd_mul_of_dvd_right (h8_e ω hω) _
    have hrew : sgn (dotProduct ω x₀) * walsh e ω = ∑ z : Vec 6, e z * sgn (dotProduct ω (z + x₀)) := by
      simp only [walsh, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => by rw [dotProduct_add, sgn_add]; ring
    let f8 : Vec 6 → ℤ := fun z =>
      if z = x₀ ∨ z = p₁ ∨ z = p₂ ∨ z = p₃ ∨ z = q₄ then 0 else e z * sgn (dotProduct ω (z + x₀))
    have hq₄_ne : q₄ ≠ x₀ ∧ q₄ ≠ p₁ ∧ q₄ ≠ p₂ ∧ q₄ ≠ p₃ := by
      refine ⟨fun h => hq₄_notF (by simp [F₄, h]), fun h => hq₄_notF (by simp [F₄, h]),
        fun h => hq₄_notF (by simp [F₄, h]), hq₄_ne_p₃⟩
    have hsplit : ∑ z : Vec 6, e z * sgn (dotProduct ω (z + x₀)) =
        2 + 10 * sgn (dotProduct ω v₁) + 10 * sgn (dotProduct ω v₂) + 12 * sgn (dotProduct ω v₃) +
          6 * sgn (dotProduct ω (q₄ + x₀)) + ∑ z : Vec 6, f8 z := by
      have hpt : ∀ z : Vec 6, e z * sgn (dotProduct ω (z + x₀)) =
          (if z = x₀ then 2 else 0) + (if z = p₁ then 10 * sgn (dotProduct ω v₁) else 0) +
          (if z = p₂ then 10 * sgn (dotProduct ω v₂) else 0) +
          (if z = p₃ then 12 * sgn (dotProduct ω v₃) else 0) +
          (if z = q₄ then 6 * sgn (dotProduct ω (q₄ + x₀)) else 0) + f8 z := fun z => by
        by_cases hzx : z = x₀
        · subst z; simp [e, f8, vec_add_self, sgn_zero, hx1, hx2, hx3, hq₄_ne.1.symm]
        · by_cases hz1 : z = p₁
          · subst z; simp [e, f8, v₁, hzx, h12, h13, hq₄_ne.2.1.symm]
          · by_cases hz2 : z = p₂
            · subst z; simp [e, f8, v₂, hzx, hz1, h23, hq₄_ne.2.2.1.symm]
            · by_cases hz3 : z = p₃
              · subst z; simp [e, f8, v₃, hzx, hz1, hz2, hq₄_ne.2.2.2.symm]
              · by_cases hzq : z = q₄
                · subst z; simp [e, f8, hzx, hz1, hz2, hz3, hq₄E₀, hrq₄]
                · simp [f8, hzx, hz1, hz2, hz3, hzq]
      simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have h8f : (8 : ℤ) ∣ ∑ z : Vec 6, f8 z := Finset.dvd_sum fun z _ => by
      by_cases h5 : z = x₀ ∨ z = p₁ ∨ z = p₂ ∨ z = p₃ ∨ z = q₄
      · simp [f8, h5]
      · have h5' := h5; push Not at h5'
        simp only [f8, e, if_neg h5,
          if_neg h5'.1, if_neg h5'.2.1, if_neg h5'.2.2.1, if_neg h5'.2.2.2.1]
        by_cases hzE₀ : z ∈ E₀
        · rw [if_pos hzE₀]
          rcases hrest_r z hzE₀ h5'.2.2.2.2 with h0 | h8'
          · simp [h0]
          · simp [h8']
        · simp [if_neg hzE₀]
    rw [hrew, hsplit] at h8
    have h8main : (8 : ℤ) ∣ (2 + 10 * sgn (dotProduct ω v₁) + 10 * sgn (dotProduct ω v₂) +
        12 * sgn (dotProduct ω v₃) + 6 * sgn (dotProduct ω (q₄ + x₀))) :=
      (dvd_add_left h8f).mp h8
    have hv3d : dotProduct ω v₃ = dotProduct ω v₁ + dotProduct ω v₂ := by
      rw [← hv3_eq, dotProduct_add]
    have hqp : dotProduct ω (q₄ + p₃) = dotProduct ω (q₄ + x₀) + dotProduct ω v₃ := by
      have : q₄ + p₃ = (q₄ + x₀) + v₃ := by simp only [v₃]; abel_nf; simp [two_smul, vec_add_self]
      rw [this, dotProduct_add]
    rw [hqp, hv3d]
    rw [hv3d] at h8main
    exact mod8_triple_flip_case (dotProduct ω v₁) (dotProduct ω v₂) (dotProduct ω (q₄ + x₀)) h8main
  -- Translation invariance of `m16` by `q₄ + p₃ ≠ 0` forces `m16 (x₀ + q₄ + p₃) = 5` — CONTRADICTION!
  have hm16_inv : m16 (x₀ + (q₄ + p₃)) = m16 x₀ := by
    have h1 := walshR_walshR m16 (x₀ + (q₄ + p₃))
    have h2 := walshR_walshR m16 x₀
    have hsum_eq : walshR (walshR m16) (x₀ + (q₄ + p₃)) = walshR (walshR m16) x₀ := by
      change ∑ ω : Vec 6, walshR m16 ω * sgnR (dotProduct (x₀ + (q₄ + p₃)) ω) =
        ∑ ω : Vec 6, walshR m16 ω * sgnR (dotProduct x₀ ω)
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [dotProduct_comm_vec (x₀ + (q₄ + p₃)) ω, dotProduct_add, sgnR_add, dotProduct_comm_vec x₀ ω]
      by_cases hmem : ω ∈ S10 ∪ S16
      · rw [hchar_one ω hmem, mul_one]
      · rw [hwalsh_m16 ω, if_neg hmem]; ring
    rw [hsum_eq, h2] at h1; norm_num at h1; linarith
  have hne_x₀ : x₀ + (q₄ + p₃) ≠ x₀ := by
    intro h0
    have hqp0 : q₄ + p₃ = 0 := by
      have := congrArg (x₀ + ·) h0
      simpa [← add_assoc, vec_add_self] using this
    apply hq₄_ne_p₃
    have := congrArg (· + p₃) hqp0
    simpa [add_assoc, vec_add_self] using this
  have hm16_x₀ : m16 x₀ = 5 := by
    simp only [m16, hBx₀, sgnR_zero, ↓reduceIte, show x₀ ∈ F₄ by simp [F₄]]; norm_num
  have hm16_other : m16 (x₀ + (q₄ + p₃)) ≤ 1 := by
    simp only [m16, if_neg hne_x₀, add_zero]
    have hs1 : sgnR (B (x₀ + (q₄ + p₃))) ≤ 1 := by
      rcases zmod2_cases (B (x₀ + (q₄ + p₃))) with h | h <;> simp [h, sgnR_zero, sgnR_one]
    split_ifs <;> linarith
  linarith

end E9Elimination
