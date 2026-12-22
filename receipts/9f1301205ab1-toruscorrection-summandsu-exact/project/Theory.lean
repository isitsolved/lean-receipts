import Mathlib

/-!
# The first finite-rank correction to the SU(N) Yang–Mills partition function on a torus

Source tree ff4ef50e1115a7b92672706acbc627af6b49e962.
The five torus modules follow the prerequisites they use. Three earlier
modules are excerpted, omitting unrelated parts of the gauge theory library.
All imports from Mathlib are collected above.
-/

/- math/EuclideanWordStrings.lean lines 39-60, 107-678, 820-925, 952-953 -/
section
namespace Theory.EuclideanWord.Strings
noncomputable section
set_option autoImplicit false

open Filter Topology Finset
open scoped Nat Real

/-! ## Migdal's partition function -/

/-- The highest weights of U(N): nonincreasing sequences of `N` integers. They label the
irreducible representations of U(N). -/
abbrev Weight (N : ℕ) := {w : Fin N → ℤ // Antitone w}

/-- The quadratic Casimir of the irreducible representation of U(N) with highest weight `w`. -/
def casimir (N : ℕ) (w : Fin N → ℤ) : ℤ :=
  ∑ i : Fin N, w i * (w i + N - 1 - 2 * ((i : ℕ) : ℤ))

/-- Migdal's partition function of two-dimensional U(N) Yang–Mills theory on a torus, with the
heat kernel action and 't Hooft coupling `λ = g² N`. The parameter `t` is `λ` times the area. -/
def torusZ (N : ℕ) (t : ℝ) : ℝ :=
  ∑' w : Weight N, Real.exp (-(t / (2 * N) * casimir N w.1))


/-! ## Highest weights indexed by natural numbers -/

/-- The entries of a highest weight, indexed by natural numbers and extended by zero. -/
def entry {N : ℕ} (w : Fin N → ℤ) (i : ℕ) : ℤ := if h : i < N then w ⟨i, h⟩ else 0

/-- The Casimir of a sequence indexed by natural numbers. -/
def casimirN (N : ℕ) (v : ℕ → ℤ) : ℤ := ∑ i ∈ range N, v i * (v i + N - 1 - 2 * (i : ℤ))

theorem casimir_entry (N : ℕ) (w : Fin N → ℤ) : casimir N w = casimirN N (entry w) := by
  rw [casimir, casimirN, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [entry, dif_pos i.isLt, Fin.eta]

theorem casimirN_congr {N : ℕ} {u v : ℕ → ℤ} (h : ∀ i < N, u i = v i) :
    casimirN N u = casimirN N v :=
  Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]

theorem entry_anti {N : ℕ} (w : Weight N) {a b : ℕ} (hab : a ≤ b) (hb : b < N) :
    entry w.1 b ≤ entry w.1 a := by
  rw [entry, entry, dif_pos hb, dif_pos (lt_of_le_of_lt hab hb)]
  exact w.2 (Fin.mk_le_mk.mpr hab)

/-! ## Young diagrams -/

/-- A Young diagram, recorded by the number `δ j` of its columns of height `j + 1`. -/
abbrev Diagram := ℕ →₀ ℕ

/-- The number of boxes of a diagram. -/
def size (δ : Diagram) : ℕ := δ.sum fun j c => c * (j + 1)

/-- The diagram has at most `K` rows. -/
def Fits (K : ℕ) (δ : Diagram) : Prop := ∀ j, K ≤ j → δ j = 0

/-- The length of row `i` of a diagram with at most `K` rows. -/
def row (K : ℕ) (δ : Diagram) (i : ℕ) : ℕ := ∑ j ∈ Ico i K, δ j

theorem fits_mono {L K : ℕ} {δ : Diagram} (h : Fits L δ) (hLK : L ≤ K) : Fits K δ :=
  fun j hj => h j (hLK.trans hj)

theorem exists_fits (δ : Diagram) : ∃ L, Fits L δ := by
  refine ⟨δ.support.sup id + 1, fun j hj => ?_⟩
  by_contra hne
  have h : j ≤ δ.support.sup id := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hne)
  omega

theorem support_fits {K : ℕ} {δ : Diagram} (hδ : Fits K δ) : δ.support ⊆ range K := by
  intro j hj
  rw [Finset.mem_range]
  by_contra h
  exact Finsupp.mem_support_iff.mp hj (hδ j (not_lt.mp h))

theorem row_anti (K : ℕ) (δ : Diagram) {a b : ℕ} (h : a ≤ b) : row K δ b ≤ row K δ a :=
  Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_left h)

theorem row_of_le {K i : ℕ} (δ : Diagram) (h : K ≤ i) : row K δ i = 0 := by
  rw [row, Finset.Ico_eq_empty_of_le h, Finset.sum_empty]

theorem row_succ {K i : ℕ} (δ : Diagram) (h : i < K) : row K δ i = δ i + row K δ (i + 1) := by
  rw [row, row, Finset.sum_eq_sum_Ico_succ_bot h]

theorem row_succ_top {K i : ℕ} (δ : Diagram) (h : i ≤ K) :
    row (K + 1) δ i = row K δ i + δ K := by
  rw [row, row, Finset.sum_Ico_succ_top h]

theorem row_stable {L K : ℕ} {δ : Diagram} (hδ : Fits L δ) (h : L ≤ K) (i : ℕ) :
    row K δ i = row L δ i := by
  refine (Finset.sum_subset (Finset.Ico_subset_Ico_right h) fun j hj hj' => ?_).symm
  rw [Finset.mem_Ico] at hj hj'
  exact hδ j (by omega)

theorem sum_rows (K : ℕ) (δ : Diagram) :
    ∑ i ∈ range K, row K δ i = ∑ j ∈ range K, δ j * (j + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have e : ∑ i ∈ range K, row (K + 1) δ i = ∑ i ∈ range K, (row K δ i + δ K) :=
      Finset.sum_congr rfl fun i hi => row_succ_top δ (Finset.mem_range.mp hi).le
    rw [Finset.sum_range_succ, Finset.sum_range_succ, e, Finset.sum_add_distrib, ih,
      row_succ_top δ le_rfl, row_of_le δ le_rfl, Finset.sum_const, Finset.card_range, smul_eq_mul]
    ring

theorem size_fits {K : ℕ} {δ : Diagram} (hδ : Fits K δ) :
    size δ = ∑ j ∈ range K, δ j * (j + 1) := by
  rw [size, Finsupp.sum_of_support_subset δ (support_fits hδ) (fun j c => c * (j + 1))
    (fun j _ => zero_mul _)]

theorem rows_size {K : ℕ} {δ : Diagram} (hδ : Fits K δ) :
    ∑ i ∈ range K, row K δ i = size δ := by
  rw [sum_rows, size_fits hδ]

theorem rows_size_int {K : ℕ} {δ : Diagram} (hδ : Fits K δ) :
    ∑ i ∈ range K, (row K δ i : ℤ) = size δ := by
  rw [← Nat.cast_sum, rows_size hδ]

/-! ## Highest weights relative to the middle row -/

/-- A charge and two Young diagrams: the chiral diagram of the rows above the middle row and the
antichiral diagram of the rows below it. -/
abbrev Sector := ℤ × Diagram × Diagram

/-- The highest weight with `A` rows above the middle row and `B` rows below it. The middle row is
the charge, the rows above exceed it by the chiral diagram, and the rows below fall short of it by
the antichiral diagram, read from the bottom. -/
def assemble (A B : ℕ) (g : Sector) (i : ℕ) : ℤ :=
  if i ≤ A then g.1 + row A g.2.1 i else g.1 - row B g.2.2 (A + B - i)

theorem assemble_mk (A B : ℕ) (m : ℤ) (δ δ' : Diagram) (i : ℕ) :
    assemble A B (m, δ, δ') i = if i ≤ A then m + row A δ i else m - row B δ' (A + B - i) :=
  rfl

theorem assemble_low {A B i : ℕ} (m : ℤ) (δ δ' : Diagram) (h : i ≤ A) :
    assemble A B (m, δ, δ') i = m + row A δ i := by
  rw [assemble_mk, if_pos h]

theorem assemble_high {A B j : ℕ} (m : ℤ) (δ δ' : Diagram) (h : j ≤ B) :
    assemble A B (m, δ, δ') (A + B - j) = m - row B δ' j := by
  rw [assemble_mk]
  by_cases h' : A + B - j ≤ A
  · have e1 : A + B - j = A := by omega
    have e2 : j = B := by omega
    rw [if_pos h', e1, e2, row_of_le δ le_rfl, row_of_le δ' le_rfl, Nat.cast_zero, add_zero,
      sub_zero]
  · rw [if_neg h', show A + B - (A + B - j) = j by omega]

theorem assemble_antitone (A B : ℕ) (g : Sector) : Antitone (assemble A B g) := by
  obtain ⟨m, δ, δ'⟩ := g
  refine antitone_nat_of_succ_le fun n => ?_
  rw [assemble_mk, assemble_mk]
  by_cases h1 : n + 1 ≤ A
  · rw [if_pos h1, if_pos (by omega : n ≤ A)]
    have h : (row A δ (n + 1) : ℤ) ≤ row A δ n := by
      exact_mod_cast row_anti A δ (Nat.le_succ n)
    linarith
  · rw [if_neg h1]
    by_cases h2 : n ≤ A
    · rw [if_pos h2]
      have a : (0 : ℤ) ≤ row B δ' (A + B - (n + 1)) := Nat.cast_nonneg _
      have b : (0 : ℤ) ≤ row A δ n := Nat.cast_nonneg _
      linarith
    · rw [if_neg h2]
      have h : (row B δ' (A + B - n) : ℤ) ≤ row B δ' (A + B - (n + 1)) := by
        exact_mod_cast row_anti B δ' (show A + B - (n + 1) ≤ A + B - n by omega)
      linarith

/-- The differences of consecutive entries below `K`, as a diagram with at most `K` rows. -/
def diffs (K : ℕ) (x : ℕ → ℤ) : Diagram :=
  Finsupp.onFinset (range K) (fun j => if j < K then (x j - x (j + 1)).toNat else 0)
    fun j hj => by
      rw [Finset.mem_range]
      by_contra h
      exact hj (if_neg h)

theorem diffs_apply (K : ℕ) (x : ℕ → ℤ) (j : ℕ) :
    diffs K x j = if j < K then (x j - x (j + 1)).toNat else 0 := rfl

theorem diffs_fits (K : ℕ) (x : ℕ → ℤ) : Fits K (diffs K x) := fun j hj => by
  rw [diffs_apply, if_neg (by omega)]

theorem tele (x : ℕ → ℤ) {i K : ℕ} (h : i ≤ K) :
    ∑ j ∈ Ico i K, (x j - x (j + 1)) = x i - x K := by
  induction K, h using Nat.le_induction with
  | base => simp
  | succ K hK ih => rw [Finset.sum_Ico_succ_top hK, ih]; ring

theorem row_diffs {K i : ℕ} (x : ℕ → ℤ) (hx : ∀ j, i ≤ j → j < K → x (j + 1) ≤ x j)
    (h : i ≤ K) : (row K (diffs K x) i : ℤ) = x i - x K := by
  rw [← tele x h, row, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_Ico] at hj
  rw [diffs_apply, if_pos hj.2, Int.toNat_of_nonneg (by linarith [hx j hj.1 hj.2])]

/-- The sector of a sequence, split at row `A`. -/
def sectorOf (A B : ℕ) (v : ℕ → ℤ) : Sector :=
  (v A, diffs A v, diffs B fun j => -v (A + B - j))

theorem assemble_sectorOf (A B : ℕ) (v : ℕ → ℤ) (hv : ∀ a b, a ≤ b → b ≤ A + B → v b ≤ v a)
    {i : ℕ} (hi : i ≤ A + B) : assemble A B (sectorOf A B v) i = v i := by
  show assemble A B (v A, diffs A v, diffs B fun j => -v (A + B - j)) i = v i
  rw [assemble_mk]
  by_cases h : i ≤ A
  · rw [if_pos h, row_diffs v (fun j _ hj => hv j (j + 1) (Nat.le_succ j) (by omega)) h]
    ring
  · have hx : ∀ j, A + B - i ≤ j → j < B →
        (fun j => -v (A + B - j)) (j + 1) ≤ (fun j => -v (A + B - j)) j := by
      intro j _ hj
      simp only [neg_le_neg_iff]
      exact hv (A + B - (j + 1)) (A + B - j) (by omega) (by omega)
    rw [if_neg h, row_diffs (fun j => -v (A + B - j)) hx (by omega : A + B - i ≤ B)]
    rw [show A + B - (A + B - i) = i by omega, show A + B - B = A by omega]
    ring

theorem sectorOf_assemble (A B : ℕ) (g : Sector) (h1 : Fits A g.2.1) (h2 : Fits B g.2.2) :
    sectorOf A B (assemble A B g) = g := by
  obtain ⟨m, δ, δ'⟩ := g
  have h1' : Fits A δ := h1
  have h2' : Fits B δ' := h2
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show assemble A B (m, δ, δ') A = m
    rw [assemble_low m δ δ' le_rfl, row_of_le δ le_rfl, Nat.cast_zero, add_zero]
  · show diffs A (assemble A B (m, δ, δ')) = δ
    ext j
    rw [diffs_apply]
    by_cases hj : j < A
    · rw [if_pos hj, assemble_low m δ δ' hj.le, assemble_low (i := j + 1) m δ δ' hj,
        row_succ δ hj]
      have e : m + ((δ j + row A δ (j + 1) : ℕ) : ℤ) - (m + (row A δ (j + 1) : ℤ)) = δ j := by
        push_cast
        ring
      rw [e, Int.toNat_natCast]
    · rw [if_neg hj, h1' j (not_lt.mp hj)]
  · show diffs B (fun j => -assemble A B (m, δ, δ') (A + B - j)) = δ'
    ext j
    rw [diffs_apply]
    by_cases hj : j < B
    · rw [if_pos hj, assemble_high m δ δ' hj.le, assemble_high (j := j + 1) m δ δ' hj,
        row_succ δ' hj]
      have e : -(m - ((δ' j + row B δ' (j + 1) : ℕ) : ℤ)) - -(m - (row B δ' (j + 1) : ℤ)) =
          δ' j := by
        push_cast
        ring
      rw [e, Int.toNat_natCast]
    · rw [if_neg hj, h2' j (not_lt.mp hj)]

theorem sectorOf_congr {A B : ℕ} {u v : ℕ → ℤ} (h : ∀ i ≤ A + B, u i = v i) :
    sectorOf A B u = sectorOf A B v := by
  refine Prod.ext (h A (by omega)) (Prod.ext ?_ ?_)
  · ext j
    show diffs A u j = diffs A v j
    rw [diffs_apply, diffs_apply]
    by_cases hj : j < A
    · rw [if_pos hj, if_pos hj, h j (by omega), h (j + 1) (by omega)]
    · rw [if_neg hj, if_neg hj]
  · ext j
    show diffs B (fun j => -u (A + B - j)) j = diffs B (fun j => -v (A + B - j)) j
    rw [diffs_apply, diffs_apply]
    by_cases hj : j < B
    · rw [if_pos hj, if_pos hj, h (A + B - j) (by omega), h (A + B - (j + 1)) (by omega)]
    · rw [if_neg hj, if_neg hj]

/-! ## The Casimir in terms of the sector -/

theorem sum_split (A B : ℕ) (F : ℕ → ℤ) :
    ∑ i ∈ range (A + 1 + B), F i = ∑ i ∈ range A, F i + F A + ∑ j ∈ range B, F (A + B - j) := by
  rw [Finset.sum_range_add, Finset.sum_range_succ]
  congr 1
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have := Finset.mem_range.mp hj
  show F (A + 1 + (B - 1 - j)) = F (A + B - j)
  congr 1
  omega

theorem sum_lin (n : ℕ) (c : ℤ) : ∑ i ∈ range n, (c - 2 * (i : ℤ)) = n * c - (n * n - n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem casimir_assemble_raw (A B : ℕ) (m : ℤ) (δ δ' : Diagram) :
    casimirN (A + 1 + B) (assemble A B (m, δ, δ')) =
      ∑ i ∈ range A, (m + row A δ i) * (m + row A δ i + A + B - 2 * i) + m * (m + B - A) +
        ∑ j ∈ range B, (m - row B δ' j) * (m - row B δ' j - A - B + 2 * j) := by
  rw [casimirN, sum_split]
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [assemble_low m δ δ' (Finset.mem_range.mp hi).le]
    push_cast
    ring
  · rw [assemble_low m δ δ' le_rfl, row_of_le δ le_rfl]
    push_cast
    ring
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [assemble_high m δ δ' hj'.le, Nat.cast_sub (show j ≤ A + B by omega)]
    push_cast
    ring

/-- The Casimir of an assembled highest weight: the charge, the squares of the rows shifted by
the charge, and the rows weighted by their distance from the bottom or the top. -/
theorem casimir_assemble (A B : ℕ) (m : ℤ) (δ δ' : Diagram) :
    casimirN (A + 1 + B) (assemble A B (m, δ, δ')) =
      m ^ 2 + ∑ i ∈ range A, ((m + row A δ i) ^ 2 + ((A : ℤ) + B - 2 * i) * row A δ i) +
        ∑ j ∈ range B, ((m - row B δ' j) ^ 2 + ((A : ℤ) + B - 2 * j) * row B δ' j) := by
  rw [casimir_assemble_raw]
  have hA : ∑ i ∈ range A, (m + row A δ i) * (m + row A δ i + A + B - 2 * i) =
      ∑ i ∈ range A, ((m + row A δ i) ^ 2 + ((A : ℤ) + B - 2 * i) * row A δ i) +
        m * ∑ i ∈ range A, ((A : ℤ) + B - 2 * i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hB : ∑ j ∈ range B, (m - row B δ' j) * (m - row B δ' j - A - B + 2 * j) =
      ∑ j ∈ range B, ((m - row B δ' j) ^ 2 + ((A : ℤ) + B - 2 * j) * row B δ' j) -
        m * ∑ j ∈ range B, ((A : ℤ) + B - 2 * j) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hA, hB, sum_lin, sum_lin]
  ring

/-- The part of the Casimir that stays bounded as rows are added. -/
def rem (K : ℕ) (δ : Diagram) (m : ℤ) : ℤ :=
  ∑ i ∈ range K, (row K δ i : ℤ) * (2 * m + row K δ i - 2 * i - 1)

theorem casimir_assemble_norm (A B : ℕ) (m : ℤ) (δ δ' : Diagram) :
    casimirN (A + 1 + B) (assemble A B (m, δ, δ')) =
      ((A + 1 + B : ℕ) : ℤ) * (m ^ 2 + ∑ i ∈ range A, (row A δ i : ℤ) +
        ∑ j ∈ range B, (row B δ' j : ℤ)) + rem A δ m + rem B δ' (-m) := by
  rw [casimir_assemble]
  have hA : ∑ i ∈ range A, ((m + row A δ i) ^ 2 + ((A : ℤ) + B - 2 * i) * row A δ i) =
      A * m ^ 2 + ((A : ℤ) + B + 1) * ∑ i ∈ range A, (row A δ i : ℤ) + rem A δ m := by
    rw [rem, show (A : ℤ) * m ^ 2 = ∑ i ∈ range A, m ^ 2 by simp, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hB : ∑ j ∈ range B, ((m - row B δ' j) ^ 2 + ((A : ℤ) + B - 2 * j) * row B δ' j) =
      B * m ^ 2 + ((A : ℤ) + B + 1) * ∑ j ∈ range B, (row B δ' j : ℤ) + rem B δ' (-m) := by
    rw [rem, show (B : ℤ) * m ^ 2 = ∑ j ∈ range B, m ^ 2 by simp, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hA, hB]
  push_cast
  ring

theorem rem_stable {L K : ℕ} {δ : Diagram} (hδ : Fits L δ) (h : L ≤ K) (m : ℤ) :
    rem K δ m = rem L δ m := by
  rw [rem, rem]
  simp_rw [row_stable hδ h]
  refine (Finset.sum_subset (Finset.range_subset_range.mpr h) fun i _ hi' => ?_).symm
  have hLi : L ≤ i := by simpa using hi'
  rw [row_of_le δ hLi, Nat.cast_zero, zero_mul]

/-- Chebyshev's sum inequality for a nonincreasing sequence against the weights `K - 1 - 2i`,
which sum to zero. -/
theorem cheb_sum (x : ℕ → ℤ) (hx : Antitone x) (K : ℕ) :
    0 ≤ ∑ i ∈ range K, ((K : ℤ) - 1 - 2 * i) * x i := by
  induction K with
  | zero => simp
  | succ K ih =>
    have h1 : ∑ i ∈ range K, (((K + 1 : ℕ) : ℤ) - 1 - 2 * i) * x i =
        ∑ i ∈ range K, ((K : ℤ) - 1 - 2 * i) * x i + ∑ i ∈ range K, x i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by push_cast; ring
    have h2 : 0 ≤ ∑ i ∈ range K, (x i - x K) :=
      Finset.sum_nonneg fun i hi => sub_nonneg.mpr (hx (Finset.mem_range.mp hi).le)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
    have h3 : (((K + 1 : ℕ) : ℤ) - 1 - 2 * ((K : ℕ) : ℤ)) * x K = -((K : ℤ) * x K) := by
      push_cast
      ring
    rw [Finset.sum_range_succ, h1, h3]
    linarith

/-- The Casimir is at least `1 + min A B` times the charge squared plus the number of boxes. -/
theorem casimir_lower (A B : ℕ) (m : ℤ) (δ δ' : Diagram) :
    ((1 + min A B : ℕ) : ℤ) * (m ^ 2 + ∑ i ∈ range A, (row A δ i : ℤ) +
      ∑ j ∈ range B, (row B δ' j : ℤ)) ≤ casimirN (A + 1 + B) (assemble A B (m, δ, δ')) := by
  rw [casimir_assemble, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hcA : ((1 + min A B : ℕ) : ℤ) ≤ 1 + A := by push_cast; omega
  have hcB : ((1 + min A B : ℕ) : ℤ) ≤ 1 + B := by push_cast; omega
  have hSA : 0 ≤ ∑ i ∈ range A, (row A δ i : ℤ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hSB : 0 ≤ ∑ j ∈ range B, (row B δ' j : ℤ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have p2 : ((B : ℤ) + 1) * ∑ i ∈ range A, (row A δ i : ℤ) ≤
      ∑ i ∈ range A, ((A : ℤ) + B - 2 * i) * row A δ i := by
    have h : 0 ≤ ∑ i ∈ range A, ((A : ℤ) - 1 - 2 * i) * row A δ i :=
      cheb_sum (fun i => (row A δ i : ℤ))
        (fun a b hab => Nat.cast_le.mpr (row_anti A δ hab)) A
    have e : ∑ i ∈ range A, ((A : ℤ) + B - 2 * i) * row A δ i =
        ∑ i ∈ range A, ((A : ℤ) - 1 - 2 * i) * row A δ i +
          ((B : ℤ) + 1) * ∑ i ∈ range A, (row A δ i : ℤ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    linarith
  have p3 : ((A : ℤ) + 1) * ∑ j ∈ range B, (row B δ' j : ℤ) ≤
      ∑ j ∈ range B, ((A : ℤ) + B - 2 * j) * row B δ' j := by
    have h : 0 ≤ ∑ j ∈ range B, ((B : ℤ) - 1 - 2 * j) * row B δ' j :=
      cheb_sum (fun j => (row B δ' j : ℤ))
        (fun a b hab => Nat.cast_le.mpr (row_anti B δ' hab)) B
    have e : ∑ j ∈ range B, ((A : ℤ) + B - 2 * j) * row B δ' j =
        ∑ j ∈ range B, ((B : ℤ) - 1 - 2 * j) * row B δ' j +
          ((A : ℤ) + 1) * ∑ j ∈ range B, (row B δ' j : ℤ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    linarith
  have p1 : ((1 + min A B : ℕ) : ℤ) * m ^ 2 ≤
      m ^ 2 + ∑ i ∈ range A, (m + row A δ i) ^ 2 + ∑ j ∈ range B, (m - row B δ' j) ^ 2 := by
    rcases le_or_gt 0 m with hm | hm
    · have q : ∑ i ∈ range A, m ^ 2 ≤ ∑ i ∈ range A, (m + row A δ i) ^ 2 :=
        Finset.sum_le_sum fun i _ => by
          have := (Nat.cast_nonneg (row A δ i) : (0 : ℤ) ≤ row A δ i)
          nlinarith
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at q
      have q2 : 0 ≤ ∑ j ∈ range B, (m - row B δ' j) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have q3 : ((1 + min A B : ℕ) : ℤ) * m ^ 2 ≤ (1 + A) * m ^ 2 :=
        mul_le_mul_of_nonneg_right hcA (sq_nonneg m)
      linarith
    · have q : ∑ j ∈ range B, m ^ 2 ≤ ∑ j ∈ range B, (m - row B δ' j) ^ 2 :=
        Finset.sum_le_sum fun j _ => by
          have := (Nat.cast_nonneg (row B δ' j) : (0 : ℤ) ≤ row B δ' j)
          nlinarith
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at q
      have q2 : 0 ≤ ∑ i ∈ range A, (m + row A δ i) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have q3 : ((1 + min A B : ℕ) : ℤ) * m ^ 2 ≤ (1 + B) * m ^ 2 :=
        mul_le_mul_of_nonneg_right hcB (sq_nonneg m)
      linarith
  have r2 : ((1 + min A B : ℕ) : ℤ) * ∑ i ∈ range A, (row A δ i : ℤ) ≤
      ((B : ℤ) + 1) * ∑ i ∈ range A, (row A δ i : ℤ) :=
    mul_le_mul_of_nonneg_right (by linarith) hSA
  have r3 : ((1 + min A B : ℕ) : ℤ) * ∑ j ∈ range B, (row B δ' j : ℤ) ≤
      ((A : ℤ) + 1) * ∑ j ∈ range B, (row B δ' j : ℤ) :=
    mul_le_mul_of_nonneg_right (by linarith) hSB
  rw [mul_add, mul_add]
  linarith

/-! ## The partition function as a sum over sectors -/

/-- The number of rows above the middle row. -/
def up (N : ℕ) : ℕ := (N - 1) / 2

/-- The number of rows below the middle row. -/
def down (N : ℕ) : ℕ := N / 2

theorem up_down {N : ℕ} (hN : 1 ≤ N) : up N + 1 + down N = N := by
  unfold up down
  omega

open Classical in
/-- The summand of Migdal's sum for U(N), indexed by sectors. It vanishes unless both diagrams fit
beside the middle row. -/
def summand (N : ℕ) (t : ℝ) (g : Sector) : ℝ :=
  if Fits (up N) g.2.1 ∧ Fits (down N) g.2.2 then
    Real.exp (-(t / (2 * N) * casimirN N (assemble (up N) (down N) g)))
  else 0

/-- The sector of a highest weight. -/
def sectorMap (N : ℕ) (w : Weight N) : Sector := sectorOf (up N) (down N) (entry w.1)

theorem assemble_sectorMap {N : ℕ} (hN : 1 ≤ N) (w : Weight N) {i : ℕ} (hi : i < N) :
    assemble (up N) (down N) (sectorMap N w) i = entry w.1 i := by
  have h := up_down hN
  exact assemble_sectorOf _ _ _ (fun a b hab hb => entry_anti w hab (by omega)) (by omega)

theorem sectorMap_injective {N : ℕ} (hN : 1 ≤ N) : Function.Injective (sectorMap N) := by
  intro w₁ w₂ h
  apply Subtype.ext
  funext i
  have h1 := assemble_sectorMap hN w₁ i.isLt
  have h2 := assemble_sectorMap hN w₂ i.isLt
  rw [h] at h1
  have e := h1.symm.trans h2
  simpa only [entry, dif_pos i.isLt, Fin.eta] using e

theorem summand_sectorMap {N : ℕ} (hN : 1 ≤ N) (t : ℝ) (w : Weight N) :
    summand N t (sectorMap N w) = Real.exp (-(t / (2 * N) * casimir N w.1)) := by
  have hc : Fits (up N) (sectorMap N w).2.1 ∧ Fits (down N) (sectorMap N w).2.2 :=
    ⟨diffs_fits _ _, diffs_fits _ _⟩
  rw [summand, if_pos hc, casimir_entry, casimirN_congr fun i hi => assemble_sectorMap hN w hi]

theorem summand_support {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    Function.support (summand N t) ⊆ Set.range (sectorMap N) := by
  intro g hg
  have hfit : Fits (up N) g.2.1 ∧ Fits (down N) g.2.2 := by
    by_contra h
    exact hg (by rw [summand, if_neg h])
  have h := up_down hN
  refine ⟨⟨fun i => assemble (up N) (down N) g i,
    (assemble_antitone _ _ g).comp_monotone fun _ _ hab => hab⟩, ?_⟩
  have e : ∀ i ≤ up N + down N,
      entry (fun i : Fin N => assemble (up N) (down N) g i) i = assemble (up N) (down N) g i := by
    intro i hi
    rw [entry, dif_pos (show i < N by omega)]
  exact (sectorOf_congr e).trans (sectorOf_assemble _ _ g hfit.1 hfit.2)

/-- Migdal's sum, reindexed by sectors. -/
theorem torusZ_eq {N : ℕ} (hN : 1 ≤ N) (t : ℝ) : torusZ N t = ∑' g, summand N t g := by
  rw [torusZ, ← (sectorMap_injective hN).tsum_eq (summand_support hN t)]
  exact tsum_congr fun w => (summand_sectorMap hN t w).symm

/-! ## A bound uniform in `N` -/

theorem geom_le {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hx : x < 1) (V : ℕ) :
    ∑ c ∈ range V, y ^ c ≤ 1 + y / (1 - x) := by
  have hy1 : y < 1 := hyx.trans_lt hx
  have hpos : 0 < 1 - y := by linarith
  have h1 : ∑ c ∈ range V, y ^ c ≤ (1 - y)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hy0 hy1]
    exact (summable_geometric_of_lt_one hy0 hy1).sum_le_tsum _ fun c _ => pow_nonneg hy0 c
  have h2 : (1 - y)⁻¹ = 1 + y * (1 - y)⁻¹ := by
    have := mul_inv_cancel₀ hpos.ne'
    linear_combination this
  have h3 : (1 - y)⁻¹ ≤ (1 - x)⁻¹ := inv_anti₀ (by linarith) (by linarith)
  have h4 : y * (1 - y)⁻¹ ≤ y * (1 - x)⁻¹ := mul_le_mul_of_nonneg_left h3 hy0
  rw [div_eq_mul_inv]
  linarith

/-- The column counts of a diagram below height `M`. -/
def cols (M : ℕ) (δ : Diagram) (j : Fin M) : ℕ := δ j

/-- Young diagrams weighted by `x` per box form a convergent sum for `0 ≤ x < 1`. -/
theorem diagram_summable {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    Summable fun δ : Diagram => x ^ size δ := by
  refine summable_of_sum_le (c := Real.exp (x / (1 - x) ^ 2)) (fun δ => pow_nonneg h0 _)
    fun F => ?_
  obtain ⟨M, hM⟩ : ∃ M, ∀ δ ∈ F, Fits M δ := by
    refine ⟨F.sup fun δ => δ.support.sup id + 1, fun δ hδ j hj => ?_⟩
    by_contra hne
    have a : j ≤ δ.support.sup id := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hne)
    have b : δ.support.sup id + 1 ≤ F.sup fun δ : Diagram => δ.support.sup id + 1 :=
      Finset.le_sup (f := fun δ : Diagram => δ.support.sup id + 1) hδ
    omega
  obtain ⟨V, hV⟩ : ∃ V, ∀ δ ∈ F, ∀ j, δ j < V := by
    refine ⟨F.sup (fun δ : Diagram => δ.support.sup δ) + 1, fun δ hδ j => ?_⟩
    have b : δ.support.sup δ ≤ F.sup fun δ : Diagram => δ.support.sup δ :=
      Finset.le_sup (f := fun δ : Diagram => δ.support.sup δ) hδ
    by_cases hj : j ∈ δ.support
    · have a : δ j ≤ δ.support.sup δ := Finset.le_sup (f := δ) hj
      omega
    · rw [Finsupp.notMem_support_iff.mp hj]
      omega
  have hy : ∀ j : Fin M, 0 ≤ x ^ ((j : ℕ) + 1) := fun j => pow_nonneg h0 _
  have hφ : Set.InjOn (cols M) F := fun δ hδ δ' hδ' h => by
    ext j
    by_cases hj : j < M
    · exact congrFun h ⟨j, hj⟩
    · rw [hM δ hδ j (not_lt.mp hj), hM δ' hδ' j (not_lt.mp hj)]
  have hsize : ∀ δ ∈ F, x ^ size δ = ∏ j : Fin M, (x ^ ((j : ℕ) + 1)) ^ cols M δ j := by
    intro δ hδ
    rw [size_fits (hM δ hδ), ← Finset.prod_pow_eq_pow_sum,
      ← Fin.prod_univ_eq_prod_range (fun j => x ^ (δ j * (j + 1))) M]
    refine Finset.prod_congr rfl fun j _ => ?_
    show x ^ (δ j * ((j : ℕ) + 1)) = (x ^ ((j : ℕ) + 1)) ^ δ j
    rw [← pow_mul, mul_comm]
  calc ∑ δ ∈ F, x ^ size δ
      = ∑ a ∈ F.image (cols M), ∏ j : Fin M, (x ^ ((j : ℕ) + 1)) ^ a j := by
        rw [Finset.sum_image hφ]
        exact Finset.sum_congr rfl hsize
    _ ≤ ∑ a ∈ Fintype.piFinset fun _ : Fin M => range V,
          ∏ j : Fin M, (x ^ ((j : ℕ) + 1)) ^ a j := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => ?_)
          fun a _ _ => Finset.prod_nonneg fun j _ => pow_nonneg (hy j) _
        obtain ⟨δ, hδ, rfl⟩ := Finset.mem_image.mp ha
        exact Fintype.mem_piFinset.mpr fun j => Finset.mem_range.mpr (hV δ hδ j)
    _ = ∏ j : Fin M, ∑ c ∈ range V, (x ^ ((j : ℕ) + 1)) ^ c :=
        (Finset.prod_univ_sum (fun _ : Fin M => range V)
          fun j c => (x ^ ((j : ℕ) + 1)) ^ c).symm
    _ ≤ ∏ j : Fin M, (1 + x ^ ((j : ℕ) + 1) / (1 - x)) := by
        refine Finset.prod_le_prod (fun j _ => Finset.sum_nonneg fun c _ => pow_nonneg (hy j) _)
          fun j _ => geom_le (hy j) ?_ h1 V
        calc x ^ ((j : ℕ) + 1) = x ^ (j : ℕ) * x := pow_succ _ _
          _ ≤ 1 * x := mul_le_mul_of_nonneg_right (pow_le_one₀ h0 h1.le) h0
          _ = x := one_mul x
    _ ≤ Real.exp (∑ j : Fin M, x ^ ((j : ℕ) + 1) / (1 - x)) :=
        Real.prod_one_add_le_exp_sum _ fun j => div_nonneg (hy j) (by linarith)
    _ ≤ Real.exp (x / (1 - x) ^ 2) := by
        apply Real.exp_le_exp.mpr
        rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun j => x ^ (j + 1)) M]
        have hg : ∑ j ∈ range M, x ^ (j + 1) ≤ x / (1 - x) := by
          have h := (summable_geometric_of_lt_one h0 h1).sum_le_tsum (range M)
            fun c _ => pow_nonneg h0 c
          rw [tsum_geometric_of_lt_one h0 h1] at h
          calc ∑ j ∈ range M, x ^ (j + 1) = x * ∑ j ∈ range M, x ^ j := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ => by ring
            _ ≤ x * (1 - x)⁻¹ := mul_le_mul_of_nonneg_left h h0
            _ = x / (1 - x) := (div_eq_mul_inv _ _).symm
        calc (∑ j ∈ range M, x ^ (j + 1)) / (1 - x) ≤ x / (1 - x) / (1 - x) :=
              div_le_div_of_nonneg_right hg (by linarith)
          _ = x / (1 - x) ^ 2 := by rw [div_div, sq]


/-! ## Diagrams, partitions and covering maps -/

theorem size_eq (δ : Diagram) : size δ = ((Finsupp.toMultiset δ).map (· + 1)).sum := by
  rw [Finsupp.toMultiset_map, Finsupp.sum_toMultiset,
    Finsupp.sum_mapDomain_index (h := fun a n => n • a) (fun _ => zero_smul ℕ _)
      (fun _ _ _ => add_smul _ _ _), size]
  simp only [smul_eq_mul]

/-- The diagrams with `n` boxes correspond to the partitions of `n`: the parts are the column
heights. -/
def fiberEquiv (n : ℕ) : size ⁻¹' {n} ≃ Nat.Partition n where
  toFun δ := ⟨(Finsupp.toMultiset δ.1).map (· + 1), fun {i} hi => by
      obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp hi
      omega, by
      rw [← size_eq]
      exact δ.2⟩
  invFun p := ⟨Multiset.toFinsupp (p.parts.map (· - 1)), by
      show size _ = n
      rw [size_eq, Multiset.toFinsupp_toMultiset, Multiset.map_map]
      refine (congrArg Multiset.sum ((Multiset.map_congr rfl fun i hi => ?_).trans
        (Multiset.map_id _))).trans p.parts_sum
      have := p.parts_pos hi
      simp only [Function.comp_apply, id]
      omega⟩
  left_inv δ := by
    apply Subtype.ext
    show Multiset.toFinsupp (((Finsupp.toMultiset δ.1).map (· + 1)).map (· - 1)) = δ.1
    rw [Multiset.map_map,
      show ((· - 1) ∘ (· + 1) : ℕ → ℕ) = id from funext fun i => by simp, Multiset.map_id]
    exact Multiset.toFinsupp_eq_iff.mpr rfl
  right_inv p := by
    apply Nat.Partition.ext
    show (Finsupp.toMultiset (Multiset.toFinsupp (p.parts.map (· - 1)))).map (· + 1) = p.parts
    rw [Multiset.toFinsupp_toMultiset, Multiset.map_map]
    refine (Multiset.map_congr rfl fun i hi => ?_).trans (Multiset.map_id _)
    have := p.parts_pos hi
    simp only [Function.comp_apply, id]
    omega

/-- The generating function of the Young diagrams counts partitions. -/
theorem diagram_tsum {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    ∑' δ : Diagram, x ^ size δ = ∑' n : ℕ, (Fintype.card (Nat.Partition n) : ℝ) * x ^ n := by
  rw [← ((diagram_summable h0 h1).hasSum.tsum_fiberwise size).tsum_eq]
  refine tsum_congr fun n => ?_
  show ∑' δ : size ⁻¹' {n}, x ^ size δ.1 = (Fintype.card (Nat.Partition n) : ℝ) * x ^ n
  have e : ∀ δ : size ⁻¹' {n}, x ^ size δ.1 = x ^ n := fun δ => by
    rw [show size δ.1 = n from δ.2]
  rw [tsum_congr e, tsum_const, Nat.card_congr (fiberEquiv n), Nat.card_eq_fintype_card,
    nsmul_eq_mul]

/-- The cycle type identifies the conjugacy classes of permutations with the partitions. -/
theorem card_conjClasses (α : Type*) [Fintype α] [DecidableEq α] :
    Nat.card (ConjClasses (Equiv.Perm α)) = Fintype.card (Nat.Partition (Fintype.card α)) := by
  rw [← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.ofBijective
    (Quotient.lift (fun σ : Equiv.Perm α => σ.partition) fun a b h =>
      Equiv.Perm.partition_eq_of_isConj.mp h) ⟨?_, ?_⟩)
  · intro c₁ c₂ h
    obtain ⟨a, rfl⟩ := ConjClasses.mk_surjective c₁
    obtain ⟨b, rfl⟩ := ConjClasses.mk_surjective c₂
    have h' : a.partition = b.partition := h
    exact ConjClasses.mk_eq_mk_iff_isConj.mpr (Equiv.Perm.partition_eq_of_isConj.mpr h')
  · intro p
    have hsplit : p.parts.filter (fun b => 2 ≤ b) + p.parts.filter (fun b => ¬ 2 ≤ b) =
        p.parts := Multiset.filter_add_not _ _
    have hone : ∀ b ∈ p.parts.filter (fun b => ¬ 2 ≤ b), b = 1 := fun b hb => by
      have h1 := p.parts_pos (Multiset.mem_filter.mp hb).1
      have h2 := (Multiset.mem_filter.mp hb).2
      omega
    have hr := Multiset.eq_replicate_card.mpr hone
    have hrsum : (p.parts.filter (fun b => ¬ 2 ≤ b)).sum =
        Multiset.card (p.parts.filter (fun b => ¬ 2 ≤ b)) := by
      rw [hr, Multiset.sum_replicate, Multiset.card_replicate, smul_eq_mul, mul_one]
    have htot := congrArg Multiset.sum hsplit
    rw [Multiset.sum_add, p.parts_sum, hrsum] at htot
    obtain ⟨g, hg⟩ := (Equiv.Perm.exists_with_cycleType_iff α
      (m := p.parts.filter (fun b => 2 ≤ b))).mpr
      ⟨by omega, fun a ha => (Multiset.mem_filter.mp ha).2⟩
    refine ⟨ConjClasses.mk g, ?_⟩
    show g.partition = p
    apply Nat.Partition.ext
    have hcard : Multiset.card (p.parts.filter (fun b => ¬ 2 ≤ b)) =
        Fintype.card α - (p.parts.filter (fun b => 2 ≤ b)).sum := by omega
    rw [Equiv.Perm.parts_partition, hg, ← Equiv.Perm.sum_cycleType, hg, ← hcard, ← hr]
    exact hsplit

/-- The commuting pairs of permutations of `n` sheets number `p(n) · n!`. A commuting pair is a
homomorphism from the fundamental group `ℤ²` of the torus to the permutations of the sheets: the
monodromy of an `n`-sheeted covering map of the torus with labelled sheets. -/
theorem commuting_pairs (n : ℕ) :
    Nat.card {p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) // Commute p.1 p.2} =
      Fintype.card (Nat.Partition n) * n ! := by
  rw [card_comm_eq_card_conjClasses_mul_card, card_conjClasses, Nat.card_perm, Fintype.card_fin,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The diagram sum is the sum over covering maps of the torus, each weighted by the inverse of its
number of automorphisms and by `x` per sheet. -/
theorem strings_tsum {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    ∑' δ : Diagram, x ^ size δ = ∑' n : ℕ,
      (Nat.card {p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) // Commute p.1 p.2} : ℝ) / n ! *
        x ^ n := by
  rw [diagram_tsum h0 h1]
  refine tsum_congr fun n => ?_
  rw [commuting_pairs, Nat.cast_mul,
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]


end
end Theory.EuclideanWord.Strings
end

/- math/ModularSpectrum.lean -/
section
/-!
# A thermal bound from the two-temperature modular identity

The index labels states individually, so multiplicities are counted. The
chiral energies are cylinder energies after the Casimir shift. Assume a
joint vacuum, a lower bound in each sector, convergence at all positive
temperatures and the modular S identity with independent left and right
inverse temperatures. No factorization of the spectrum is required.
-/

namespace Theory.ModularSpectrum
noncomputable section
open Real

def dual (b : ℝ) := 4*π^2 / b
def scale (c : ℝ) := π^2*c/6

variable {ι : Type*} {c : ℝ}

def weight (p q : ι → ℝ) (b d : ℝ) (i : ι) := exp (-b*p i - d*q i)
def partition (p q : ι → ℝ) (b d : ℝ) := ∑' i, weight p q b d i

structure Spectrum (ι : Type*) (c : ℝ) where
  p : ι → ℝ
  q : ι → ℝ
  positive : 0 < c
  floor : ∀ i, -c/24 ≤ p i ∧ -c/24 ≤ q i
  vac : ι
  ground : p vac = -c/24 ∧ q vac = -c/24
  finite : ∀ b d, 0 < b → 0 < d → Summable (weight p q b d)
  modular : ∀ b d, 0 < b → 0 < d →
    partition p q b d = partition p q (dual b) (dual d)

namespace Spectrum

variable (S : Spectrum ι c)

def cost := log (partition S.p S.q 1 1)

theorem vacuum {b d : ℝ} (hb : 0 < b) (hd : 0 < d) :
    exp ((b+d)*c/24) ≤ partition S.p S.q b d := by
  have h := (S.finite b d hb hd).le_tsum S.vac (fun _ _ => (exp_pos _).le)
  rw [weight,S.ground.1,S.ground.2] at h
  exact le_trans (le_of_eq (congrArg Real.exp (by ring))) h

theorem one : 1 ≤ partition S.p S.q 1 1 :=
  (one_le_exp_iff.mpr (by have := S.positive;positivity)).trans (S.vacuum one_pos one_pos)

theorem cost_nonneg : 0 ≤ S.cost := log_nonneg S.one

/-- At low temperature factor out the vacuum and dominate the remaining
terms by one fixed convergent partition function. -/
theorem cold {b d : ℝ} (hb : 1 ≤ b) (hd : 1 ≤ d) :
    partition S.p S.q b d ≤ exp ((b+d)*c/24 + S.cost) := by
  have h := S.finite 1 1 one_pos one_pos
  rw [exp_add,cost,exp_log (one_pos.trans_le S.one),partition,partition,← h.tsum_mul_left]
  refine (S.finite b d (one_pos.trans_le hb) (one_pos.trans_le hd)).tsum_le_tsum
    (fun i => ?_) (h.mul_left _)
  simp only [weight,← exp_add,exp_le_exp]
  have hp := mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr (S.floor i).1)
  have hq := mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr (S.floor i).2)
  linarith [S.positive]

theorem hot {b d : ℝ} (hb : 0 < b) (hd : 0 < d) (hb' : b ≤ 4*π^2) (hd' : d ≤ 4*π^2) :
    exp (scale c/b + scale c/d) ≤ partition S.p S.q b d ∧
    partition S.p S.q b d ≤ exp (scale c/b + scale c/d + S.cost) := by
  have h (x : ℝ) (hx : 0 < x) (hm : x ≤ 4*π^2) : 1 ≤ dual x := by
    rw [dual,le_div_iff₀ hx,one_mul]
    exact hm
  have u := h b hb hb'
  have v := h d hd hd'
  rw [S.modular b d hb hd,show scale c/b + scale c/d = (dual b + dual d)*c/24 by
    unfold scale dual;ring]
  exact ⟨S.vacuum (one_pos.trans_le u) (one_pos.trans_le v),S.cold u v⟩

end Spectrum

end
end Theory.ModularSpectrum
end

/- math/ThermalEta.lean -/
section
/-!
# The Dedekind product at a positive inverse temperature

The parameter on the upper half-plane is i b/(2π). We use the
positive real product, so the modular weight is a positive square root.
-/
namespace Theory.ThermalCircle
noncomputable section
set_option autoImplicit false
open ModularSpectrum ModularForm Real

def tau (b : ℝ) : ℂ := (↑(b/(2*π)) : ℂ) * Complex.I

def level (b a : ℝ) (n : ℕ) := exp (-b*((n:ℝ)+a))

def euler (b : ℝ) := ∏' n, (1 - level b 1 n)

def dedekind (b : ℝ) := exp (-b/24) * euler b

variable {b : ℝ}

theorem level_sum (hb : 0 < b) (a : ℝ) : Summable (level b a) := by
  have h := summable_geometric_of_lt_one (exp_pos (-b)).le (exp_lt_one_iff.mpr (neg_neg_of_pos hb))
  refine (h.mul_right (exp (-b*a))).congr fun n => ?_
  rw [level,← exp_nat_mul,← exp_add]
  ring_nf

theorem level_test (hb : 0 < b) (a s : ℝ) :
    Multipliable (fun n => 1 + s * level b a n) :=
  multipliable_one_add_of_summable ((level_sum hb a).mul_left s).norm

theorem euler_product (hb : 0 < b) :
    HasProd (fun n => 1 - level b 1 n) (euler b) := by
  simpa only [neg_one_mul,sub_eq_add_neg,euler] using (level_test hb 1 (-1)).hasProd

theorem upper (hb : 0 < b) : tau b ∈ UpperHalfPlane.upperHalfPlaneSet := by
  change 0 < (tau b).im
  simp only [tau,Complex.mul_I_im,Complex.ofReal_re]
  positivity

theorem phase (b : ℝ) :
    2 * (π:ℂ) * Complex.I * tau b = ↑(-b) := by
  have u : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  rw [tau,← mul_assoc,mul_right_comm _ Complex.I, mul_assoc,Complex.I_mul_I]
  push_cast
  field_simp

theorem eta_real (hb : 0 < b) : eta (tau b) = (dedekind b:ℂ) := by
  have f : Function.Periodic.qParam 24 (tau b) = (↑(exp (-b/24)) : ℂ) := by
    rw [Function.Periodic.qParam,phase,Complex.ofReal_exp]
    push_cast
    rfl
  have g (n : ℕ) : eta_q n (tau b) = (↑(level b 1 n) : ℂ) := by
    rw [eta_q_eq_pow,phase,← Complex.ofReal_exp,← Complex.ofReal_pow,
      ← exp_nat_mul,level,Nat.cast_succ,mul_comm]
  have h := (euler_product hb).map Complex.ofRealHom Complex.continuous_ofReal
  rw [eta,f,dedekind,Complex.ofReal_mul]
  congr 1
  apply HasProd.tprod_eq
  simpa only [Function.comp_def,Complex.ofRealHom_eq_coe,Complex.ofReal_sub,
    Complex.ofReal_one,g] using h

theorem positive (hb : 0 < b) : 0 < dedekind b := by
  have a : dedekind b ≠ 0 := Complex.ofReal_ne_zero.mp (by
    rw [← eta_real hb]
    exact eta_ne_zero (upper hb))
  refine lt_of_le_of_ne (mul_nonneg (exp_pos _).le (tprod_nonneg fun n => ?_)) (Ne.symm a)
  rw [sub_nonneg,level,exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

theorem dual_pos (hb : 0 < b) : 0 < dual b := by unfold dual; positivity

theorem inversion (hb : 0 < b) : tau (dual b) = -1 / tau b := by
  have u : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have v : (b:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  rw [eq_div_iff (show tau b ≠ 0 from
    UpperHalfPlane.ne_zero ⟨_,upper hb⟩),tau,tau,dual,mul_mul_mul_comm,Complex.I_mul_I]
  push_cast
  field_simp
  norm_num

theorem sqrt_size (z : ℂ) : ‖Complex.sqrt z‖ = √‖z‖ := by
  rw [Complex.sqrt,Real.sqrt_eq_rpow,← Complex.norm_cpow_real]
  simp [one_div]

theorem exchange (hb : 0 < b) :
    dedekind (dual b) = √(b/(2*π)) * dedekind b := by
  have e : eta (tau (dual b)) =
      (Complex.sqrt Complex.I)⁻¹ * (Complex.sqrt (tau b) * eta (tau b)) := by
    rw [inversion hb]
    exact eta_comp_eq_csqrt_I_inv (upper hb)
  have ht : ‖tau b‖ = b/(2*π) := by
    rw [tau,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  rw [eta_real (dual_pos hb),eta_real hb] at e
  simpa only [norm_mul,norm_inv,sqrt_size,Complex.norm_I,
    ht,Real.sqrt_one,inv_one,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (positive hb),abs_of_pos (positive (dual_pos hb))] using congrArg norm e

end
end Theory.ThermalCircle
end

/- math/EuclideanWordBosons.lean lines 35-190, 305-311, 377-378 -/
section
namespace Theory.EuclideanWord.Strings
noncomputable section
set_option autoImplicit false

open Filter Topology Finset
open scoped Nat Real

/-! ## Euler's product -/

theorem size_zero : size 0 = 0 := Finsupp.sum_zero_index

theorem size_add (δ₁ δ₂ : Diagram) : size (δ₁ + δ₂) = size δ₁ + size δ₂ :=
  Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _

theorem size_single (a n : ℕ) : size (Finsupp.single a n) = n * (a + 1) :=
  Finsupp.sum_single_index (zero_mul _)

theorem diagram_erase_add (δ : Diagram) (a : ℕ) : δ.erase a + Finsupp.single a (δ a) = δ := by
  ext j
  by_cases h : j = a
  · subst h
    simp
  · simp [Finsupp.erase_ne h, Ne.symm h]

/-- The weight `x^{|δ|}`, kept only on the diagrams whose column heights `j + 1` have `j ∈ s`. -/
def trunc (x : ℝ) (s : Finset ℕ) (δ : Diagram) : ℝ := if δ.support ⊆ s then x ^ size δ else 0

theorem trunc_nonneg {x : ℝ} (h0 : 0 ≤ x) (s : Finset ℕ) (δ : Diagram) : 0 ≤ trunc x s δ := by
  unfold trunc
  split_ifs
  · exact pow_nonneg h0 _
  · exact le_rfl

theorem trunc_support {x : ℝ} {s : Finset ℕ} {δ : Diagram} (h : trunc x s δ ≠ 0) :
    δ.support ⊆ s := by
  by_contra hc
  exact h (if_neg hc)

/-- Euler's product for finitely many column heights. -/
theorem trunc_hasSum {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (s : Finset ℕ) :
    HasSum (trunc x s) (∏ k ∈ s, (1 - x ^ (k + 1))⁻¹) := by
  induction s using Finset.induction_on with
  | empty =>
    have e : trunc x ∅ = fun δ => if δ = 0 then 1 else 0 := by
      funext δ
      by_cases h : δ = 0
      · subst h
        simp [trunc, size_zero]
      · simp [trunc, h]
    rw [e, Finset.prod_empty]
    exact hasSum_ite_eq 0 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hr0 : 0 ≤ x ^ (a + 1) := pow_nonneg h0 _
    have hr1 : x ^ (a + 1) < 1 := pow_lt_one₀ h0 h1 (Nat.succ_ne_zero a)
    have hg := hasSum_geometric_of_lt_one hr0 hr1
    have hp := hg.mul ih (hg.summable.mul_of_nonneg ih.summable (fun n => pow_nonneg hr0 n)
      (trunc_nonneg h0 s))
    refine (hasSum_iff_hasSum_of_ne_zero_bij
      (g := fun p : ℕ × Diagram => (x ^ (a + 1)) ^ p.1 * trunc x s p.2)
      (fun p => p.1.2 + Finsupp.single a p.1.1) ?_ ?_ ?_).mpr hp
    · rintro ⟨⟨n₁, δ₁⟩, h₁⟩ ⟨⟨n₂, δ₂⟩, h₂⟩ h
      have s₁ : δ₁.support ⊆ s :=
        trunc_support (right_ne_zero_of_mul (Function.mem_support.mp h₁))
      have s₂ : δ₂.support ⊆ s :=
        trunc_support (right_ne_zero_of_mul (Function.mem_support.mp h₂))
      have z₁ : δ₁ a = 0 := Finsupp.notMem_support_iff.mp fun h' => ha (s₁ h')
      have z₂ : δ₂ a = 0 := Finsupp.notMem_support_iff.mp fun h' => ha (s₂ h')
      have h' : δ₁ + Finsupp.single a n₁ = δ₂ + Finsupp.single a n₂ := h
      have hn : n₁ = n₂ := by
        have := congrArg (fun δ : Diagram => δ a) h'
        simpa [z₁, z₂] using this
      subst hn
      have hd : δ₁ = δ₂ := add_right_cancel h'
      subst hd
      rfl
    · intro δ hδ
      have hs := trunc_support (Function.mem_support.mp hδ)
      have hes : (δ.erase a).support ⊆ s := by
        intro j hj
        rw [Finsupp.support_erase, Finset.mem_erase] at hj
        exact (Finset.mem_insert.mp (hs hj.2)).resolve_left hj.1
      have hval : (x ^ (a + 1)) ^ (δ a) * trunc x s (δ.erase a) = trunc x (insert a s) δ := by
        rw [trunc, trunc, if_pos hes, if_pos hs]
        conv_rhs => rw [← diagram_erase_add δ a]
        rw [size_add, size_single, pow_add x (size (δ.erase a)) (δ a * (a + 1)),
          mul_comm (δ a) (a + 1), pow_mul x (a + 1) (δ a)]
        ring
      have hne : (x ^ (a + 1)) ^ (δ a) * trunc x s (δ.erase a) ≠ 0 := by
        rw [hval]
        exact Function.mem_support.mp hδ
      exact ⟨⟨(δ a, δ.erase a), Function.mem_support.mpr hne⟩, diagram_erase_add δ a⟩
    · rintro ⟨⟨n, δ'⟩, hq⟩
      have hs' : δ'.support ⊆ s :=
        trunc_support (right_ne_zero_of_mul (Function.mem_support.mp hq))
      have hsub : (δ' + Finsupp.single a n).support ⊆ insert a s := by
        intro j hj
        rcases Finset.mem_union.mp (Finsupp.support_add hj) with h | h
        · exact Finset.mem_insert_of_mem (hs' h)
        · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h)]
          exact Finset.mem_insert_self a s
      show trunc x (insert a s) (δ' + Finsupp.single a n) = (x ^ (a + 1)) ^ n * trunc x s δ'
      rw [trunc, trunc, if_pos hsub, if_pos hs', size_add, size_single,
        pow_add x (size δ') (n * (a + 1)), mul_comm n (a + 1), pow_mul x (a + 1) n]
      ring

/-- **Euler's product.** For `0 ≤ x < 1` the Young diagrams, weighted by `x` per box, sum to
`∏_{k ≥ 1} (1 - x^k)⁻¹`. -/
theorem euler_diagrams {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    HasProd (fun k : ℕ => (1 - x ^ (k + 1))⁻¹) (∑' δ : Diagram, x ^ size δ) := by
  have key : Tendsto (fun s : Finset ℕ => ∑' δ, trunc x s δ) atTop
      (𝓝 (∑' δ : Diagram, x ^ size δ)) := by
    refine tendsto_tsum_of_dominated_convergence (diagram_summable h0 h1) (fun δ => ?_)
      (Eventually.of_forall fun s δ => ?_)
    · show Tendsto (fun s => trunc x s δ) atTop (𝓝 (x ^ size δ))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop δ.support] with s hs
      exact (if_pos (show δ.support ⊆ s from hs)).symm
    · show ‖trunc x s δ‖ ≤ x ^ size δ
      unfold trunc
      split_ifs
      · exact (Real.norm_of_nonneg (pow_nonneg h0 _)).le
      · rw [norm_zero]
        exact pow_nonneg h0 _
  exact key.congr fun s => (trunc_hasSum h0 h1 s).tsum_eq

theorem level_eq (b : ℝ) (k : ℕ) : ThermalCircle.level b 1 k = Real.exp (-b) ^ (k + 1) := by
  rw [ThermalCircle.level, ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- At `x = e^{-b}` the diagram sum is the inverse of the Dedekind product
`φ(b) = ∏_{k ≥ 1} (1 - e^{-b k})` of `ThermalEta`. -/
theorem diagrams_euler {b : ℝ} (hb : 0 < b) :
    ∑' δ : Diagram, Real.exp (-b) ^ size δ = (ThermalCircle.euler b)⁻¹ := by
  have h0 : 0 ≤ Real.exp (-b) := (Real.exp_pos _).le
  have h1 : Real.exp (-b) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hm := (ThermalCircle.euler_product hb).mul (euler_diagrams h0 h1)
  have e : (fun k : ℕ => (1 - ThermalCircle.level b 1 k) * (1 - Real.exp (-b) ^ (k + 1))⁻¹) =
      fun _ => (1 : ℝ) := by
    funext k
    rw [level_eq, mul_inv_cancel₀ (sub_pos.mpr (pow_lt_one₀ h0 h1 (Nat.succ_ne_zero k))).ne']
  have h1' : HasProd
      (fun k : ℕ => (1 - ThermalCircle.level b 1 k) * (1 - Real.exp (-b) ^ (k + 1))⁻¹) 1 := by
    rw [e]
    exact hasProd_one
  exact eq_inv_of_mul_eq_one_right (hm.unique h1')

theorem euler_pos {b : ℝ} (hb : 0 < b) : 0 < ThermalCircle.euler b := by
  have h0 : 0 ≤ Real.exp (-b) := (Real.exp_pos _).le
  have h1 : Real.exp (-b) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hle := (diagram_summable h0 h1).le_tsum 0 fun δ _ => pow_nonneg h0 (size δ)
  rw [diagrams_euler hb, size_zero, pow_zero] at hle
  exact inv_pos.mp (lt_of_lt_of_le one_pos hle)


theorem size_pos {δ : Diagram} (h : δ ≠ 0) : 0 < size δ := by
  obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr h
  have hle : δ j * (j + 1) ≤ size δ :=
    Finset.single_le_sum (f := fun j => δ j * (j + 1)) (fun _ _ => Nat.zero_le _) hj
  exact lt_of_lt_of_le (Nat.mul_pos (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj))
    j.succ_pos) hle


end
end Theory.EuclideanWord.Strings
end

/- math/EuclideanWordSUStrings.lean lines 30-348, 395-412, 476-477 -/
section
namespace Theory.EuclideanWord.Strings
noncomputable section
set_option autoImplicit false

open Filter Topology Finset
open scoped Nat Real

/-! ## Migdal's partition function for SU(N) -/

/-- The quadratic Casimir of SU(N) on the highest weight `w`, normalized like `casimir`: the U(N)
Casimir minus the square of the U(1) charge over `N`. -/
def casimirSU (N : ℕ) (w : Fin N → ℤ) : ℝ := (casimir N w : ℝ) - ((∑ i, w i : ℤ) : ℝ) ^ 2 / N

/-- Migdal's partition function of SU(N) on a torus, `t = λ · area`. The irreducible
representations are the highest weights whose last entry is zero. -/
def torusZSU (N : ℕ) (t : ℝ) : ℝ :=
  ∑' w : {w : Weight N // entry w.1 (N - 1) = 0}, Real.exp (-(t / (2 * N) * casimirSU N w.1.1))

/-- The SU(N) Casimir of a sequence, read on its first `N` entries. -/
def casimirSUseq (N : ℕ) (v : ℕ → ℤ) : ℝ :=
  (casimirN N v : ℝ) - ((∑ i ∈ range N, v i : ℤ) : ℝ) ^ 2 / N

theorem sum_entry (N : ℕ) (w : Fin N → ℤ) : ∑ i, w i = ∑ i ∈ range N, entry w i := by
  rw [← Fin.sum_univ_eq_sum_range (entry w) N]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [entry, dif_pos i.isLt]

theorem casimirSU_entry (N : ℕ) (w : Fin N → ℤ) : casimirSU N w = casimirSUseq N (entry w) := by
  rw [casimirSU, casimirSUseq, casimir_entry, sum_entry]

theorem casimirN_shift (N : ℕ) (v : ℕ → ℤ) (c : ℤ) :
    casimirN N (fun i => v i - c) = casimirN N v - 2 * c * ∑ i ∈ range N, v i + N * c ^ 2 := by
  have h0 : ∑ i ∈ range N, ((N : ℤ) - 1 - 2 * i) = 0 := by rw [sum_lin]; ring
  have e1 : casimirN N (fun i => v i - c) = ∑ i ∈ range N, (v i * (v i + N - 1 - 2 * (i : ℤ)) +
      (c ^ 2 - 2 * c * v i) - c * ((N : ℤ) - 1 - 2 * i)) := by
    show ∑ i ∈ range N, (v i - c) * ((v i - c) + N - 1 - 2 * (i : ℤ)) = _
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h0,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, ← Finset.mul_sum, casimirN,
    nsmul_eq_mul]
  ring

/-- The SU(N) Casimir does not change when every entry is shifted by the same integer. -/
theorem casimirSUseq_shift {N : ℕ} (hN : 1 ≤ N) (v : ℕ → ℤ) (c : ℤ) :
    casimirSUseq N (fun i => v i - c) = casimirSUseq N v := by
  have hs : ∑ i ∈ range N, (v i - c) = ∑ i ∈ range N, v i - N * c := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  show (casimirN N (fun i => v i - c) : ℝ) - ((∑ i ∈ range N, (v i - c) : ℤ) : ℝ) ^ 2 / N =
    (casimirN N v : ℝ) - ((∑ i ∈ range N, v i : ℤ) : ℝ) ^ 2 / N
  rw [casimirN_shift, hs]
  generalize ∑ i ∈ range N, v i = S
  generalize casimirN N v = X
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hNN : (N : ℝ) * (N : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hN'
  push_cast
  linear_combination (2 * (c : ℝ) * (S : ℝ) - (N : ℝ) * (c : ℝ) ^ 2) * hNN

theorem casimirSUseq_congr {N : ℕ} {u v : ℕ → ℤ} (h : ∀ i < N, u i = v i) :
    casimirSUseq N u = casimirSUseq N v := by
  rw [casimirSUseq, casimirSUseq, casimirN_congr h,
    Finset.sum_congr rfl fun i hi => h i (Finset.mem_range.mp hi)]

/-! ## The SU(N) Casimir relative to the middle row -/

theorem assemble_charge (A B : ℕ) (m : ℤ) (δ δ' : Diagram) (i : ℕ) :
    assemble A B (m, δ, δ') i = m + assemble A B (0, δ, δ') i := by
  rw [assemble_mk, assemble_mk]
  split_ifs <;> ring

theorem sum_assemble (A B : ℕ) (m : ℤ) (δ δ' : Diagram) :
    ∑ i ∈ range (A + 1 + B), assemble A B (m, δ, δ') i =
      ((A + 1 + B : ℕ) : ℤ) * m + ∑ i ∈ range A, (row A δ i : ℤ) -
        ∑ j ∈ range B, (row B δ' j : ℤ) := by
  rw [sum_split]
  have h1 : ∑ i ∈ range A, assemble A B (m, δ, δ') i = ∑ i ∈ range A, (m + row A δ i) :=
    Finset.sum_congr rfl fun i hi => assemble_low m δ δ' (Finset.mem_range.mp hi).le
  have h2 : ∑ j ∈ range B, assemble A B (m, δ, δ') (A + B - j) =
      ∑ j ∈ range B, (m - row B δ' j) :=
    Finset.sum_congr rfl fun j hj => assemble_high m δ δ' (Finset.mem_range.mp hj).le
  rw [h1, h2, assemble_low m δ δ' le_rfl, row_of_le δ le_rfl, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const, Finset.card_range,
    Finset.card_range, nsmul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

/-- `N` times the SU(N) Casimir of a weight with zero middle row is at least
`N (1 + min A B)(|λ| + |μ|)`. -/
theorem casimirSU_lower (A B : ℕ) (δ δ' : Diagram) :
    ((A + 1 + B : ℕ) : ℤ) * ((1 + min A B : ℕ) : ℤ) *
        (∑ i ∈ range A, (row A δ i : ℤ) + ∑ j ∈ range B, (row B δ' j : ℤ)) ≤
      ((A + 1 + B : ℕ) : ℤ) * casimirN (A + 1 + B) (assemble A B (0, δ, δ')) -
        (∑ i ∈ range (A + 1 + B), assemble A B (0, δ, δ') i) ^ 2 := by
  rw [casimir_assemble, sum_assemble]
  simp only [zero_add, zero_sub, neg_sq, mul_zero]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hcA : ((1 + min A B : ℕ) : ℤ) ≤ 1 + A := by push_cast; omega
  have hcB : ((1 + min A B : ℕ) : ℤ) ≤ 1 + B := by push_cast; omega
  have hSA : 0 ≤ ∑ i ∈ range A, (row A δ i : ℤ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hSB : 0 ≤ ∑ j ∈ range B, (row B δ' j : ℤ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hQA : 0 ≤ ∑ i ∈ range A, (row A δ i : ℤ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hQB : 0 ≤ ∑ j ∈ range B, (row B δ' j : ℤ) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have p2 : ((B : ℤ) + 1) * ∑ i ∈ range A, (row A δ i : ℤ) ≤
      ∑ i ∈ range A, ((A : ℤ) + B - 2 * i) * row A δ i := by
    have h : 0 ≤ ∑ i ∈ range A, ((A : ℤ) - 1 - 2 * i) * row A δ i :=
      cheb_sum (fun i => (row A δ i : ℤ))
        (fun a b hab => Nat.cast_le.mpr (row_anti A δ hab)) A
    have e : ∑ i ∈ range A, ((A : ℤ) + B - 2 * i) * row A δ i =
        ∑ i ∈ range A, ((A : ℤ) - 1 - 2 * i) * row A δ i +
          ((B : ℤ) + 1) * ∑ i ∈ range A, (row A δ i : ℤ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    linarith
  have p3 : ((A : ℤ) + 1) * ∑ j ∈ range B, (row B δ' j : ℤ) ≤
      ∑ j ∈ range B, ((A : ℤ) + B - 2 * j) * row B δ' j := by
    have h : 0 ≤ ∑ j ∈ range B, ((B : ℤ) - 1 - 2 * j) * row B δ' j :=
      cheb_sum (fun j => (row B δ' j : ℤ))
        (fun a b hab => Nat.cast_le.mpr (row_anti B δ' hab)) B
    have e : ∑ j ∈ range B, ((A : ℤ) + B - 2 * j) * row B δ' j =
        ∑ j ∈ range B, ((B : ℤ) - 1 - 2 * j) * row B δ' j +
          ((A : ℤ) + 1) * ∑ j ∈ range B, (row B δ' j : ℤ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    linarith
  have cs1 : (∑ i ∈ range A, (row A δ i : ℤ)) ^ 2 ≤ A * ∑ i ∈ range A, (row A δ i : ℤ) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := range A) (f := fun i => (row A δ i : ℤ))
    rwa [Finset.card_range] at h
  have cs2 : (∑ j ∈ range B, (row B δ' j : ℤ)) ^ 2 ≤
      B * ∑ j ∈ range B, (row B δ' j : ℤ) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := range B) (f := fun j => (row B δ' j : ℤ))
    rwa [Finset.card_range] at h
  have hn : ((A + 1 + B : ℕ) : ℤ) = (A : ℤ) + 1 + B := by push_cast; ring
  rw [hn]
  have n0 : (0 : ℤ) ≤ (A : ℤ) + 1 + B := by positivity
  have i1 : ((A : ℤ) + 1 + B) * (((1 + min A B : ℕ) : ℤ) * ∑ i ∈ range A, (row A δ i : ℤ)) ≤
      ((A : ℤ) + 1 + B) * ∑ i ∈ range A, ((A : ℤ) + B - 2 * i) * row A δ i := by
    refine mul_le_mul_of_nonneg_left ?_ n0
    calc ((1 + min A B : ℕ) : ℤ) * ∑ i ∈ range A, (row A δ i : ℤ)
        ≤ ((B : ℤ) + 1) * ∑ i ∈ range A, (row A δ i : ℤ) :=
          mul_le_mul_of_nonneg_right (by linarith) hSA
      _ ≤ _ := p2
  have i2 : ((A : ℤ) + 1 + B) * (((1 + min A B : ℕ) : ℤ) * ∑ j ∈ range B, (row B δ' j : ℤ)) ≤
      ((A : ℤ) + 1 + B) * ∑ j ∈ range B, ((A : ℤ) + B - 2 * j) * row B δ' j := by
    refine mul_le_mul_of_nonneg_left ?_ n0
    calc ((1 + min A B : ℕ) : ℤ) * ∑ j ∈ range B, (row B δ' j : ℤ)
        ≤ ((A : ℤ) + 1) * ∑ j ∈ range B, (row B δ' j : ℤ) :=
          mul_le_mul_of_nonneg_right (by linarith) hSB
      _ ≤ _ := p3
  have i3 : (A : ℤ) * ∑ i ∈ range A, (row A δ i : ℤ) ^ 2 ≤
      ((A : ℤ) + 1 + B) * ∑ i ∈ range A, (row A δ i : ℤ) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℤ) B]) hQA
  have i4 : (B : ℤ) * ∑ j ∈ range B, (row B δ' j : ℤ) ^ 2 ≤
      ((A : ℤ) + 1 + B) * ∑ j ∈ range B, (row B δ' j : ℤ) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℤ) A]) hQB
  have i5 : 0 ≤ (∑ i ∈ range A, (row A δ i : ℤ)) * ∑ j ∈ range B, (row B δ' j : ℤ) :=
    mul_nonneg hSA hSB
  linarith

/-! ## The partition function as a sum over pairs of diagrams -/

open Classical in
/-- The summand of Migdal's sum for SU(N), indexed by the two diagrams of a weight with zero middle
row. It vanishes unless both diagrams fit beside the middle row. -/
def summandSU (N : ℕ) (t : ℝ) (d : Diagram × Diagram) : ℝ :=
  if Fits (up N) d.1 ∧ Fits (down N) d.2 then
    Real.exp (-(t / (2 * N) * casimirSUseq N (assemble (up N) (down N) (0, d.1, d.2))))
  else 0

theorem summandSU_of_fits {N : ℕ} {t : ℝ} {δ δ' : Diagram} (h1 : Fits (up N) δ)
    (h2 : Fits (down N) δ') : summandSU N t (δ, δ') =
      Real.exp (-(t / (2 * N) * casimirSUseq N (assemble (up N) (down N) (0, δ, δ')))) :=
  if_pos ⟨h1, h2⟩

theorem summandSU_of_fits' {N : ℕ} {t : ℝ} {d : Diagram × Diagram} (h1 : Fits (up N) d.1)
    (h2 : Fits (down N) d.2) : summandSU N t d =
      Real.exp (-(t / (2 * N) * casimirSUseq N (assemble (up N) (down N) (0, d.1, d.2)))) :=
  if_pos ⟨h1, h2⟩

theorem summandSU_of_not_fits {N : ℕ} {t : ℝ} {d : Diagram × Diagram}
    (h : ¬ (Fits (up N) d.1 ∧ Fits (down N) d.2)) : summandSU N t d = 0 :=
  if_neg h

/-- The two diagrams of an SU(N) highest weight, read relative to its middle row. -/
def diagMap (N : ℕ) (w : {w : Weight N // entry w.1 (N - 1) = 0}) : Diagram × Diagram :=
  (sectorMap N w.1).2

theorem diagMap_injective {N : ℕ} (hN : 1 ≤ N) : Function.Injective (diagMap N) := by
  intro w₁ w₂ h
  have h' : (sectorMap N w₁.1).2 = (sectorMap N w₂.1).2 := h
  have key : ∀ w : {w : Weight N // entry w.1 (N - 1) = 0}, (sectorMap N w.1).1 +
      assemble (up N) (down N) (0, (sectorMap N w.1).2.1, (sectorMap N w.1).2.2) (N - 1) = 0 := by
    intro w
    have e := (assemble_sectorMap hN w.1 (show N - 1 < N by omega)).trans w.2
    exact (assemble_charge (up N) (down N) (sectorMap N w.1).1 (sectorMap N w.1).2.1
      (sectorMap N w.1).2.2 (N - 1)).symm.trans e
  have hm : (sectorMap N w₁.1).1 = (sectorMap N w₂.1).1 := by
    have k1 := key w₁
    have k2 := key w₂
    rw [h'] at k1
    linarith
  exact Subtype.ext (sectorMap_injective hN (Prod.ext hm h'))

theorem summandSU_support {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    Function.support (summandSU N t) ⊆ Set.range (diagMap N) := by
  intro d hd
  have hfit : Fits (up N) d.1 ∧ Fits (down N) d.2 := by
    by_contra h
    exact hd (summandSU_of_not_fits h)
  have hNe := up_down hN
  obtain ⟨c, hc⟩ : ∃ c : ℤ, c = -assemble (up N) (down N) (0, d.1, d.2) (N - 1) := ⟨_, rfl⟩
  have hu : entry (fun i : Fin N => assemble (up N) (down N) (c, d.1, d.2) i) (N - 1) = 0 := by
    rw [entry, dif_pos (show N - 1 < N by omega)]
    show assemble (up N) (down N) (c, d.1, d.2) (N - 1) = 0
    rw [assemble_charge, hc]
    ring
  refine ⟨⟨⟨fun i => assemble (up N) (down N) (c, d.1, d.2) i,
    (assemble_antitone _ _ _).comp_monotone fun _ _ hab => hab⟩, hu⟩, ?_⟩
  have e : ∀ i ≤ up N + down N,
      entry (fun i : Fin N => assemble (up N) (down N) (c, d.1, d.2) i) i =
        assemble (up N) (down N) (c, d.1, d.2) i := by
    intro i hi
    rw [entry, dif_pos (show i < N by omega)]
  have hs := (sectorOf_congr e).trans (sectorOf_assemble _ _ (c, d.1, d.2) hfit.1 hfit.2)
  show (sectorOf (up N) (down N)
    (entry (fun i : Fin N => assemble (up N) (down N) (c, d.1, d.2) i))).2 = d
  rw [hs]

theorem summandSU_diagMap {N : ℕ} (hN : 1 ≤ N) (t : ℝ)
    (w : {w : Weight N // entry w.1 (N - 1) = 0}) :
    summandSU N t (diagMap N w) = Real.exp (-(t / (2 * N) * casimirSU N w.1.1)) := by
  have e : casimirSUseq N (assemble (up N) (down N) (0, (diagMap N w).1, (diagMap N w).2)) =
      casimirSU N w.1.1 := by
    rw [casimirSU_entry, ← casimirSUseq_shift hN (entry w.1.1) (sectorMap N w.1).1]
    refine casimirSUseq_congr fun i hi => ?_
    show assemble (up N) (down N) (0, (sectorMap N w.1).2.1, (sectorMap N w.1).2.2) i =
      entry w.1.1 i - (sectorMap N w.1).1
    rw [← assemble_sectorMap hN w.1 hi]
    have h := assemble_charge (up N) (down N) (sectorMap N w.1).1 (sectorMap N w.1).2.1
      (sectorMap N w.1).2.2 i
    rw [show assemble (up N) (down N) (sectorMap N w.1) i = _ from h]
    ring
  have h1 : Fits (up N) (diagMap N w).1 := diffs_fits _ _
  have h2 : Fits (down N) (diagMap N w).2 := diffs_fits _ _
  rw [summandSU_of_fits' h1 h2, e]

/-- Migdal's sum for SU(N), reindexed by pairs of diagrams. -/
theorem torusZSU_eq {N : ℕ} (hN : 1 ≤ N) (t : ℝ) : torusZSU N t = ∑' d, summandSU N t d := by
  rw [torusZSU, ← (diagMap_injective hN).tsum_eq (summandSU_support hN t)]
  exact tsum_congr fun w => (summandSU_diagMap hN t w).symm

/-! ## A bound uniform in `N` -/

/-- The bound: `e^{-t/4}` per box. -/
def majorantSU (t : ℝ) (d : Diagram × Diagram) : ℝ :=
  Real.exp (-(t / 4)) ^ size d.1 * Real.exp (-(t / 4)) ^ size d.2

theorem majorantSU_summable {t : ℝ} (ht : 0 < t) : Summable (majorantSU t) := by
  have hy0 : 0 ≤ Real.exp (-(t / 4)) := (Real.exp_pos _).le
  have hy1 : Real.exp (-(t / 4)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hd := diagram_summable hy0 hy1
  have h := Summable.mul_of_nonneg (f := fun δ : Diagram => Real.exp (-(t / 4)) ^ size δ)
    (g := fun δ : Diagram => Real.exp (-(t / 4)) ^ size δ) hd hd
    (fun δ => pow_nonneg hy0 (size δ)) (fun δ => pow_nonneg hy0 (size δ))
  exact h

theorem summandSU_le {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : 0 < t) (d : Diagram × Diagram) :
    ‖summandSU N t d‖ ≤ majorantSU t d := by
  obtain ⟨δ, δ'⟩ := d
  have hmaj : majorantSU t (δ, δ') = Real.exp (-(t / 4 * ((size δ : ℝ) + size δ'))) := by
    rw [majorantSU]
    dsimp only
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  by_cases h : Fits (up N) δ ∧ Fits (down N) δ'
  · rw [summandSU_of_fits h.1 h.2, Real.norm_of_nonneg (Real.exp_pos _).le, hmaj]
    apply Real.exp_le_exp.mpr
    have hC := casimirSU_lower (up N) (down N) δ δ'
    rw [up_down hN, rows_size_int h.1, rows_size_int h.2,
      min_eq_left (show up N ≤ down N by unfold up down; omega)] at hC
    have hC' : (N : ℝ) * ((1 + up N : ℕ) : ℝ) * ((size δ : ℝ) + size δ') ≤
        (N : ℝ) * (casimirN N (assemble (up N) (down N) (0, δ, δ')) : ℝ) -
          ((∑ i ∈ range N, assemble (up N) (down N) (0, δ, δ') i : ℤ) : ℝ) ^ 2 := by
      exact_mod_cast hC
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hlow : ((1 + up N : ℕ) : ℝ) * ((size δ : ℝ) + size δ') ≤
        casimirSUseq N (assemble (up N) (down N) (0, δ, δ')) := by
      have e : casimirSUseq N (assemble (up N) (down N) (0, δ, δ')) =
          ((N : ℝ) * (casimirN N (assemble (up N) (down N) (0, δ, δ')) : ℝ) -
            ((∑ i ∈ range N, assemble (up N) (down N) (0, δ, δ') i : ℤ) : ℝ) ^ 2) / N := by
        rw [casimirSUseq, sub_div, mul_div_cancel_left₀ _ hN'.ne']
      rw [e, le_div_iff₀ hN']
      linarith
    have hu : (N : ℝ) ≤ 2 * ((1 + up N : ℕ) : ℝ) := by
      have : N ≤ 2 * (1 + up N) := by unfold up; omega
      exact_mod_cast this
    have hX : 0 ≤ (size δ : ℝ) + size δ' := by positivity
    have key : t / 4 ≤ t / (2 * N) * ((1 + up N : ℕ) : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos two_pos hN')]
      nlinarith [mul_le_mul_of_nonneg_left hu ht.le]
    rw [neg_le_neg_iff]
    calc t / 4 * ((size δ : ℝ) + size δ')
        ≤ t / (2 * N) * ((1 + up N : ℕ) : ℝ) * ((size δ : ℝ) + size δ') :=
          mul_le_mul_of_nonneg_right key hX
      _ = t / (2 * N) * (((1 + up N : ℕ) : ℝ) * ((size δ : ℝ) + size δ')) := by ring
      _ ≤ t / (2 * N) * casimirSUseq N (assemble (up N) (down N) (0, δ, δ')) :=
          mul_le_mul_of_nonneg_left hlow (div_nonneg ht.le (mul_pos two_pos hN').le)
  · rw [summandSU_of_not_fits h, norm_zero, hmaj]
    exact (Real.exp_pos _).le

/-! ## The limit -/

/-- The weight of a pair of diagrams in the large-`N` limit: `e^{-t/2}` per box. -/
def limitSU (t : ℝ) (d : Diagram × Diagram) : ℝ :=
  Real.exp (-(t / 2)) ^ size d.1 * Real.exp (-(t / 2)) ^ size d.2


theorem limitSU_tsum {t : ℝ} (ht : 0 < t) :
    ∑' d, limitSU t d = (ThermalCircle.euler (t / 2))⁻¹ ^ 2 := by
  have hx0 : 0 ≤ Real.exp (-(t / 2)) := (Real.exp_pos _).le
  have hx1 : Real.exp (-(t / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hd := diagram_summable hx0 hx1
  have hdn : Summable fun δ : Diagram => ‖Real.exp (-(t / 2)) ^ size δ‖ :=
    hd.congr fun δ => (Real.norm_of_nonneg (pow_nonneg hx0 _)).symm
  rw [← diagrams_euler (half_pos ht), sq, tsum_mul_tsum_of_summable_norm hdn hdn]
  rfl

/-- At every finite `N ≥ 1` Migdal's sum for SU(N) converges. -/
theorem torusZSU_summable {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : 0 < t) :
    Summable fun w : {w : Weight N // entry w.1 (N - 1) = 0} =>
      Real.exp (-(t / (2 * N) * casimirSU N w.1.1)) := by
  have hs : Summable (summandSU N t) :=
    Summable.of_norm_bounded (majorantSU_summable ht) (summandSU_le hN ht)
  exact (hs.comp_injective (diagMap_injective hN)).congr fun w => summandSU_diagMap hN t w


end
end Theory.EuclideanWord.Strings
end

/- math/EuclideanWordTorusContent.lean -/
section
/-!
# The content of a Young diagram and transposition

The box in row `i` and column `j` of a Young diagram has content `j - i`, and the content `c(λ)` of
a diagram is the sum over its boxes. In the `1/N` expansion of Migdal's torus partition function
the content enters through the part of the Casimir that stays bounded as rows are added: row 7l's
`rem K δ 0` is twice the content (`rem_eq_content`), for every number of rows `K` that fits the
diagram.

Transposing a diagram exchanges rows and columns, so it keeps the number of boxes and reverses the
sign of the content. This file builds the transpose of a diagram in row 7l's encoding by column
heights: the transpose has as many columns of height `h` as the diagram has rows of length `h`.
The proof identifies the boxes of the transpose with the mirror images of the boxes of the diagram
(`lt_colLen_iff`). It follows that the transpose is an involution (`transpose_transpose`), that it
keeps the size (`size_transpose`) and that it negates the content (`content_transpose`). Hence a
sum over pairs of diagrams of a function that changes sign under transposing both diagrams
vanishes (`tsum_eq_zero_of_transpose`); this removes the `1/N` term of the expansion.

The bound `|c(λ)| ≤ |λ|²` (`abs_content_le`) controls the content uniformly. Not proved here: any
closed form for sums of contents over diagrams.
-/
namespace Theory.EuclideanWord.Strings
noncomputable section
set_option autoImplicit false

open Finset

/-! ## Rows and boxes -/

/-- A diagram with `n` boxes has at most `n` rows. -/
theorem fits_size (δ : Diagram) : Fits (size δ) δ := by
  intro j hj
  by_contra h
  have hle : δ j * (j + 1) ≤ size δ :=
    Finset.single_le_sum (f := fun j => δ j * (j + 1)) (fun _ _ => Nat.zero_le _)
      (Finsupp.mem_support_iff.mpr h)
  have h1 : 1 ≤ δ j := Nat.pos_of_ne_zero h
  have h2 : 1 * (j + 1) ≤ δ j * (j + 1) := Nat.mul_le_mul_right _ h1
  omega

/-- Each row of a diagram is at most its number of boxes. -/
theorem row_le_size {K : ℕ} {δ : Diagram} (hδ : Fits K δ) (i : ℕ) : row K δ i ≤ size δ := by
  calc row K δ i ≤ row K δ 0 := row_anti K δ (Nat.zero_le i)
    _ = ∑ j ∈ range K, δ j := by rw [row, Finset.range_eq_Ico]
    _ ≤ ∑ j ∈ range K, δ j * (j + 1) :=
        Finset.sum_le_sum fun j _ => Nat.le_mul_of_pos_right _ (Nat.succ_pos j)
    _ = size δ := (size_fits hδ).symm

theorem sum_range_ite_lt {M : Type*} [AddCommMonoid M] {r S : ℕ} (h : r ≤ S) (g : ℕ → M) :
    ∑ j ∈ range S, (if j < r then g j else 0) = ∑ j ∈ range r, g j := by
  rw [← Finset.sum_filter]
  congr 1
  ext j
  rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
  constructor
  · exact fun h' => h'.2
  · exact fun h' => ⟨by omega, h'⟩

/-! ## The content -/

/-- The content of a Young diagram: the sum over its boxes of the column index minus the row
index. Row `i` of the diagram `δ` has `row (size δ) δ i` boxes, in the columns `0, 1, 2, …`. -/
def content (δ : Diagram) : ℤ :=
  ∑ i ∈ range (size δ), ∑ j ∈ range (row (size δ) δ i), ((j : ℤ) - i)

theorem two_mul_sum_range (r : ℕ) (i : ℤ) :
    2 * ∑ j ∈ range r, ((j : ℤ) - i) = r * ((r : ℤ) - 1 - 2 * i) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- `rem K δ 0` is twice the sum over the boxes in the first `K` rows. -/
theorem rem_zero_eq (K : ℕ) (δ : Diagram) :
    rem K δ 0 = 2 * ∑ i ∈ range K, ∑ j ∈ range (row K δ i), ((j : ℤ) - i) := by
  rw [rem, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [two_mul_sum_range]
  ring

/-- The part of the Casimir of row 7l that stays bounded as rows are added is twice the content,
for every number of rows that fits the diagram. -/
theorem rem_eq_content {K : ℕ} {δ : Diagram} (hδ : Fits K δ) : rem K δ 0 = 2 * content δ := by
  rw [content, ← rem_zero_eq]
  rcases le_total K (size δ) with h | h
  · exact (rem_stable hδ h 0).symm
  · exact rem_stable (fits_size δ) h 0

/-- The content of a diagram with `n` boxes is at most `n²` in absolute value. -/
theorem abs_content_le (δ : Diagram) : |content δ| ≤ (size δ : ℤ) ^ 2 := by
  have hS := rows_size_int (fits_size δ)
  unfold content
  calc |∑ i ∈ range (size δ), ∑ j ∈ range (row (size δ) δ i), ((j : ℤ) - i)|
      ≤ ∑ i ∈ range (size δ), |∑ j ∈ range (row (size δ) δ i), ((j : ℤ) - i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range (size δ), ∑ j ∈ range (row (size δ) δ i), |(j : ℤ) - i| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range (size δ), ∑ j ∈ range (row (size δ) δ i), (size δ : ℤ) := by
        refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
        have hi' := Finset.mem_range.mp hi
        have hj' := Finset.mem_range.mp hj
        have hr := row_le_size (fits_size δ) i
        rw [abs_le]
        constructor <;> omega
    _ = ∑ i ∈ range (size δ), (row (size δ) δ i : ℤ) * size δ :=
        Finset.sum_congr rfl fun i _ => by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = (size δ : ℤ) ^ 2 := by rw [← Finset.sum_mul, hS, sq]

/-! ## Columns and the transpose -/

/-- The length of column `j`: the number of rows, among the first `K`, longer than `j`. -/
def colLen (K : ℕ) (δ : Diagram) (j : ℕ) : ℕ := ((range K).filter fun i => j < row K δ i).card

theorem colLen_succ_le (K : ℕ) (δ : Diagram) (j : ℕ) : colLen K δ (j + 1) ≤ colLen K δ j := by
  apply Finset.card_le_card
  intro i hi
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, by omega⟩

theorem colLen_le (K : ℕ) (δ : Diagram) (j : ℕ) : colLen K δ j ≤ K :=
  (Finset.card_filter_le _ _).trans (Finset.card_range K).le

theorem colLen_eq_zero {K j : ℕ} {δ : Diagram} (hδ : Fits K δ) (hj : size δ ≤ j) :
    colLen K δ j = 0 := by
  rw [colLen, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  have := row_le_size hδ i
  omega

/-- Column `i` has more than `j` boxes exactly when row `j` has more than `i` boxes: both say
that the box in row `j` and column `i` belongs to the diagram. -/
theorem lt_colLen_iff {K : ℕ} {δ : Diagram} {i j : ℕ} :
    j < colLen K δ i ↔ i < row K δ j := by
  constructor
  · intro h
    by_contra hij
    have hsub : (range K).filter (fun i' => i < row K δ i') ⊆ range j := by
      intro i' hi'
      rw [Finset.mem_filter, Finset.mem_range] at hi'
      rw [Finset.mem_range]
      by_contra h'
      have := row_anti K δ (not_lt.mp h')
      omega
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    unfold colLen at h
    omega
  · intro h
    have hjK : j < K := by
      by_contra h'
      rw [row_of_le δ (not_lt.mp h')] at h
      omega
    have hsub : range (j + 1) ⊆ (range K).filter (fun i' => i < row K δ i') := by
      intro i' hi'
      rw [Finset.mem_range] at hi'
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      have := row_anti K δ (show i' ≤ j by omega)
      omega
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    unfold colLen
    omega

/-- The diagram whose rows are the columns of `δ`, read with `K` rows. -/
def transposeAt (K : ℕ) (δ : Diagram) : Diagram := diffs K fun j => (colLen K δ j : ℤ)

theorem transposeAt_fits (K : ℕ) (δ : Diagram) : Fits K (transposeAt K δ) := diffs_fits _ _

/-- The rows of the transpose are the columns of the diagram. -/
theorem row_transposeAt {K : ℕ} {δ : Diagram} (hδ : Fits K δ) (hK : size δ ≤ K) (i : ℕ) :
    row K (transposeAt K δ) i = colLen K δ i := by
  by_cases hi : i ≤ K
  · have h : (row K (transposeAt K δ) i : ℤ) = (colLen K δ i : ℤ) - (colLen K δ K : ℤ) :=
      row_diffs (fun j => (colLen K δ j : ℤ))
        (fun j _ _ => by
          show (colLen K δ (j + 1) : ℤ) ≤ colLen K δ j
          exact_mod_cast colLen_succ_le K δ j) hi
    rw [colLen_eq_zero hδ hK, Nat.cast_zero, sub_zero] at h
    exact_mod_cast h
  · have hi' : K ≤ i := (not_le.mp hi).le
    rw [row_of_le _ hi', colLen_eq_zero hδ (hK.trans hi')]

/-- Summing over the boxes of the transpose is summing over the mirror images of the boxes. -/
theorem sum_colLen_swap {M : Type*} [AddCommMonoid M] {K : ℕ} {δ : Diagram} (hδ : Fits K δ)
    (hK : size δ ≤ K) (f : ℕ → ℕ → M) :
    ∑ i ∈ range K, ∑ j ∈ range (colLen K δ i), f i j =
      ∑ j ∈ range K, ∑ i ∈ range (row K δ j), f i j := by
  calc ∑ i ∈ range K, ∑ j ∈ range (colLen K δ i), f i j
      = ∑ i ∈ range K, ∑ j ∈ range K, (if j < colLen K δ i then f i j else 0) :=
        Finset.sum_congr rfl fun i _ => (sum_range_ite_lt (colLen_le K δ i) _).symm
    _ = ∑ i ∈ range K, ∑ j ∈ range K, (if i < row K δ j then f i j else 0) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases h : i < row K δ j
        · rw [if_pos h, if_pos (lt_colLen_iff.mpr h)]
        · rw [if_neg h, if_neg (fun h' => h (lt_colLen_iff.mp h'))]
    _ = ∑ j ∈ range K, ∑ i ∈ range K, (if i < row K δ j then f i j else 0) :=
        Finset.sum_comm
    _ = ∑ j ∈ range K, ∑ i ∈ range (row K δ j), f i j :=
        Finset.sum_congr rfl fun j _ =>
          sum_range_ite_lt ((row_le_size hδ j).trans hK) _

theorem size_transposeAt {K : ℕ} {δ : Diagram} (hδ : Fits K δ) (hK : size δ ≤ K) :
    size (transposeAt K δ) = size δ := by
  rw [← rows_size (transposeAt_fits K δ), ← rows_size hδ]
  have h := sum_colLen_swap hδ hK (fun _ _ => (1 : ℕ))
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h
  rw [← h]
  exact Finset.sum_congr rfl fun i _ => row_transposeAt hδ hK i

/-- The transpose of a Young diagram: its columns are the rows of `δ`. -/
def transpose (δ : Diagram) : Diagram := transposeAt (size δ) δ

theorem row_transpose (δ : Diagram) (i : ℕ) :
    row (size δ) (transpose δ) i = colLen (size δ) δ i :=
  row_transposeAt (fits_size δ) le_rfl i

/-- Transposing keeps the number of boxes. -/
theorem size_transpose (δ : Diagram) : size (transpose δ) = size δ :=
  size_transposeAt (fits_size δ) le_rfl

/-- Transposing reverses the sign of the content. -/
theorem content_transpose (δ : Diagram) : content (transpose δ) = -content δ := by
  unfold content
  rw [size_transpose]
  calc ∑ i ∈ range (size δ), ∑ j ∈ range (row (size δ) (transpose δ) i), ((j : ℤ) - i)
      = ∑ i ∈ range (size δ), ∑ j ∈ range (colLen (size δ) δ i), ((j : ℤ) - i) :=
        Finset.sum_congr rfl fun i _ => by rw [row_transpose]
    _ = ∑ j ∈ range (size δ), ∑ i ∈ range (row (size δ) δ j), ((j : ℤ) - i) :=
        sum_colLen_swap (fits_size δ) le_rfl _
    _ = -∑ i ∈ range (size δ), ∑ j ∈ range (row (size δ) δ i), ((j : ℤ) - i) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring

/-- Two diagrams with the same rows are equal. -/
theorem diagram_eq_of_rows {K : ℕ} {δ δ' : Diagram} (h1 : Fits K δ) (h2 : Fits K δ')
    (h : ∀ i, row K δ i = row K δ' i) : δ = δ' := by
  ext j
  by_cases hj : j < K
  · have a := row_succ δ hj
    have b := row_succ δ' hj
    rw [h j, h (j + 1)] at a
    omega
  · rw [h1 j (not_lt.mp hj), h2 j (not_lt.mp hj)]

/-- Transposing twice gives back the diagram. -/
theorem transpose_transpose (δ : Diagram) : transpose (transpose δ) = δ := by
  have hT := size_transpose δ
  have hf1 : Fits (size δ) (transpose (transpose δ)) := by
    have h := fits_size (transpose (transpose δ))
    rwa [size_transpose, size_transpose] at h
  refine diagram_eq_of_rows hf1 (fits_size δ) fun i => ?_
  have h1 : row (size δ) (transpose (transpose δ)) i = colLen (size δ) (transpose δ) i := by
    have h := row_transpose (transpose δ) i
    rwa [hT] at h
  rw [h1]
  unfold colLen
  have h2 : (range (size δ)).filter (fun i' => i < row (size δ) (transpose δ) i') =
      range (row (size δ) δ i) := by
    ext i'
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range, row_transpose, lt_colLen_iff]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨lt_of_lt_of_le h (row_le_size (fits_size δ) i), h⟩
  rw [h2, Finset.card_range]

/-- Transposition as a permutation of the Young diagrams. -/
def transposeEquiv : Diagram ≃ Diagram :=
  Function.Involutive.toPerm transpose transpose_transpose

/-- A sum over pairs of diagrams of a function that changes sign when both diagrams are transposed
vanishes. -/
theorem tsum_eq_zero_of_transpose {f : Diagram × Diagram → ℝ}
    (hf : ∀ d, f (transpose d.1, transpose d.2) = -f d) : ∑' d, f d = 0 := by
  have h := (transposeEquiv.prodCongr transposeEquiv).tsum_eq f
  have h2 : ∑' d, f ((transposeEquiv.prodCongr transposeEquiv) d) = -∑' d, f d := by
    rw [← tsum_neg]
    exact tsum_congr fun d => hf d
  linarith

end
end Theory.EuclideanWord.Strings
end

/- math/EuclideanWordTorusExpansion.lean -/
section
/-!
# Expanding a sum of perturbed Boltzmann weights in `1/N`

This file is the analytic half of the `1/N` expansion of SU(N) Yang–Mills theory on a torus. It
knows nothing about Young diagrams. It considers weights `S_N(d)` indexed by an arbitrary type,
with a size `n(d) ∈ ℕ` and two real numbers `C(d)`, `D(d)` such that `|C(d)| ≤ n(d)²` and
`|D(d)| ≤ n(d)`, and it assumes:

* a uniform bound `|S_N(d)| ≤ e^{-t n(d)/4}` for `N ≥ 1`;
* the exact form `S_N(d) = e^{-t n(d)/2} · e^{-t C(d)/N + t D(d)²/(2N²)}` whenever `8 n(d) ≤ N`;
* summability of `e^{-t n(d)/8}`.

With `L(d) = e^{-t n(d)/2}` it proves, for `t > 0`,

* `N (∑ S_N - ∑ L) → -t ∑ C L` (`tendsto_first_correction`), and
* if `∑ C L = 0`, then `N² (∑ S_N - ∑ L) → ∑ L (t² C²/2 + t D²/2)` (`tendsto_second_correction`).

The proof is dominated convergence for sums (Tannery's theorem). For `8 n ≤ N` the exponent
`x = -tC/N + tD²/(2N²)` obeys `|x| ≤ 3tn/16` and `N|x| ≤ 3tn²/2`, and the bounds
`|eˣ - 1| ≤ |x| e^{|x|}` and `|eˣ - 1 - x| ≤ 2x² e^{|x|}` give the majorant `K n⁴ e^{-tn/4}`.
For `8 n > N` the uniform bound gives the same majorant, since then `N < 8n`. The term-by-term
limits are Taylor's theorem for `eˣ` at second and third order.

Nothing here is specific to gauge theory: `EuclideanWordTorusCorrection` checks the hypotheses for
Migdal's SU(N) sum over pairs of Young diagrams. Terms beyond the second order are not treated.
-/
namespace Theory.EuclideanWord.Strings
noncomputable section
set_option autoImplicit false

open Filter Topology
open scoped Nat

/-! ## Bounds on the exponential function -/

/-- `|eˣ - 1| ≤ |x| e^{|x|}` for every real `x`. -/
theorem abs_exp_sub_one_le_mul (x : ℝ) : |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
  rcases le_or_gt 0 x with hx | hx
  · have h1 : 1 ≤ Real.exp x := Real.one_le_exp hx
    have h2 : (1 - x) * Real.exp x ≤ 1 := by
      have h3 := Real.add_one_le_exp (-x)
      have h4 : Real.exp (-x) * Real.exp x = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      calc (1 - x) * Real.exp x ≤ Real.exp (-x) * Real.exp x :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos x).le
        _ = 1 := h4
    rw [abs_of_nonneg hx, abs_of_nonneg (show (0 : ℝ) ≤ Real.exp x - 1 by linarith)]
    linarith
  · have h1 : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr hx.le
    have h2 := Real.add_one_le_exp x
    have h3 : 1 ≤ Real.exp |x| := Real.one_le_exp (abs_nonneg x)
    have h5 : |x| ≤ |x| * Real.exp |x| := le_mul_of_one_le_right (abs_nonneg x) h3
    have h6 : -x ≤ |x| := neg_le_abs x
    rw [abs_of_nonpos (show Real.exp x - 1 ≤ 0 by linarith)]
    linarith

/-- `|eˣ - 1 - x| ≤ 2 x² e^{|x|}` for every real `x`. -/
theorem abs_exp_sub_one_sub_le (x : ℝ) : |Real.exp x - 1 - x| ≤ 2 * x ^ 2 * Real.exp |x| := by
  have he : 1 ≤ Real.exp |x| := Real.one_le_exp (abs_nonneg x)
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  have h0 : x ^ 2 ≤ x ^ 2 * Real.exp |x| := le_mul_of_one_le_right hx2 he
  rcases le_or_gt |x| 1 with hx | hx
  · have h := Real.abs_exp_sub_one_sub_id_le hx
    linarith
  · have h1 : Real.exp x ≤ Real.exp |x| := Real.exp_le_exp.mpr (le_abs_self x)
    have h2 : |x| + 1 ≤ Real.exp |x| := Real.add_one_le_exp |x|
    have h3 : 1 ≤ x ^ 2 := by
      have h := one_le_pow₀ (n := 2) hx.le
      rwa [sq_abs] at h
    have h4 : Real.exp |x| ≤ x ^ 2 * Real.exp |x| := le_mul_of_one_le_left (Real.exp_pos _).le h3
    have h5 : 0 < Real.exp x := Real.exp_pos x
    have h6 : -x ≤ |x| := neg_le_abs x
    have h7 : x ≤ |x| := le_abs_self x
    rw [abs_le]
    constructor <;> linarith

/-- `|eˣ - 1 - x - x²/2| ≤ 2 |x|³ e^{|x|}` for every real `x`. -/
theorem abs_exp_sub_quadratic_le (x : ℝ) :
    |Real.exp x - 1 - x - x ^ 2 / 2| ≤ 2 * |x| ^ 3 * Real.exp |x| := by
  have he : 1 ≤ Real.exp |x| := Real.one_le_exp (abs_nonneg x)
  have hx3 : 0 ≤ |x| ^ 3 := pow_nonneg (abs_nonneg x) 3
  have h0 : |x| ^ 3 ≤ |x| ^ 3 * Real.exp |x| := le_mul_of_one_le_right hx3 he
  rcases le_or_gt |x| 1 with hx | hx
  · have h := Real.exp_bound hx (show (0 : ℕ) < 3 by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    obtain ⟨h1, h2⟩ := abs_le.mp h
    rw [abs_le]
    constructor <;> linarith
  · have h1 : Real.exp x ≤ Real.exp |x| := Real.exp_le_exp.mpr (le_abs_self x)
    have h2 : 1 + |x| + |x| ^ 2 / 2 ≤ Real.exp |x| :=
      Real.quadratic_le_exp_of_nonneg (abs_nonneg x)
    have h3 : 1 ≤ |x| ^ 3 := one_le_pow₀ hx.le
    have h4 : Real.exp |x| ≤ |x| ^ 3 * Real.exp |x| :=
      le_mul_of_one_le_left (Real.exp_pos _).le h3
    have h5 : 0 < Real.exp x := Real.exp_pos x
    have h6 : -x ≤ |x| := neg_le_abs x
    have h7 : x ≤ |x| := le_abs_self x
    have h8 : |x| ^ 2 = x ^ 2 := sq_abs x
    have h9 : 0 ≤ (x + 1) ^ 2 := sq_nonneg _
    rw [abs_le]
    constructor <;> linarith

/-- `xᵏ e^{-ax} ≤ k! (2/a)ᵏ e^{-ax/2}` for `a > 0` and `x ≥ 0`. -/
theorem pow_mul_exp_neg_le (k : ℕ) {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    x ^ k * Real.exp (-(a * x)) ≤ k ! * (2 / a) ^ k * Real.exp (-(a / 2 * x)) := by
  have h := Real.pow_div_factorial_le_exp _ (mul_nonneg (div_nonneg ha.le zero_le_two) hx) k
  have hf : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  rw [div_le_iff₀ hf] at h
  have e1 : x ^ k = (2 / a) ^ k * (a / 2 * x) ^ k := by
    rw [← mul_pow, ← mul_assoc, div_mul_div_comm, mul_comm 2 a,
      div_self (mul_pos ha two_pos).ne', one_mul]
  have e2 : Real.exp (-(a * x)) = Real.exp (-(a / 2 * x)) * Real.exp (-(a / 2 * x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have e3 : Real.exp (a / 2 * x) * Real.exp (-(a / 2 * x)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hp : 0 ≤ (2 / a) ^ k := pow_nonneg (div_nonneg zero_le_two ha.le) k
  have hE : 0 < Real.exp (-(a / 2 * x)) := Real.exp_pos _
  calc x ^ k * Real.exp (-(a * x))
      = (2 / a) ^ k * (a / 2 * x) ^ k *
          (Real.exp (-(a / 2 * x)) * Real.exp (-(a / 2 * x))) := by rw [e1, e2]
    _ ≤ (2 / a) ^ k * (Real.exp (a / 2 * x) * k !) *
          (Real.exp (-(a / 2 * x)) * Real.exp (-(a / 2 * x))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hp) (mul_nonneg hE.le hE.le)
    _ = k ! * (2 / a) ^ k * Real.exp (-(a / 2 * x)) := by
        linear_combination ((k ! : ℝ) * (2 / a) ^ k * Real.exp (-(a / 2 * x))) * e3

/-! ## Term-by-term limits -/

theorem tendsto_zero_of_mul_tendsto {x : ℕ → ℝ} {a : ℝ}
    (h : Tendsto (fun N : ℕ => (N : ℝ) * x N) atTop (𝓝 a)) : Tendsto x atTop (𝓝 0) := by
  have h2 := h.mul (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [mul_comm (N : ℝ) (x N), mul_inv_cancel_right₀ hN']

/-- If `N xₙ → a`, then `N (e^{xₙ} - 1) → a`. -/
theorem tendsto_mul_exp_sub_one {x : ℕ → ℝ} {a : ℝ}
    (h : Tendsto (fun N : ℕ => (N : ℝ) * x N) atTop (𝓝 a)) :
    Tendsto (fun N : ℕ => (N : ℝ) * (Real.exp (x N) - 1)) atTop (𝓝 a) := by
  have hx0 := tendsto_zero_of_mul_tendsto h
  have hB : Tendsto (fun N : ℕ => 2 * |(N : ℝ) * x N| * |x N| * Real.exp |x N|) atTop
      (𝓝 0) := by
    have h1 := ((h.abs.const_mul 2).mul hx0.abs).mul
      ((Real.continuous_exp.tendsto _).comp hx0.abs)
    rw [abs_zero, mul_zero, zero_mul] at h1
    exact h1
  have hR : Tendsto (fun N : ℕ => (N : ℝ) * (Real.exp (x N) - 1 - x N)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N => ?_) hB
    rw [Real.norm_eq_abs, abs_mul]
    have e : |(N : ℝ)| * (2 * x N ^ 2 * Real.exp |x N|) =
        2 * |(N : ℝ) * x N| * |x N| * Real.exp |x N| := by
      rw [abs_mul, ← sq_abs (x N)]
      ring
    rw [← e]
    exact mul_le_mul_of_nonneg_left (abs_exp_sub_one_sub_le (x N)) (abs_nonneg _)
  have h2 := h.add hR
  rw [add_zero] at h2
  exact h2.congr fun N => by ring

/-- If `N xₙ → a` and `N² xₙ - N a → b`, then `N² (e^{xₙ} - 1) - N a → a²/2 + b`. -/
theorem tendsto_sq_mul_exp_sub_one {x : ℕ → ℝ} {a b : ℝ}
    (h : Tendsto (fun N : ℕ => (N : ℝ) * x N) atTop (𝓝 a))
    (h' : Tendsto (fun N : ℕ => (N : ℝ) ^ 2 * x N - N * a) atTop (𝓝 b)) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ 2 * (Real.exp (x N) - 1) - N * a) atTop
      (𝓝 (a ^ 2 / 2 + b)) := by
  have hx0 := tendsto_zero_of_mul_tendsto h
  have hB : Tendsto (fun N : ℕ => 2 * ((N : ℝ) * x N) ^ 2 * |x N| * Real.exp |x N|) atTop
      (𝓝 0) := by
    have h1 := (((h.pow 2).const_mul 2).mul hx0.abs).mul
      ((Real.continuous_exp.tendsto _).comp hx0.abs)
    rw [abs_zero, mul_zero, zero_mul] at h1
    exact h1
  have hR : Tendsto (fun N : ℕ => (N : ℝ) ^ 2 * (Real.exp (x N) - 1 - x N - x N ^ 2 / 2))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N => ?_) hB
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (N : ℝ))]
    have e : (N : ℝ) ^ 2 * (2 * |x N| ^ 3 * Real.exp |x N|) =
        2 * ((N : ℝ) * x N) ^ 2 * |x N| * Real.exp |x N| := by
      rw [mul_pow, ← sq_abs (x N)]
      ring
    rw [← e]
    exact mul_le_mul_of_nonneg_left (abs_exp_sub_quadratic_le (x N)) (sq_nonneg _)
  have h2 := (hR.add ((h.pow 2).div_const 2)).add h'
  rw [zero_add] at h2
  exact h2.congr fun N => by ring

/-! ## The majorant -/

/-- For `8 n ≤ N` the exponent `x = -tc/N + t e²/(2N²)`, with `|c| ≤ n²` and `|e| ≤ n`, obeys
`N |x| ≤ 3tn²/2` and `|x| ≤ 3tn/16`. -/
theorem exponent_bound {t c e M nn : ℝ} (ht : 0 < t) (hc : |c| ≤ nn ^ 2) (he : |e| ≤ nn)
    (hM : 1 ≤ M) (h8 : 8 * nn ≤ M) :
    M * |-(t * c) / M + t / 2 * e ^ 2 / M ^ 2| ≤ 3 / 2 * t * nn ^ 2 ∧
      |-(t * c) / M + t / 2 * e ^ 2 / M ^ 2| ≤ 3 / 16 * t * nn := by
  have hM0 : 0 < M := by linarith
  have hnn : 0 ≤ nn := le_trans (abs_nonneg e) he
  have he2 : e ^ 2 ≤ nn ^ 2 := by
    rw [← sq_abs e]
    exact pow_le_pow_left₀ (abs_nonneg e) he 2
  obtain ⟨X, hX⟩ : ∃ X, X = -(t * c) / M + t / 2 * e ^ 2 / M ^ 2 := ⟨_, rfl⟩
  rw [← hX]
  have hMinv : M * M⁻¹ = 1 := mul_inv_cancel₀ hM0.ne'
  have hMX : M * X = -(t * c) + t / 2 * e ^ 2 / M := by
    rw [hX]
    linear_combination (-(t * c) + t / 2 * e ^ 2 / M) * hMinv
  have hq : 0 ≤ t / 2 * e ^ 2 / M := div_nonneg (mul_nonneg (by linarith) (sq_nonneg e)) hM0.le
  have hq' : t / 2 * e ^ 2 / M ≤ t / 2 * nn ^ 2 := by
    rw [div_le_iff₀ hM0]
    have a1 := mul_le_mul_of_nonneg_left he2 (show (0 : ℝ) ≤ t / 2 by linarith)
    have a2 := mul_le_mul_of_nonneg_left hM
      (mul_nonneg (show (0 : ℝ) ≤ t / 2 by linarith) (sq_nonneg nn))
    linarith
  have h1 : M * |X| ≤ 3 / 2 * t * nn ^ 2 := by
    have e1 : M * |X| = |-(t * c) + t / 2 * e ^ 2 / M| := by
      rw [← hMX, abs_mul, abs_of_pos hM0]
    have e2 : |-(t * c)| = t * |c| := by rw [abs_neg, abs_mul, abs_of_pos ht]
    have a1 := mul_le_mul_of_nonneg_left hc ht.le
    calc M * |X| = |-(t * c) + t / 2 * e ^ 2 / M| := e1
      _ ≤ |-(t * c)| + |t / 2 * e ^ 2 / M| := abs_add_le _ _
      _ = t * |c| + t / 2 * e ^ 2 / M := by rw [e2, abs_of_nonneg hq]
      _ ≤ 3 / 2 * t * nn ^ 2 := by linarith
  refine ⟨h1, ?_⟩
  refine le_of_mul_le_mul_left ?_ hM0
  have a1 : nn * (8 * nn) ≤ nn * M := mul_le_mul_of_nonneg_left h8 hnn
  have a2 := mul_le_mul_of_nonneg_left a1 (show (0 : ℝ) ≤ 3 / 16 * t by linarith)
  linarith

theorem nat_pow_le_four (n : ℕ) :
    (n : ℝ) ≤ (n : ℝ) ^ 4 ∧ (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 ∧ (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    norm_num
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast h
    refine ⟨?_, ?_, ?_⟩
    · calc (n : ℝ) = (n : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (n : ℝ) ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    · exact pow_le_pow_right₀ h1 (by norm_num)
    · exact pow_le_pow_right₀ h1 (by norm_num)

/-- The majorant at first order. -/
theorem dom_first {t c e s : ℝ} {nn N : ℕ} (ht : 0 < t) (hN : 1 ≤ N)
    (hc : |c| ≤ (nn : ℝ) ^ 2) (he : |e| ≤ nn)
    (hle : |s| ≤ Real.exp (-(t / 4 * nn)))
    (heq : 8 * nn ≤ N → s = Real.exp (-(t / 2 * nn)) *
      Real.exp (-(t * c) / N + t / 2 * e ^ 2 / N ^ 2)) :
    |(N : ℝ) * (s - Real.exp (-(t / 2 * nn)))| ≤
      (128 + 8 * t + 5 * t ^ 2) * ((nn : ℝ) ^ 4 * Real.exp (-(t / 4 * nn))) := by
  have hn0 : (0 : ℝ) ≤ nn := Nat.cast_nonneg nn
  have hM : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hM0 : (0 : ℝ) < N := by linarith
  have htn : 0 ≤ t * nn := mul_nonneg ht.le hn0
  have hE4 : 0 < Real.exp (-(t / 4 * nn)) := Real.exp_pos _
  have hL0 : 0 < Real.exp (-(t / 2 * nn)) := Real.exp_pos _
  have hL : Real.exp (-(t / 2 * nn)) ≤ Real.exp (-(t / 4 * nn)) :=
    Real.exp_le_exp.mpr (by linarith)
  obtain ⟨h14, h24, -⟩ := nat_pow_le_four nn
  have hn4 : (0 : ℝ) ≤ (nn : ℝ) ^ 4 := by positivity
  by_cases h8 : 8 * nn ≤ N
  · rw [heq h8]
    obtain ⟨hX1, hX2⟩ := exponent_bound ht hc he hM (by exact_mod_cast h8)
    obtain ⟨X, hX⟩ : ∃ X, X = -(t * c) / N + t / 2 * e ^ 2 / N ^ 2 := ⟨_, rfl⟩
    rw [← hX] at hX1 hX2 ⊢
    have h1 := abs_exp_sub_one_le_mul X
    have h2 : Real.exp |X| ≤ Real.exp (3 / 16 * t * nn) := Real.exp_le_exp.mpr hX2
    have h3 : Real.exp (-(t / 2 * nn)) * Real.exp (3 / 16 * t * nn) ≤
        Real.exp (-(t / 4 * nn)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have e1 : |(N : ℝ) * (Real.exp (-(t / 2 * nn)) * Real.exp X - Real.exp (-(t / 2 * nn)))| =
        Real.exp (-(t / 2 * nn)) * ((N : ℝ) * |Real.exp X - 1|) := by
      rw [show (N : ℝ) * (Real.exp (-(t / 2 * nn)) * Real.exp X - Real.exp (-(t / 2 * nn))) =
          Real.exp (-(t / 2 * nn)) * ((N : ℝ) * (Real.exp X - 1)) by ring,
        abs_mul, abs_mul, abs_of_pos hL0, abs_of_pos hM0]
    have hq : 0 ≤ 3 / 2 * t * (nn : ℝ) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hk : 3 / 2 * t * (nn : ℝ) ^ 2 ≤ (128 + 8 * t + 5 * t ^ 2) * (nn : ℝ) ^ 4 := by
      have a1 := mul_le_mul_of_nonneg_left h24 (show (0 : ℝ) ≤ 3 / 2 * t by linarith)
      have a2 := mul_nonneg (show (0 : ℝ) ≤ 128 + 13 / 2 * t + 5 * t ^ 2 by linarith [sq_nonneg t]) hn4
      linarith
    rw [e1]
    calc Real.exp (-(t / 2 * nn)) * ((N : ℝ) * |Real.exp X - 1|)
        ≤ Real.exp (-(t / 2 * nn)) * ((N : ℝ) * (|X| * Real.exp |X|)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hM0.le) hL0.le
      _ = Real.exp (-(t / 2 * nn)) * Real.exp |X| * ((N : ℝ) * |X|) := by ring
      _ ≤ Real.exp (-(t / 2 * nn)) * Real.exp (3 / 16 * t * nn) * (3 / 2 * t * (nn : ℝ) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 hL0.le) hX1 (by positivity) (by positivity)
      _ ≤ Real.exp (-(t / 4 * nn)) * (3 / 2 * t * (nn : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right h3 hq
      _ ≤ Real.exp (-(t / 4 * nn)) * ((128 + 8 * t + 5 * t ^ 2) * (nn : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_left hk hE4.le
      _ = (128 + 8 * t + 5 * t ^ 2) * ((nn : ℝ) ^ 4 * Real.exp (-(t / 4 * nn))) := by ring
  · have h8' : (N : ℝ) < 8 * nn := by exact_mod_cast not_le.mp h8
    have hs : |s - Real.exp (-(t / 2 * nn))| ≤ 2 * Real.exp (-(t / 4 * nn)) := by
      calc |s - Real.exp (-(t / 2 * nn))| ≤ |s| + |Real.exp (-(t / 2 * nn))| := abs_sub _ _
        _ = |s| + Real.exp (-(t / 2 * nn)) := by rw [abs_of_pos hL0]
        _ ≤ 2 * Real.exp (-(t / 4 * nn)) := by linarith
    have hk : 16 * (nn : ℝ) ≤ (128 + 8 * t + 5 * t ^ 2) * (nn : ℝ) ^ 4 := by
      have a2 := mul_nonneg (show (0 : ℝ) ≤ 112 + 8 * t + 5 * t ^ 2 by linarith [sq_nonneg t]) hn4
      linarith
    rw [abs_mul, abs_of_pos hM0]
    calc (N : ℝ) * |s - Real.exp (-(t / 2 * nn))|
        ≤ (8 * nn) * (2 * Real.exp (-(t / 4 * nn))) :=
          mul_le_mul h8'.le hs (abs_nonneg _) (by positivity)
      _ = Real.exp (-(t / 4 * nn)) * (16 * nn) := by ring
      _ ≤ Real.exp (-(t / 4 * nn)) * ((128 + 8 * t + 5 * t ^ 2) * (nn : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_left hk hE4.le
      _ = (128 + 8 * t + 5 * t ^ 2) * ((nn : ℝ) ^ 4 * Real.exp (-(t / 4 * nn))) := by ring

/-- The majorant at second order. -/
theorem dom_second {t c e s : ℝ} {nn N : ℕ} (ht : 0 < t) (hN : 1 ≤ N)
    (hc : |c| ≤ (nn : ℝ) ^ 2) (he : |e| ≤ nn)
    (hle : |s| ≤ Real.exp (-(t / 4 * nn)))
    (heq : 8 * nn ≤ N → s = Real.exp (-(t / 2 * nn)) *
      Real.exp (-(t * c) / N + t / 2 * e ^ 2 / N ^ 2)) :
    |(N : ℝ) ^ 2 * (s - Real.exp (-(t / 2 * nn))) + N * t * c * Real.exp (-(t / 2 * nn))| ≤
      (128 + 8 * t + 5 * t ^ 2) * ((nn : ℝ) ^ 4 * Real.exp (-(t / 4 * nn))) := by
  have hn0 : (0 : ℝ) ≤ nn := Nat.cast_nonneg nn
  have hM : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hM0 : (0 : ℝ) < N := by linarith
  have htn : 0 ≤ t * nn := mul_nonneg ht.le hn0
  have hE4 : 0 < Real.exp (-(t / 4 * nn)) := Real.exp_pos _
  have hL0 : 0 < Real.exp (-(t / 2 * nn)) := Real.exp_pos _
  have hL : Real.exp (-(t / 2 * nn)) ≤ Real.exp (-(t / 4 * nn)) :=
    Real.exp_le_exp.mpr (by linarith)
  obtain ⟨h14, h24, h34⟩ := nat_pow_le_four nn
  have hn4 : (0 : ℝ) ≤ (nn : ℝ) ^ 4 := by positivity
  have he2 : e ^ 2 ≤ (nn : ℝ) ^ 2 := by
    rw [← sq_abs e]
    exact pow_le_pow_left₀ (abs_nonneg e) he 2
  by_cases h8 : 8 * nn ≤ N
  · rw [heq h8]
    obtain ⟨hX1, hX2⟩ := exponent_bound ht hc he hM (by exact_mod_cast h8)
    have hMinv : (N : ℝ) * (N : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hM0.ne'
    have hid : (N : ℝ) ^ 2 * (Real.exp (-(t / 2 * nn)) *
          Real.exp (-(t * c) / N + t / 2 * e ^ 2 / N ^ 2) - Real.exp (-(t / 2 * nn))) +
        N * t * c * Real.exp (-(t / 2 * nn)) =
        Real.exp (-(t / 2 * nn)) * ((N : ℝ) ^ 2 * (Real.exp (-(t * c) / N + t / 2 * e ^ 2 / N ^ 2)
          - 1 - (-(t * c) / N + t / 2 * e ^ 2 / N ^ 2)) + t / 2 * e ^ 2) := by
      linear_combination (-(N * t * c * Real.exp (-(t / 2 * nn))) +
        Real.exp (-(t / 2 * nn)) * (t / 2 * e ^ 2) * ((N : ℝ) * (N : ℝ)⁻¹ + 1)) * hMinv
    rw [hid]
    obtain ⟨X, hX⟩ : ∃ X, X = -(t * c) / N + t / 2 * e ^ 2 / N ^ 2 := ⟨_, rfl⟩
    rw [← hX] at hX1 hX2 ⊢
    have h1 := abs_exp_sub_one_sub_le X
    have h2 : Real.exp |X| ≤ Real.exp (3 / 16 * t * nn) := Real.exp_le_exp.mpr hX2
    have h3 : Real.exp (-(t / 2 * nn)) * Real.exp (3 / 16 * t * nn) ≤
        Real.exp (-(t / 4 * nn)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hNX : (N : ℝ) ^ 2 * X ^ 2 ≤ (3 / 2 * t * (nn : ℝ) ^ 2) ^ 2 := by
      have a1 : (N : ℝ) ^ 2 * X ^ 2 = ((N : ℝ) * |X|) ^ 2 := by rw [mul_pow, sq_abs]
      rw [a1]
      exact pow_le_pow_left₀ (by positivity) hX1 2
    have hA : |(N : ℝ) ^ 2 * (Real.exp X - 1 - X) + t / 2 * e ^ 2| ≤
        9 / 2 * t ^ 2 * (nn : ℝ) ^ 4 * Real.exp (3 / 16 * t * nn) + t / 2 * (nn : ℝ) ^ 2 := by
      have hq : 0 ≤ t / 2 * e ^ 2 := mul_nonneg (by linarith) (sq_nonneg e)
      have a1 : (N : ℝ) ^ 2 * |Real.exp X - 1 - X| ≤ (N : ℝ) ^ 2 * (2 * X ^ 2 * Real.exp |X|) :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      have a2 : (N : ℝ) ^ 2 * (2 * X ^ 2 * Real.exp |X|) ≤
          2 * (3 / 2 * t * (nn : ℝ) ^ 2) ^ 2 * Real.exp (3 / 16 * t * nn) := by
        calc (N : ℝ) ^ 2 * (2 * X ^ 2 * Real.exp |X|) =
            2 * ((N : ℝ) ^ 2 * X ^ 2) * Real.exp |X| := by ring
          _ ≤ 2 * (3 / 2 * t * (nn : ℝ) ^ 2) ^ 2 * Real.exp (3 / 16 * t * nn) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hNX two_pos.le) h2 (by positivity)
              (by positivity)
      have a3 : t / 2 * e ^ 2 ≤ t / 2 * (nn : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left he2 (by linarith)
      calc |(N : ℝ) ^ 2 * (Real.exp X - 1 - X) + t / 2 * e ^ 2|
          ≤ |(N : ℝ) ^ 2 * (Real.exp X - 1 - X)| + |t / 2 * e ^ 2| := abs_add_le _ _
        _ = (N : ℝ) ^ 2 * |Real.exp X - 1 - X| + t / 2 * e ^ 2 := by
            rw [abs_mul, abs_of_nonneg (sq_nonneg (N : ℝ)), abs_of_nonneg hq]
        _ ≤ 2 * (3 / 2 * t * (nn : ℝ) ^ 2) ^ 2 * Real.exp (3 / 16 * t * nn) +
            t / 2 * (nn : ℝ) ^ 2 := by linarith
        _ = 9 / 2 * t ^ 2 * (nn : ℝ) ^ 4 * Real.exp (3 / 16 * t * nn) +
            t / 2 * (nn : ℝ) ^ 2 := by ring
    have hk1 : 0 ≤ 9 / 2 * t ^ 2 * (nn : ℝ) ^ 4 := by positivity
    have hk2 : 0 ≤ t / 2 * (nn : ℝ) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hk : 9 / 2 * t ^ 2 * (nn : ℝ) ^ 4 + t / 2 * (nn : ℝ) ^ 2 ≤
        (128 + 8 * t + 5 * t ^ 2) * (nn : ℝ) ^ 4 := by
      have a1 := mul_le_mul_of_nonneg_left h24 (show (0 : ℝ) ≤ t / 2 by linarith)
      have a2 := mul_nonneg (show (0 : ℝ) ≤ 128 + 15 / 2 * t + 1 / 2 * t ^ 2 by linarith [sq_nonneg t]) hn4
      linarith
    rw [abs_mul, abs_of_pos hL0]
    calc Real.exp (-(t / 2 * nn)) * |(N : ℝ) ^ 2 * (Real.exp X - 1 - X) + t / 2 * e ^ 2|
        ≤ Real.exp (-(t / 2 * nn)) *
            (9 / 2 * t ^ 2 * (nn : ℝ) ^ 4 * Real.exp (3 / 16 * t * nn) +
              t / 2 * (nn : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hA hL0.le
      _ = Real.exp (-(t / 2 * nn)) * Real.exp (3 / 16 * t * nn) *
            (9 / 2 * t ^ 2 * (nn : ℝ) ^ 4) +
            Real.exp (-(t / 2 * nn)) * (t / 2 * (nn : ℝ) ^ 2) := by ring
      _ ≤ Real.exp (-(t / 4 * nn)) * (9 / 2 * t ^ 2 * (nn : ℝ) ^ 4) +
            Real.exp (-(t / 4 * nn)) * (t / 2 * (nn : ℝ) ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_right h3 hk1) (mul_le_mul_of_nonneg_right hL hk2)
      _ = Real.exp (-(t / 4 * nn)) * (9 / 2 * t ^ 2 * (nn : ℝ) ^ 4 + t / 2 * (nn : ℝ) ^ 2) := by
          ring
      _ ≤ Real.exp (-(t / 4 * nn)) * ((128 + 8 * t + 5 * t ^ 2) * (nn : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_left hk hE4.le
      _ = (128 + 8 * t + 5 * t ^ 2) * ((nn : ℝ) ^ 4 * Real.exp (-(t / 4 * nn))) := by ring
  · have h8' : (N : ℝ) < 8 * nn := by exact_mod_cast not_le.mp h8
    have hs : |s - Real.exp (-(t / 2 * nn))| ≤ 2 * Real.exp (-(t / 4 * nn)) := by
      calc |s - Real.exp (-(t / 2 * nn))| ≤ |s| + |Real.exp (-(t / 2 * nn))| := abs_sub _ _
        _ = |s| + Real.exp (-(t / 2 * nn)) := by rw [abs_of_pos hL0]
        _ ≤ 2 * Real.exp (-(t / 4 * nn)) := by linarith
    have hN2 : (N : ℝ) ^ 2 ≤ 64 * (nn : ℝ) ^ 2 := by
      have a1 := pow_le_pow_left₀ hM0.le h8'.le 2
      linarith [show (8 * (nn : ℝ)) ^ 2 = 64 * (nn : ℝ) ^ 2 by ring]
    have hA : |(N : ℝ) ^ 2 * (s - Real.exp (-(t / 2 * nn)))| ≤
        64 * (nn : ℝ) ^ 2 * (2 * Real.exp (-(t / 4 * nn))) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (N : ℝ))]
      exact mul_le_mul hN2 hs (abs_nonneg _) (by positivity)
    have hB : |(N : ℝ) * t * c * Real.exp (-(t / 2 * nn))| ≤
        8 * nn * t * (nn : ℝ) ^ 2 * Real.exp (-(t / 4 * nn)) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hM0, abs_of_pos ht, abs_of_pos hL0]
      have a1 : (N : ℝ) * t ≤ 8 * nn * t := mul_le_mul_of_nonneg_right h8'.le ht.le
      have h8t : 0 ≤ 8 * (nn : ℝ) * t := mul_nonneg (by positivity) ht.le
      have a2 : (N : ℝ) * t * |c| ≤ 8 * nn * t * (nn : ℝ) ^ 2 :=
        mul_le_mul a1 hc (abs_nonneg _) h8t
      exact mul_le_mul a2 hL hL0.le (mul_nonneg h8t (sq_nonneg _))
    have hk : 128 * (nn : ℝ) ^ 2 + 8 * t * (nn : ℝ) ^ 3 ≤
        (128 + 8 * t + 5 * t ^ 2) * (nn : ℝ) ^ 4 := by
      have a1 := mul_le_mul_of_nonneg_left h34 (show (0 : ℝ) ≤ 8 * t by linarith)
      have a2 := mul_nonneg (show (0 : ℝ) ≤ 5 * t ^ 2 by positivity) hn4
      linarith
    calc |(N : ℝ) ^ 2 * (s - Real.exp (-(t / 2 * nn))) + N * t * c * Real.exp (-(t / 2 * nn))|
        ≤ |(N : ℝ) ^ 2 * (s - Real.exp (-(t / 2 * nn)))| +
            |(N : ℝ) * t * c * Real.exp (-(t / 2 * nn))| := abs_add_le _ _
      _ ≤ 64 * (nn : ℝ) ^ 2 * (2 * Real.exp (-(t / 4 * nn))) +
            8 * nn * t * (nn : ℝ) ^ 2 * Real.exp (-(t / 4 * nn)) := add_le_add hA hB
      _ = Real.exp (-(t / 4 * nn)) * (128 * (nn : ℝ) ^ 2 + 8 * t * (nn : ℝ) ^ 3) := by ring
      _ ≤ Real.exp (-(t / 4 * nn)) * ((128 + 8 * t + 5 * t ^ 2) * (nn : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_left hk hE4.le
      _ = (128 + 8 * t + 5 * t ^ 2) * ((nn : ℝ) ^ 4 * Real.exp (-(t / 4 * nn))) := by ring

/-! ## Dominated convergence -/

section Abstract

variable {β : Type*} {n : β → ℕ} {C D : β → ℝ} {S : ℕ → β → ℝ} {t : ℝ}

/-- Powers of the size against `e^{-a n}` are summable once `e^{-tn/8}` is, for `a ≥ t/4`. -/
theorem summable_pow_mul_exp (ht : 0 < t) (hsum : Summable fun d => Real.exp (-(t / 8 * n d)))
    (k : ℕ) {a : ℝ} (ha : t / 4 ≤ a) :
    Summable fun d => (n d : ℝ) ^ k * Real.exp (-(a * n d)) := by
  have ha0 : 0 < a := by linarith
  refine Summable.of_nonneg_of_le (fun d => by positivity) (fun d => ?_)
    (hsum.mul_left (k ! * (2 / a) ^ k))
  have hn : (0 : ℝ) ≤ n d := Nat.cast_nonneg _
  have a1 := mul_le_mul_of_nonneg_right ha hn
  calc (n d : ℝ) ^ k * Real.exp (-(a * n d)) ≤ k ! * (2 / a) ^ k * Real.exp (-(a / 2 * n d)) :=
        pow_mul_exp_neg_le k ha0 hn
    _ ≤ k ! * (2 / a) ^ k * Real.exp (-(t / 8 * n d)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
          (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (div_nonneg zero_le_two ha0.le) k))

theorem summable_weight (ht : 0 < t) (hsum : Summable fun d => Real.exp (-(t / 8 * n d))) :
    Summable fun d => Real.exp (-(t / 2 * n d)) := by
  refine Summable.of_nonneg_of_le (fun d => (Real.exp_pos _).le) (fun d => ?_) hsum
  have hn : (0 : ℝ) ≤ n d := Nat.cast_nonneg _
  have a1 : 0 ≤ t * n d := mul_nonneg ht.le hn
  exact Real.exp_le_exp.mpr (by linarith)

theorem summable_content_weight (ht : 0 < t) (hsum : Summable fun d => Real.exp (-(t / 8 * n d)))
    (hC : ∀ d, |C d| ≤ (n d : ℝ) ^ 2) :
    Summable fun d => C d * Real.exp (-(t / 2 * n d)) := by
  refine Summable.of_norm_bounded (summable_pow_mul_exp ht hsum 2 (a := t / 2) (by linarith))
    fun d => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (hC d) (Real.exp_pos _).le

/-- The limit at second order is a convergent sum. -/
theorem summable_second (ht : 0 < t) (hsum : Summable fun d => Real.exp (-(t / 8 * n d)))
    (hC : ∀ d, |C d| ≤ (n d : ℝ) ^ 2) (hD : ∀ d, |D d| ≤ n d) :
    Summable fun d => Real.exp (-(t / 2 * n d)) * (t ^ 2 * C d ^ 2 / 2 + t * D d ^ 2 / 2) := by
  have h4 := summable_pow_mul_exp ht hsum 4 (a := t / 2) (by linarith)
  have h2 := summable_pow_mul_exp ht hsum 2 (a := t / 2) (by linarith)
  refine Summable.of_nonneg_of_le (fun d => ?_) (fun d => ?_)
    ((h4.mul_left (t ^ 2 / 2)).add (h2.mul_left (t / 2)))
  · have : 0 ≤ t ^ 2 * C d ^ 2 / 2 + t * D d ^ 2 / 2 := by
      have a1 : 0 ≤ t ^ 2 * C d ^ 2 := by positivity
      have a2 : 0 ≤ t * D d ^ 2 := mul_nonneg ht.le (sq_nonneg _)
      linarith
    exact mul_nonneg (Real.exp_pos _).le this
  · have hn : (0 : ℝ) ≤ n d := Nat.cast_nonneg _
    have hC2 : C d ^ 2 ≤ ((n d : ℝ) ^ 2) ^ 2 := by
      rw [← sq_abs (C d)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hC d) 2
    have hD2 : D d ^ 2 ≤ (n d : ℝ) ^ 2 := by
      rw [← sq_abs (D d)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hD d) 2
    have hE := Real.exp_pos (-(t / 2 * n d))
    have a1 : t ^ 2 * C d ^ 2 / 2 ≤ t ^ 2 / 2 * (n d : ℝ) ^ 4 := by
      have := mul_le_mul_of_nonneg_left hC2 (sq_nonneg t)
      linarith
    have a2 : t * D d ^ 2 / 2 ≤ t / 2 * (n d : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hD2 ht.le
      linarith
    have a3 := add_le_add a1 a2
    calc Real.exp (-(t / 2 * n d)) * (t ^ 2 * C d ^ 2 / 2 + t * D d ^ 2 / 2)
        ≤ Real.exp (-(t / 2 * n d)) * (t ^ 2 / 2 * (n d : ℝ) ^ 4 + t / 2 * (n d : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left a3 hE.le
      _ = t ^ 2 / 2 * ((n d : ℝ) ^ 4 * Real.exp (-(t / 2 * n d))) +
            t / 2 * ((n d : ℝ) ^ 2 * Real.exp (-(t / 2 * n d))) := by ring

/-- **First order.** Under the hypotheses of the file, `N (∑ S_N - ∑ L) → -t ∑ C L`. -/
theorem tendsto_first_correction (ht : 0 < t)
    (hC : ∀ d, |C d| ≤ (n d : ℝ) ^ 2) (hD : ∀ d, |D d| ≤ n d)
    (hsum : Summable fun d => Real.exp (-(t / 8 * n d)))
    (hle : ∀ N : ℕ, 1 ≤ N → ∀ d, |S N d| ≤ Real.exp (-(t / 4 * n d)))
    (heq : ∀ N : ℕ, 1 ≤ N → ∀ d, 8 * n d ≤ N →
      S N d = Real.exp (-(t / 2 * n d)) * Real.exp (-(t * C d) / N + t / 2 * D d ^ 2 / N ^ 2)) :
    Tendsto (fun N : ℕ => (N : ℝ) * (∑' d, S N d - ∑' d, Real.exp (-(t / 2 * n d)))) atTop
      (𝓝 (-t * ∑' d, C d * Real.exp (-(t / 2 * n d)))) := by
  have hL := summable_weight ht hsum
  have hS : ∀ N : ℕ, 1 ≤ N → Summable (S N) := fun N hN =>
    Summable.of_norm_bounded hsum fun d => by
      rw [Real.norm_eq_abs]
      have hn : (0 : ℝ) ≤ n d := Nat.cast_nonneg _
      have a1 : 0 ≤ t * n d := mul_nonneg ht.le hn
      exact (hle N hN d).trans (Real.exp_le_exp.mpr (by linarith))
  have hG := (summable_pow_mul_exp ht hsum 4 (a := t / 4) le_rfl).mul_left
    (128 + 8 * t + 5 * t ^ 2)
  have hlim : ∀ d, Tendsto (fun N : ℕ => (N : ℝ) * (S N d - Real.exp (-(t / 2 * n d)))) atTop
      (𝓝 (-t * C d * Real.exp (-(t / 2 * n d)))) := by
    intro d
    have hx : Tendsto (fun N : ℕ => (N : ℝ) * (-(t * C d) / N + t / 2 * D d ^ 2 / N ^ 2))
        atTop (𝓝 (-(t * C d))) := by
      have h := (tendsto_const_div_atTop_nhds_zero_nat (t / 2 * D d ^ 2)).const_add (-(t * C d))
      rw [add_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hNN : (N : ℝ) * (N : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hN'
      linear_combination (-(-(t * C d) + t / 2 * D d ^ 2 / N)) * hNN
    have h1 := (tendsto_mul_exp_sub_one hx).const_mul (Real.exp (-(t / 2 * n d)))
    rw [show Real.exp (-(t / 2 * n d)) * -(t * C d) = -t * C d * Real.exp (-(t / 2 * n d)) by
      ring] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (max 1 (8 * n d))] with N hN
    rw [heq N (le_of_max_le_left hN) d (le_of_max_le_right hN)]
    ring
  have hbound : ∀ᶠ N : ℕ in atTop, ∀ d,
      ‖(N : ℝ) * (S N d - Real.exp (-(t / 2 * n d)))‖ ≤
        (128 + 8 * t + 5 * t ^ 2) * ((n d : ℝ) ^ 4 * Real.exp (-(t / 4 * n d))) := by
    filter_upwards [eventually_ge_atTop 1] with N hN d
    rw [Real.norm_eq_abs]
    exact dom_first ht hN (hC d) (hD d) (hle N hN d) (heq N hN d)
  have key := tendsto_tsum_of_dominated_convergence hG hlim hbound
  have e : ∑' d, -t * C d * Real.exp (-(t / 2 * n d)) =
      -t * ∑' d, C d * Real.exp (-(t / 2 * n d)) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun d => by ring
  rw [e] at key
  refine key.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [tsum_mul_left, (hS N hN).tsum_sub hL]

/-- **Second order.** If moreover `∑ C L = 0`, then `N² (∑ S_N - ∑ L) → ∑ L (t² C²/2 + t D²/2)`. -/
theorem tendsto_second_correction (ht : 0 < t)
    (hC : ∀ d, |C d| ≤ (n d : ℝ) ^ 2) (hD : ∀ d, |D d| ≤ n d)
    (hsum : Summable fun d => Real.exp (-(t / 8 * n d)))
    (hle : ∀ N : ℕ, 1 ≤ N → ∀ d, |S N d| ≤ Real.exp (-(t / 4 * n d)))
    (heq : ∀ N : ℕ, 1 ≤ N → ∀ d, 8 * n d ≤ N →
      S N d = Real.exp (-(t / 2 * n d)) * Real.exp (-(t * C d) / N + t / 2 * D d ^ 2 / N ^ 2))
    (hsym : ∑' d, C d * Real.exp (-(t / 2 * n d)) = 0) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ 2 * (∑' d, S N d - ∑' d, Real.exp (-(t / 2 * n d)))) atTop
      (𝓝 (∑' d, Real.exp (-(t / 2 * n d)) * (t ^ 2 * C d ^ 2 / 2 + t * D d ^ 2 / 2))) := by
  have hL := summable_weight ht hsum
  have hCL := summable_content_weight ht hsum hC
  have hS : ∀ N : ℕ, 1 ≤ N → Summable (S N) := fun N hN =>
    Summable.of_norm_bounded hsum fun d => by
      rw [Real.norm_eq_abs]
      have hn : (0 : ℝ) ≤ n d := Nat.cast_nonneg _
      have a1 : 0 ≤ t * n d := mul_nonneg ht.le hn
      exact (hle N hN d).trans (Real.exp_le_exp.mpr (by linarith))
  have hG := (summable_pow_mul_exp ht hsum 4 (a := t / 4) le_rfl).mul_left
    (128 + 8 * t + 5 * t ^ 2)
  have hlim : ∀ d, Tendsto (fun N : ℕ => (N : ℝ) ^ 2 * (S N d - Real.exp (-(t / 2 * n d))) +
      N * t * C d * Real.exp (-(t / 2 * n d))) atTop
      (𝓝 (Real.exp (-(t / 2 * n d)) * (t ^ 2 * C d ^ 2 / 2 + t * D d ^ 2 / 2))) := by
    intro d
    have hx : Tendsto (fun N : ℕ => (N : ℝ) * (-(t * C d) / N + t / 2 * D d ^ 2 / N ^ 2))
        atTop (𝓝 (-(t * C d))) := by
      have h := (tendsto_const_div_atTop_nhds_zero_nat (t / 2 * D d ^ 2)).const_add (-(t * C d))
      rw [add_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hNN : (N : ℝ) * (N : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hN'
      linear_combination (-(-(t * C d) + t / 2 * D d ^ 2 / N)) * hNN
    have hx' : Tendsto (fun N : ℕ => (N : ℝ) ^ 2 * (-(t * C d) / N + t / 2 * D d ^ 2 / N ^ 2) -
        N * -(t * C d)) atTop (𝓝 (t / 2 * D d ^ 2)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hNN : (N : ℝ) * (N : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hN'
      linear_combination (t * C d * N - t / 2 * D d ^ 2 * ((N : ℝ) * (N : ℝ)⁻¹ + 1)) * hNN
    have h1 := (tendsto_sq_mul_exp_sub_one hx hx').const_mul (Real.exp (-(t / 2 * n d)))
    rw [show Real.exp (-(t / 2 * n d)) * ((-(t * C d)) ^ 2 / 2 + t / 2 * D d ^ 2) =
      Real.exp (-(t / 2 * n d)) * (t ^ 2 * C d ^ 2 / 2 + t * D d ^ 2 / 2) by ring] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (max 1 (8 * n d))] with N hN
    rw [heq N (le_of_max_le_left hN) d (le_of_max_le_right hN)]
    ring
  have hbound : ∀ᶠ N : ℕ in atTop, ∀ d,
      ‖(N : ℝ) ^ 2 * (S N d - Real.exp (-(t / 2 * n d))) +
          N * t * C d * Real.exp (-(t / 2 * n d))‖ ≤
        (128 + 8 * t + 5 * t ^ 2) * ((n d : ℝ) ^ 4 * Real.exp (-(t / 4 * n d))) := by
    filter_upwards [eventually_ge_atTop 1] with N hN d
    rw [Real.norm_eq_abs]
    exact dom_second ht hN (hC d) (hD d) (hle N hN d) (heq N hN d)
  have key := tendsto_tsum_of_dominated_convergence hG hlim hbound
  refine key.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hA : Summable fun d => (N : ℝ) ^ 2 * (S N d - Real.exp (-(t / 2 * n d))) :=
    ((hS N hN).sub hL).mul_left _
  have e2 : ∑' d, ((N : ℝ) ^ 2 * (S N d - Real.exp (-(t / 2 * n d))) +
        N * t * C d * Real.exp (-(t / 2 * n d))) =
      ∑' d, (N : ℝ) ^ 2 * (S N d - Real.exp (-(t / 2 * n d))) +
        N * t * ∑' d, C d * Real.exp (-(t / 2 * n d)) := by
    rw [← tsum_mul_left, ← hA.tsum_add (hCL.mul_left _)]
    exact tsum_congr fun d => by ring
  rw [e2, hsym, mul_zero, add_zero, tsum_mul_left, (hS N hN).tsum_sub hL]

end Abstract

end
end Theory.EuclideanWord.Strings
end

/- math/EuclideanWordTorusCorrection.lean -/
section
/-!
# SU(N) gauge theory on a torus: no `1/N` term, and the `1/N²` term

Row 7n proved that Migdal's torus partition function of SU(N) Yang–Mills theory,
`torusZSU N t = ∑_w e^{-t C₂(w)/(2N)}` with `t = λ · area`, converges to
`Z_∞(t) = φ(t/2)⁻²` as `N → ∞`. This file finds the next two terms of the expansion in `1/N`.

Write a highest weight with zero last entry relative to its middle row, as in row 7n: two Young
diagrams `λ, μ`. For `8(|λ| + |μ|) ≤ N` both fit beside the middle row, and the SU(N) Casimir is
exactly

  `C₂ = N(|λ| + |μ|) + 2c(λ) + 2c(μ) - (|λ| - |μ|)²/N`,

where `c(λ)` is the content of `λ`, the sum over its boxes of the column index minus the row index
(`summandSU_exact`). So with `q = e^{-t/2}` the weight of the pair is
`q^{|λ|+|μ|} e^{-t(c(λ)+c(μ))/N + t(|λ|-|μ|)²/(2N²)}`.

* **No `1/N` term** (`torusZSU_first_order`): for `t > 0`, `N (torusZSU N t - Z_∞(t)) → 0`. The
  coefficient of `1/N` would be `-t ∑ (c(λ)+c(μ)) q^{|λ|+|μ|}`, which vanishes because transposing
  both diagrams keeps the sizes and reverses the sign of the contents.
* **The `1/N²` term** (`torusZSU_second_order`): for `t > 0`,
  `N² (torusZSU N t - Z_∞(t)) → torusCorrection t`, where

    `torusCorrection t = ∑_{λ,μ} q^{|λ|+|μ|} (t² (c(λ)+c(μ))²/2 + t (|λ|-|μ|)²/2)`,

  and `torusCorrection t > 0` (`torusCorrection_pos`).

The proof is dominated convergence for sums: the analytic estimates are in
`EuclideanWordTorusExpansion`, the content and the transposition in `EuclideanWordTorusContent`,
and the uniform bound `e^{-t(|λ|+|μ|)/4}` is row 7n's `summandSU_le`.

Migdal's formula and Weyl's classification remain inputs, as in rows 7l and 7n. The closed form
`torusCorrection t = t² φ(t/2)⁻¹ ∑_λ c(λ)² q^{|λ|} + t φ(t/2)⁻² ∑_{n ≥ 1} n σ(n) qⁿ` is proved in
`EuclideanWordTorusSecond`. Not proved: the Gross–Taylor interpretation of the coefficient by
branched covering maps, the terms beyond `1/N²`, and the analogous expansion for U(N).
-/
namespace Theory.EuclideanWord.Strings
noncomputable section
set_option autoImplicit false

open Filter Topology Finset
open scoped Nat Real

/-! ## The weight of a pair of diagrams -/

/-- **The SU(N) weight of a pair of diagrams.** If `8(|λ| + |μ|) ≤ N`, the weight of the pair
`(λ, μ)` in Migdal's sum is `e^{-t(|λ|+|μ|)/2} e^{-t(c(λ)+c(μ))/N + t(|λ|-|μ|)²/(2N²)}`. -/
theorem summandSU_exact {N : ℕ} (hN : 1 ≤ N) (t : ℝ) {δ δ' : Diagram}
    (h8 : 8 * (size δ + size δ') ≤ N) :
    summandSU N t (δ, δ') = Real.exp (-(t / 2 * ((size δ + size δ' : ℕ) : ℝ))) *
      Real.exp (-(t * ((content δ + content δ' : ℤ) : ℝ)) / N +
        t / 2 * ((size δ : ℝ) - size δ') ^ 2 / N ^ 2) := by
  have hu : size δ ≤ up N := by unfold up; omega
  have hd : size δ' ≤ down N := by unfold down; omega
  have hf1 : Fits (up N) δ := fits_mono (fits_size δ) hu
  have hf2 : Fits (down N) δ' := fits_mono (fits_size δ') hd
  rw [summandSU_of_fits hf1 hf2, ← Real.exp_add]
  have hcas := casimir_assemble_norm (up N) (down N) 0 δ δ'
  have hsum := sum_assemble (up N) (down N) 0 δ δ'
  rw [up_down hN, rows_size_int hf1, rows_size_int hf2, neg_zero, rem_eq_content hf1,
    rem_eq_content hf2] at hcas
  rw [up_down hN, rows_size_int hf1, rows_size_int hf2] at hsum
  rw [casimirSUseq, hcas, hsum]
  congr 1
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hNN : (N : ℝ) * (N : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hN'
  push_cast
  linear_combination (-(t / 2 * ((size δ : ℝ) + size δ'))) * hNN

theorem majorantSU_eq (t : ℝ) (d : Diagram × Diagram) :
    majorantSU t d = Real.exp (-(t / 4 * ((size d.1 + size d.2 : ℕ) : ℝ))) := by
  rw [majorantSU, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  push_cast
  ring

theorem limitSU_eq (t : ℝ) (d : Diagram × Diagram) :
    limitSU t d = Real.exp (-(t / 2 * ((size d.1 + size d.2 : ℕ) : ℝ))) := by
  rw [limitSU, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  push_cast
  ring

/-! ## The hypotheses of the expansion -/

theorem abs_pair_content_le (d : Diagram × Diagram) :
    |((content d.1 + content d.2 : ℤ) : ℝ)| ≤ ((size d.1 + size d.2 : ℕ) : ℝ) ^ 2 := by
  have h1 := abs_content_le d.1
  have h2 := abs_content_le d.2
  have h3 := abs_add_le (content d.1) (content d.2)
  have h5 : (0 : ℤ) ≤ (size d.1 : ℤ) * size d.2 := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h6 : |content d.1 + content d.2| ≤ ((size d.1 + size d.2 : ℕ) : ℤ) ^ 2 := by
    push_cast
    linarith
  exact_mod_cast h6

theorem abs_pair_size_le (d : Diagram × Diagram) :
    |(size d.1 : ℝ) - size d.2| ≤ ((size d.1 + size d.2 : ℕ) : ℝ) := by
  have h1 : (0 : ℝ) ≤ size d.1 := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ size d.2 := Nat.cast_nonneg _
  rw [abs_le]
  push_cast
  constructor <;> linarith

theorem summable_pair_weight {t : ℝ} (ht : 0 < t) :
    Summable fun d : Diagram × Diagram =>
      Real.exp (-(t / 8 * ((size d.1 + size d.2 : ℕ) : ℝ))) := by
  refine (majorantSU_summable (half_pos ht)).congr fun d => ?_
  rw [majorantSU_eq]
  congr 1
  ring

theorem summandSU_abs_le {t : ℝ} (ht : 0 < t) (N : ℕ) (hN : 1 ≤ N) (d : Diagram × Diagram) :
    |summandSU N t d| ≤ Real.exp (-(t / 4 * ((size d.1 + size d.2 : ℕ) : ℝ))) := by
  rw [← majorantSU_eq, ← Real.norm_eq_abs]
  exact summandSU_le hN ht d

theorem summandSU_exact' {t : ℝ} (N : ℕ) (hN : 1 ≤ N) (d : Diagram × Diagram)
    (h8 : 8 * (size d.1 + size d.2) ≤ N) :
    summandSU N t d = Real.exp (-(t / 2 * ((size d.1 + size d.2 : ℕ) : ℝ))) *
      Real.exp (-(t * ((content d.1 + content d.2 : ℤ) : ℝ)) / N +
        t / 2 * ((size d.1 : ℝ) - size d.2) ^ 2 / N ^ 2) :=
  summandSU_exact hN t h8

/-- The coefficient of `1/N` vanishes: transposing both diagrams reverses the sign of the contents
and keeps the sizes. -/
theorem content_sum_zero (t : ℝ) :
    ∑' d : Diagram × Diagram, ((content d.1 + content d.2 : ℤ) : ℝ) *
      Real.exp (-(t / 2 * ((size d.1 + size d.2 : ℕ) : ℝ))) = 0 := by
  refine tsum_eq_zero_of_transpose fun d => ?_
  show ((content (transpose d.1) + content (transpose d.2) : ℤ) : ℝ) *
      Real.exp (-(t / 2 * ((size (transpose d.1) + size (transpose d.2) : ℕ) : ℝ))) =
    -(((content d.1 + content d.2 : ℤ) : ℝ) *
      Real.exp (-(t / 2 * ((size d.1 + size d.2 : ℕ) : ℝ))))
  rw [content_transpose, content_transpose, size_transpose, size_transpose]
  push_cast
  ring

theorem limit_tsum_eq {t : ℝ} (ht : 0 < t) :
    ∑' d : Diagram × Diagram, Real.exp (-(t / 2 * ((size d.1 + size d.2 : ℕ) : ℝ))) =
      (ThermalCircle.euler (t / 2))⁻¹ ^ 2 := by
  rw [← limitSU_tsum ht]
  exact tsum_congr fun d => (limitSU_eq t d).symm

/-! ## No `1/N` term -/

/-- **No `1/N` term.** For `t > 0`, `N (torusZSU N t - φ(t/2)⁻²) → 0`: the SU(N) partition function
on a torus has no correction of order `1/N`. -/
theorem torusZSU_first_order {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N : ℕ => (N : ℝ) * (torusZSU N t - (ThermalCircle.euler (t / 2))⁻¹ ^ 2)) atTop
      (𝓝 0) := by
  have h := tendsto_first_correction (S := fun N d => summandSU N t d)
    (n := fun d : Diagram × Diagram => size d.1 + size d.2)
    (C := fun d => ((content d.1 + content d.2 : ℤ) : ℝ))
    (D := fun d => (size d.1 : ℝ) - size d.2) ht abs_pair_content_le abs_pair_size_le
    (summable_pair_weight ht) (summandSU_abs_le ht) summandSU_exact'
  rw [content_sum_zero, mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [torusZSU_eq hN t, limit_tsum_eq ht]

/-! ## The `1/N²` term -/

/-- The coefficient of `1/N²` in the expansion of Migdal's SU(N) torus partition function:
`∑_{λ,μ} q^{|λ|+|μ|} (t² (c(λ)+c(μ))²/2 + t (|λ|-|μ|)²/2)` with `q = e^{-t/2}`, where `c` is the
content. -/
def torusCorrection (t : ℝ) : ℝ :=
  ∑' d : Diagram × Diagram, Real.exp (-(t / 2)) ^ (size d.1 + size d.2) *
    (t ^ 2 * ((content d.1 + content d.2 : ℤ) : ℝ) ^ 2 / 2 +
      t * ((size d.1 : ℝ) - size d.2) ^ 2 / 2)

theorem torusCorrection_eq (t : ℝ) :
    torusCorrection t = ∑' d : Diagram × Diagram,
      Real.exp (-(t / 2 * ((size d.1 + size d.2 : ℕ) : ℝ))) *
        (t ^ 2 * ((content d.1 + content d.2 : ℤ) : ℝ) ^ 2 / 2 +
          t * ((size d.1 : ℝ) - size d.2) ^ 2 / 2) := by
  refine tsum_congr fun d => ?_
  rw [← Real.exp_nat_mul, show ((size d.1 + size d.2 : ℕ) : ℝ) * -(t / 2) =
    -(t / 2 * ((size d.1 + size d.2 : ℕ) : ℝ)) by ring]

/-- **The `1/N²` term.** For `t > 0`, `N² (torusZSU N t - φ(t/2)⁻²) → torusCorrection t`. -/
theorem torusZSU_second_order {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ 2 * (torusZSU N t - (ThermalCircle.euler (t / 2))⁻¹ ^ 2))
      atTop (𝓝 (torusCorrection t)) := by
  have h := tendsto_second_correction (S := fun N d => summandSU N t d)
    (n := fun d : Diagram × Diagram => size d.1 + size d.2)
    (C := fun d => ((content d.1 + content d.2 : ℤ) : ℝ))
    (D := fun d => (size d.1 : ℝ) - size d.2) ht abs_pair_content_le abs_pair_size_le
    (summable_pair_weight ht) (summandSU_abs_le ht) summandSU_exact' (content_sum_zero t)
  rw [torusCorrection_eq]
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [torusZSU_eq hN t, limit_tsum_eq ht]

/-- The coefficient of `1/N²` is positive. -/
theorem torusCorrection_pos {t : ℝ} (ht : 0 < t) : 0 < torusCorrection t := by
  have hs := summable_second (n := fun d : Diagram × Diagram => size d.1 + size d.2)
    (C := fun d => ((content d.1 + content d.2 : ℤ) : ℝ))
    (D := fun d => (size d.1 : ℝ) - size d.2) ht (summable_pair_weight ht) abs_pair_content_le
    abs_pair_size_le
  rw [torusCorrection_eq]
  refine hs.tsum_pos (fun d => ?_) ((Finsupp.single 0 1 : Diagram), (0 : Diagram)) ?_
  · have h1 : 0 ≤ t ^ 2 * ((content d.1 + content d.2 : ℤ) : ℝ) ^ 2 / 2 := by positivity
    have h2 : 0 ≤ t * ((size d.1 : ℝ) - size d.2) ^ 2 / 2 :=
      div_nonneg (mul_nonneg ht.le (sq_nonneg _)) two_pos.le
    exact mul_nonneg (Real.exp_pos _).le (add_nonneg h1 h2)
  · have hd0 : size (Finsupp.single 0 1 : Diagram) = 1 := (size_single 0 1).trans (by norm_num)
    show 0 < Real.exp (-(t / 2 * ((size (Finsupp.single 0 1 : Diagram) + size (0 : Diagram) : ℕ)
        : ℝ))) * (t ^ 2 * ((content (Finsupp.single 0 1) + content 0 : ℤ) : ℝ) ^ 2 / 2 +
          t * ((size (Finsupp.single 0 1 : Diagram) : ℝ) - size (0 : Diagram)) ^ 2 / 2)
    rw [hd0, size_zero]
    refine mul_pos (Real.exp_pos _) ?_
    have h1 : 0 ≤ t ^ 2 * ((content (Finsupp.single 0 1) + content 0 : ℤ) : ℝ) ^ 2 / 2 := by
      positivity
    have h2 : t * (((1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) ^ 2 / 2 = t / 2 := by norm_num
    linarith

end
end Theory.EuclideanWord.Strings
end

/- math/EuclideanWordTorusMoments.lean -/
section
/-!
# Moments of the number of boxes and of the content

Weight each Young diagram `δ` by `x^{|δ|}` with `0 ≤ x < 1`, and write `P = ∑_δ x^{|δ|}`. This
file computes the sums needed for the closed form of the `1/N²` coefficient of the SU(N) torus
partition function.

* The content averages to zero: `∑_δ c(δ) x^{|δ|} = 0` (`content_moment_zero`), because
  transposing a diagram keeps its size and reverses the sign of its content.
* The variance of the number of boxes:
  `P ∑_δ |δ|² x^{|δ|} - (∑_δ |δ| x^{|δ|})² = P² ∑_{k ≥ 1} k² x^k / (1 - x^k)²` (`size_variance`).
  In the encoding by column heights, `|δ| = ∑_j (j + 1) δ_j`, and the column counts `δ_j` are
  independent under the weight `x^{|δ|}`. The proof needs only the shift `δ ↦ δ + e_j`, which adds
  a column of height `j + 1` (`tsum_shift`): it gives `∑_δ δ_j x^{|δ|} = y (1 - y)⁻¹ P` with
  `y = x^{j+1}` (`col_moment`) and the mixed moment `∑_δ |δ| δ_j x^{|δ|}` (`size_col_moment`).
  Summing over `j` (`hasSum_cols`) gives the two moments of `|δ|`.
* Lambert's series: `∑_{k ≥ 1} k² x^k / (1 - x^k)² = ∑_{n ≥ 1} n σ(n) xⁿ` (`hasSum_lambert_sq`),
  where `σ(n)` is the sum of the divisors of `n`: expand `x^k/(1 - x^k)² = ∑_m m x^{km}` and
  regroup the pairs `(k, m)` by `n = km`.

The moment hypotheses `hM` (summability of `|δ|^k x^{|δ|}`) are discharged for `x = e^{-b}`,
`b > 0`, by `moment_summable`.
-/
namespace Theory.EuclideanWord.Strings
noncomputable section
set_option autoImplicit false

open Filter Topology Finset
open scoped Nat

/-! ## Summability -/

/-- Every column count is at most the number of boxes. -/
theorem col_le_size (δ : Diagram) (j : ℕ) : δ j ≤ size δ := by
  by_cases h : δ j = 0
  · rw [h]
    exact Nat.zero_le _
  · have hle : δ j * (j + 1) ≤ size δ :=
      Finset.single_le_sum (f := fun j => δ j * (j + 1)) (fun _ _ => Nat.zero_le _)
        (Finsupp.mem_support_iff.mpr h)
    have h2 : δ j * 1 ≤ δ j * (j + 1) := Nat.mul_le_mul_left _ (by omega)
    omega

/-- The moments `∑_δ |δ|^k e^{-b|δ|}` converge for `b > 0`. -/
theorem moment_summable {b : ℝ} (hb : 0 < b) (k : ℕ) :
    Summable fun δ : Diagram => (size δ : ℝ) ^ k * Real.exp (-b) ^ size δ := by
  have h0 : 0 ≤ Real.exp (-(b / 4)) := (Real.exp_pos _).le
  have h1 : Real.exp (-(b / 4)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hsum : Summable fun δ : Diagram => Real.exp (-(2 * b / 8 * (size δ : ℝ))) := by
    refine (diagram_summable h0 h1).congr fun δ => ?_
    rw [← Real.exp_nat_mul, show (size δ : ℝ) * -(b / 4) = -(2 * b / 8 * (size δ : ℝ)) by ring]
  have h := summable_pow_mul_exp (n := size) (by linarith : (0 : ℝ) < 2 * b) hsum k (a := b)
    (by linarith)
  refine h.congr fun δ => ?_
  rw [← Real.exp_nat_mul, show (size δ : ℝ) * -b = -(b * (size δ : ℝ)) by ring]

section Moments

variable {x : ℝ}

theorem summable_norm_of_le {f : Diagram → ℝ} {k : ℕ}
    (hM : Summable fun δ : Diagram => (size δ : ℝ) ^ k * x ^ size δ)
    (h : ∀ δ, |f δ| ≤ (size δ : ℝ) ^ k * x ^ size δ) : Summable fun δ => ‖f δ‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun δ => (Real.norm_eq_abs _).le.trans (h δ))
    hM

theorem summable_of_le {f : Diagram → ℝ} {k : ℕ}
    (hM : Summable fun δ : Diagram => (size δ : ℝ) ^ k * x ^ size δ)
    (h : ∀ δ, |f δ| ≤ (size δ : ℝ) ^ k * x ^ size δ) : Summable f :=
  (summable_norm_of_le hM h).of_norm

theorem abs_col_le (hx0 : 0 ≤ x) (j : ℕ) (δ : Diagram) :
    |(δ j : ℝ) * x ^ size δ| ≤ (size δ : ℝ) ^ 1 * x ^ size δ := by
  rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 _)), pow_one]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast col_le_size δ j) (pow_nonneg hx0 _)

theorem abs_size_col_le (hx0 : 0 ≤ x) (j : ℕ) (δ : Diagram) :
    |(δ j : ℝ) * ((size δ : ℝ) * x ^ size δ)| ≤ (size δ : ℝ) ^ 2 * x ^ size δ := by
  have hs : (0 : ℝ) ≤ size δ := Nat.cast_nonneg _
  have hw : 0 ≤ x ^ size δ := pow_nonneg hx0 _
  rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hs hw)), sq, mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast col_le_size δ j) (mul_nonneg hs hw)

/-! ## Adding a column -/

/-- Adding a column of height `j + 1` is a bijection onto the diagrams with such a column. -/
theorem tsum_shift (j : ℕ) {g : Diagram → ℝ} (hg : ∀ δ : Diagram, δ j = 0 → g δ = 0) :
    ∑' δ : Diagram, g (δ + Finsupp.single j 1) = ∑' δ, g δ := by
  refine (add_left_injective (Finsupp.single j 1)).tsum_eq fun δ hδ => ?_
  have h : δ j ≠ 0 := fun h => (Function.mem_support.mp hδ) (hg δ h)
  exact ⟨δ - Finsupp.single j 1,
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr h))⟩

theorem shift_col (δ : Diagram) (j : ℕ) :
    (((δ + Finsupp.single j 1 : Diagram) j : ℕ) : ℝ) = (δ j : ℝ) + 1 := by
  rw [Finsupp.add_apply, Finsupp.single_eq_same, Nat.cast_add, Nat.cast_one]

theorem shift_size (δ : Diagram) (j : ℕ) :
    size (δ + Finsupp.single j 1) = size δ + (j + 1) := by
  rw [size_add, size_single, one_mul]

theorem solve_first {E P y : ℝ} (hy : y < 1) (h : E = y * E + y * P) :
    E = y * (1 - y)⁻¹ * P := by
  have hu : (1 - y) * (1 - y)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  linear_combination (1 - y)⁻¹ * h - E * hu

theorem solve_second {G M E P y k : ℝ} (hy : y < 1) (hE : E = y * (1 - y)⁻¹ * P)
    (h : G = y * G + y * M + y * k * E + y * k * P) :
    G = y * (1 - y)⁻¹ * M + k * (y * ((1 - y)⁻¹) ^ 2) * P := by
  have hu : (1 - y) * (1 - y)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  linear_combination (1 - y)⁻¹ * h + (1 - y)⁻¹ * y * k * hE +
    (-G - (1 - y)⁻¹ * y * k * P) * hu

/-- The mean column count: `∑_δ δ_j x^{|δ|} = y (1 - y)⁻¹ P` with `y = x^{j+1}`. -/
theorem col_moment (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hM : ∀ k : ℕ, Summable fun δ : Diagram => (size δ : ℝ) ^ k * x ^ size δ) (j : ℕ) :
    ∑' δ : Diagram, (δ j : ℝ) * x ^ size δ =
      x ^ (j + 1) * (1 - x ^ (j + 1))⁻¹ * ∑' δ : Diagram, x ^ size δ := by
  have hy1 : x ^ (j + 1) < 1 := pow_lt_one₀ hx0 hx1 (Nat.succ_ne_zero j)
  have hP : Summable fun δ : Diagram => x ^ size δ := diagram_summable hx0 hx1
  have hE : Summable fun δ : Diagram => (δ j : ℝ) * x ^ size δ :=
    summable_of_le (hM 1) (abs_col_le hx0 j)
  have hshift : ∑' δ : Diagram, (((δ + Finsupp.single j 1 : Diagram) j : ℕ) : ℝ) *
      x ^ size (δ + Finsupp.single j 1) = ∑' δ : Diagram, (δ j : ℝ) * x ^ size δ :=
    tsum_shift j (g := fun δ => (δ j : ℝ) * x ^ size δ) fun δ h => by
      simp only [h, Nat.cast_zero, zero_mul]
  have e1 : ∀ δ : Diagram, (((δ + Finsupp.single j 1 : Diagram) j : ℕ) : ℝ) *
      x ^ size (δ + Finsupp.single j 1) =
        x ^ (j + 1) * ((δ j : ℝ) * x ^ size δ) + x ^ (j + 1) * x ^ size δ := by
    intro δ
    rw [shift_col, shift_size, pow_add]
    ring
  rw [tsum_congr e1, (hE.mul_left _).tsum_add (hP.mul_left _), tsum_mul_left,
    tsum_mul_left] at hshift
  exact solve_first hy1 hshift.symm

/-- The mixed moment `∑_δ δ_j |δ| x^{|δ|}`. -/
theorem size_col_moment (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hM : ∀ k : ℕ, Summable fun δ : Diagram => (size δ : ℝ) ^ k * x ^ size δ) (j : ℕ) :
    ∑' δ : Diagram, (δ j : ℝ) * ((size δ : ℝ) * x ^ size δ) =
      x ^ (j + 1) * (1 - x ^ (j + 1))⁻¹ * ∑' δ : Diagram, (size δ : ℝ) * x ^ size δ +
        ((j : ℝ) + 1) * (x ^ (j + 1) * ((1 - x ^ (j + 1))⁻¹) ^ 2) *
          ∑' δ : Diagram, x ^ size δ := by
  have hy1 : x ^ (j + 1) < 1 := pow_lt_one₀ hx0 hx1 (Nat.succ_ne_zero j)
  have hP : Summable fun δ : Diagram => x ^ size δ := diagram_summable hx0 hx1
  have hE : Summable fun δ : Diagram => (δ j : ℝ) * x ^ size δ :=
    summable_of_le (hM 1) (abs_col_le hx0 j)
  have hG : Summable fun δ : Diagram => (δ j : ℝ) * ((size δ : ℝ) * x ^ size δ) :=
    summable_of_le (hM 2) (abs_size_col_le hx0 j)
  have hS : Summable fun δ : Diagram => (size δ : ℝ) * x ^ size δ :=
    (hM 1).congr fun δ => by rw [pow_one]
  have hshift : ∑' δ : Diagram, (((δ + Finsupp.single j 1 : Diagram) j : ℕ) : ℝ) *
      ((size (δ + Finsupp.single j 1) : ℝ) * x ^ size (δ + Finsupp.single j 1)) =
        ∑' δ : Diagram, (δ j : ℝ) * ((size δ : ℝ) * x ^ size δ) :=
    tsum_shift j (g := fun δ => (δ j : ℝ) * ((size δ : ℝ) * x ^ size δ)) fun δ h => by
      simp only [h, Nat.cast_zero, zero_mul]
  have hsum : HasSum (fun δ : Diagram => x ^ (j + 1) * ((δ j : ℝ) * ((size δ : ℝ) * x ^ size δ)) +
      x ^ (j + 1) * ((size δ : ℝ) * x ^ size δ) +
        x ^ (j + 1) * ((j : ℝ) + 1) * ((δ j : ℝ) * x ^ size δ) +
          x ^ (j + 1) * ((j : ℝ) + 1) * x ^ size δ)
      (x ^ (j + 1) * ∑' δ : Diagram, (δ j : ℝ) * ((size δ : ℝ) * x ^ size δ) +
        x ^ (j + 1) * ∑' δ : Diagram, (size δ : ℝ) * x ^ size δ +
          x ^ (j + 1) * ((j : ℝ) + 1) * ∑' δ : Diagram, (δ j : ℝ) * x ^ size δ +
            x ^ (j + 1) * ((j : ℝ) + 1) * ∑' δ : Diagram, x ^ size δ) :=
    (((hG.hasSum.mul_left _).add (hS.hasSum.mul_left _)).add (hE.hasSum.mul_left _)).add
      (hP.hasSum.mul_left _)
  have e1 : ∀ δ : Diagram, (((δ + Finsupp.single j 1 : Diagram) j : ℕ) : ℝ) *
      ((size (δ + Finsupp.single j 1) : ℝ) * x ^ size (δ + Finsupp.single j 1)) =
        x ^ (j + 1) * ((δ j : ℝ) * ((size δ : ℝ) * x ^ size δ)) +
          x ^ (j + 1) * ((size δ : ℝ) * x ^ size δ) +
            x ^ (j + 1) * ((j : ℝ) + 1) * ((δ j : ℝ) * x ^ size δ) +
              x ^ (j + 1) * ((j : ℝ) + 1) * x ^ size δ := by
    intro δ
    rw [shift_col, shift_size, pow_add]
    push_cast
    ring
  rw [tsum_congr e1, hsum.tsum_eq] at hshift
  exact solve_second hy1 (col_moment hx0 hx1 hM j) (k := (j : ℝ) + 1)
    (M := ∑' δ : Diagram, (size δ : ℝ) * x ^ size δ) (by linear_combination -hshift)

/-! ## Summing over the columns -/

/-- The family `(j + 1) δ_j h(δ)`, whose sum over `j` is `|δ| h(δ)`. -/
def colWeight (h : Diagram → ℝ) (p : Diagram × ℕ) : ℝ :=
  ((p.2 : ℝ) + 1) * ((p.1 p.2 : ℝ) * h p.1)

theorem colWeight_fiber (h : Diagram → ℝ) (δ : Diagram) :
    HasSum (fun j => colWeight h (δ, j)) ((size δ : ℝ) * h δ) := by
  have e : (size δ : ℝ) * h δ = ∑ j ∈ δ.support, colWeight h (δ, j) := by
    rw [size, Finsupp.sum, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [colWeight]
    push_cast
    ring
  rw [e]
  refine hasSum_sum_of_ne_finset_zero fun j hj => ?_
  rw [colWeight, Finsupp.notMem_support_iff.mp hj, Nat.cast_zero, zero_mul, mul_zero]

/-- Summing a weight against `|δ| = ∑_j (j + 1) δ_j` column by column. -/
theorem hasSum_cols {h : Diagram → ℝ} (h0 : ∀ δ, 0 ≤ h δ)
    (hs : Summable fun δ => (size δ : ℝ) * h δ) :
    HasSum (fun j : ℕ => ((j : ℝ) + 1) * ∑' δ : Diagram, (δ j : ℝ) * h δ)
      (∑' δ : Diagram, (size δ : ℝ) * h δ) := by
  have hf0 : 0 ≤ colWeight h := fun p =>
    mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (h0 _))
  have hsum : Summable (colWeight h) :=
    (summable_prod_of_nonneg hf0).mpr ⟨fun δ => (colWeight_fiber h δ).summable,
      hs.congr fun δ => ((colWeight_fiber h δ).tsum_eq).symm⟩
  have hA : HasSum (colWeight h) (∑' δ : Diagram, (size δ : ℝ) * h δ) := by
    rw [(hsum.hasSum.prod_fiberwise (colWeight_fiber h)).tsum_eq]
    exact hsum.hasSum
  have hB : HasSum (fun p : ℕ × Diagram => colWeight h p.swap)
      (∑' δ : Diagram, (size δ : ℝ) * h δ) :=
    (Equiv.prodComm ℕ Diagram).hasSum_iff.mpr hA
  refine (hB.prod_fiberwise fun j => (hsum.prod_symm.prod_factor j).hasSum).congr_fun
    fun j => ?_
  rw [← tsum_mul_left]
  rfl

/-! ## The variance of the number of boxes -/

/-- **The variance of the number of boxes.** With `P = ∑_δ x^{|δ|}` and `y_j = x^{j+1}`, the series
`∑_{j ≥ 0} (j + 1)² y_j (1 - y_j)⁻²` converges to `(P ∑_δ |δ|² x^{|δ|} - (∑_δ |δ| x^{|δ|})²) / P²`. -/
theorem size_variance (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hM : ∀ k : ℕ, Summable fun δ : Diagram => (size δ : ℝ) ^ k * x ^ size δ) :
    HasSum (fun j : ℕ => ((j : ℝ) + 1) ^ 2 * (x ^ (j + 1) * ((1 - x ^ (j + 1))⁻¹) ^ 2))
      (((∑' δ : Diagram, x ^ size δ) * (∑' δ : Diagram, (size δ : ℝ) ^ 2 * x ^ size δ) -
        (∑' δ : Diagram, (size δ : ℝ) * x ^ size δ) ^ 2) /
          (∑' δ : Diagram, x ^ size δ) ^ 2) := by
  have hP : Summable fun δ : Diagram => x ^ size δ := diagram_summable hx0 hx1
  have hPpos : 0 < ∑' δ : Diagram, x ^ size δ :=
    hP.tsum_pos (fun δ => pow_nonneg hx0 _) 0 (by rw [size_zero, pow_zero]; exact one_pos)
  have hPinv : (∑' δ : Diagram, x ^ size δ) * (∑' δ : Diagram, x ^ size δ)⁻¹ = 1 :=
    mul_inv_cancel₀ hPpos.ne'
  have hS : Summable fun δ : Diagram => (size δ : ℝ) * x ^ size δ :=
    (hM 1).congr fun δ => by rw [pow_one]
  have hS2 : Summable fun δ : Diagram => (size δ : ℝ) * ((size δ : ℝ) * x ^ size δ) :=
    (hM 2).congr fun δ => by ring
  have h1 := hasSum_cols (h := fun δ => x ^ size δ) (fun δ => pow_nonneg hx0 _) hS
  have h2 := hasSum_cols (h := fun δ => (size δ : ℝ) * x ^ size δ)
    (fun δ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 _)) hS2
  have e2 : ∑' δ : Diagram, (size δ : ℝ) * ((size δ : ℝ) * x ^ size δ) =
      ∑' δ : Diagram, (size δ : ℝ) ^ 2 * x ^ size δ := tsum_congr fun δ => by ring
  rw [e2] at h2
  simp only [col_moment hx0 hx1 hM, size_col_moment hx0 hx1 hM] at h1 h2
  -- the mean column counts give `∑_j (j + 1) y_j (1 - y_j)⁻¹ = M₁ / P`
  have hA : HasSum (fun j : ℕ => ((j : ℝ) + 1) * (x ^ (j + 1) * (1 - x ^ (j + 1))⁻¹))
      ((∑' δ : Diagram, (size δ : ℝ) * x ^ size δ) * (∑' δ : Diagram, x ^ size δ)⁻¹) := by
    refine (h1.mul_right (∑' δ : Diagram, x ^ size δ)⁻¹).congr_fun fun j => ?_
    linear_combination (-(((j : ℝ) + 1) * (x ^ (j + 1) * (1 - x ^ (j + 1))⁻¹))) * hPinv
  have hB := (h2.sub (hA.mul_left (∑' δ : Diagram, (size δ : ℝ) * x ^ size δ))).mul_right
    (∑' δ : Diagram, x ^ size δ)⁻¹
  have hval : ((∑' δ : Diagram, x ^ size δ) * (∑' δ : Diagram, (size δ : ℝ) ^ 2 * x ^ size δ) -
      (∑' δ : Diagram, (size δ : ℝ) * x ^ size δ) ^ 2) / (∑' δ : Diagram, x ^ size δ) ^ 2 =
        ((∑' δ : Diagram, (size δ : ℝ) ^ 2 * x ^ size δ) -
          (∑' δ : Diagram, (size δ : ℝ) * x ^ size δ) *
            ((∑' δ : Diagram, (size δ : ℝ) * x ^ size δ) * (∑' δ : Diagram, x ^ size δ)⁻¹)) *
          (∑' δ : Diagram, x ^ size δ)⁻¹ := by
    rw [div_eq_mul_inv, ← inv_pow]
    linear_combination ((∑' δ : Diagram, (size δ : ℝ) ^ 2 * x ^ size δ) *
      (∑' δ : Diagram, x ^ size δ)⁻¹) * hPinv
  rw [hval]
  refine hB.congr_fun fun j => ?_
  linear_combination (-(((j : ℝ) + 1) ^ 2 * (x ^ (j + 1) * ((1 - x ^ (j + 1))⁻¹) ^ 2))) * hPinv

end Moments

/-! ## Lambert's series -/

/-- The family `k² m x^{km}` over pairs of positive integers. -/
def lambertWeight (x : ℝ) (c : ℕ+ × ℕ+) : ℝ :=
  ((c.1 : ℕ) : ℝ) ^ 2 * ((c.2 : ℕ) : ℝ) * x ^ ((c.1 : ℕ) * (c.2 : ℕ))

theorem lambertWeight_nonneg {x : ℝ} (hx0 : 0 ≤ x) (c : ℕ+ × ℕ+) : 0 ≤ lambertWeight x c :=
  mul_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg hx0 _)

/-- Summing over `m`: `∑_m k² m x^{km} = k² x^k (1 - x^k)⁻²`. -/
theorem lambertWeight_fiber {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (k : ℕ+) :
    HasSum (fun m : ℕ+ => lambertWeight x (k, m))
      (((k : ℕ) : ℝ) ^ 2 * (x ^ (k : ℕ) * ((1 - x ^ (k : ℕ))⁻¹) ^ 2)) := by
  have hr0 : 0 ≤ x ^ (k : ℕ) := pow_nonneg hx0 _
  have hr1 : x ^ (k : ℕ) < 1 := pow_lt_one₀ hx0 hx1 k.ne_zero
  have hr : ‖x ^ (k : ℕ)‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have h := hasSum_coe_mul_geometric_of_norm_lt_one hr
  have h' : HasSum (fun m : ℕ+ => ((m : ℕ) : ℝ) * (x ^ (k : ℕ)) ^ (m : ℕ))
      (x ^ (k : ℕ) / (1 - x ^ (k : ℕ)) ^ 2) := by
    have h0 : HasSum (fun n : ℕ => (n : ℝ) * (x ^ (k : ℕ)) ^ n)
        (x ^ (k : ℕ) / (1 - x ^ (k : ℕ)) ^ 2 + ((0 : ℕ) : ℝ) * (x ^ (k : ℕ)) ^ 0) := by
      rw [Nat.cast_zero, zero_mul, add_zero]
      exact h
    exact (hasSum_pnat_iff (f := fun n : ℕ => (n : ℝ) * (x ^ (k : ℕ)) ^ n)).mpr h0
  rw [show ((k : ℕ) : ℝ) ^ 2 * (x ^ (k : ℕ) * ((1 - x ^ (k : ℕ))⁻¹) ^ 2) =
    ((k : ℕ) : ℝ) ^ 2 * (x ^ (k : ℕ) / (1 - x ^ (k : ℕ)) ^ 2) by rw [div_eq_mul_inv, inv_pow]]
  refine (h'.mul_left (((k : ℕ) : ℝ) ^ 2)).congr_fun fun m => ?_
  dsimp only [lambertWeight]
  rw [pow_mul]
  ring

theorem lambert_fiber_summable {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable fun k : ℕ+ => ((k : ℕ) : ℝ) ^ 2 * (x ^ (k : ℕ) * ((1 - x ^ (k : ℕ))⁻¹) ^ 2) := by
  have hx : ‖x‖ < 1 := by rwa [Real.norm_of_nonneg hx0]
  have hg := ((summable_pow_mul_geometric_of_norm_lt_one 2 hx).comp_injective
    PNat.coe_injective).mul_right (((1 - x)⁻¹) ^ 2)
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (sq_nonneg _) (mul_nonneg (pow_nonneg hx0 _) (sq_nonneg _)))
    (fun k => ?_) hg
  · have hk : x ^ (k : ℕ) ≤ x := pow_le_of_le_one hx0 hx1.le k.ne_zero
    have hc : (1 - x ^ (k : ℕ))⁻¹ ≤ (1 - x)⁻¹ := inv_anti₀ (by linarith) (by linarith)
    have hc0 : 0 ≤ (1 - x ^ (k : ℕ))⁻¹ :=
      inv_nonneg.mpr (sub_nonneg.mpr (pow_le_one₀ hx0 hx1.le))
    have hc2 : ((1 - x ^ (k : ℕ))⁻¹) ^ 2 ≤ ((1 - x)⁻¹) ^ 2 := pow_le_pow_left₀ hc0 hc 2
    have ha : 0 ≤ ((k : ℕ) : ℝ) ^ 2 * x ^ (k : ℕ) := mul_nonneg (sq_nonneg _) (pow_nonneg hx0 _)
    show ((k : ℕ) : ℝ) ^ 2 * (x ^ (k : ℕ) * ((1 - x ^ (k : ℕ))⁻¹) ^ 2) ≤
      ((k : ℕ) : ℝ) ^ 2 * x ^ (k : ℕ) * ((1 - x)⁻¹) ^ 2
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hc2 ha

/-- Summing over the divisor pairs of `n`: `∑_{km = n} k² m xⁿ = n σ(n) xⁿ`. -/
theorem lambertWeight_divisors (x : ℝ) (n : ℕ+) :
    HasSum (fun y : Nat.divisorsAntidiagonal (n : ℕ) =>
        lambertWeight x (sigmaAntidiagonalEquivProd ⟨n, y⟩))
      (((n : ℕ) : ℝ) * (ArithmeticFunction.sigma 1 (n : ℕ) : ℝ) * x ^ (n : ℕ)) := by
  have hsum : ∑ y : Nat.divisorsAntidiagonal (n : ℕ),
      lambertWeight x (sigmaAntidiagonalEquivProd ⟨n, y⟩) =
        ((n : ℕ) : ℝ) * (ArithmeticFunction.sigma 1 (n : ℕ) : ℝ) * x ^ (n : ℕ) := by
    have e1 : ∀ y : Nat.divisorsAntidiagonal (n : ℕ),
        lambertWeight x (sigmaAntidiagonalEquivProd ⟨n, y⟩) =
          (y.1.1 : ℝ) ^ 2 * (y.1.2 : ℝ) * x ^ (y.1.1 * y.1.2) :=
      fun _ => rfl
    rw [Finset.sum_congr rfl fun y _ => e1 y, Finset.sum_coe_sort (Nat.divisorsAntidiagonal (n : ℕ))
      (fun y : ℕ × ℕ => (y.1 : ℝ) ^ 2 * (y.2 : ℝ) * x ^ (y.1 * y.2))]
    have e2 : ∀ y ∈ Nat.divisorsAntidiagonal (n : ℕ),
        (y.1 : ℝ) ^ 2 * (y.2 : ℝ) * x ^ (y.1 * y.2) =
          ((n : ℕ) : ℝ) * x ^ (n : ℕ) * (y.1 : ℝ) := by
      intro y hy
      obtain ⟨h1, _⟩ := Nat.mem_divisorsAntidiagonal.mp hy
      have hn : ((n : ℕ) : ℝ) = (y.1 : ℝ) * y.2 := by exact_mod_cast h1.symm
      rw [h1, hn]
      ring
    have e3 : ∑ y ∈ Nat.divisorsAntidiagonal (n : ℕ), (y.1 : ℝ) =
        (ArithmeticFunction.sigma 1 (n : ℕ) : ℝ) := by
      rw [Nat.sum_divisorsAntidiagonal (fun a _ => (a : ℝ)), ArithmeticFunction.sigma_one_apply,
        Nat.cast_sum]
    rw [Finset.sum_congr rfl e2, ← Finset.mul_sum, e3]
    ring
  rw [← hsum]
  exact hasSum_fintype _

/-- **Lambert's series.** `∑_{j ≥ 0} (j + 1)² y_j (1 - y_j)⁻² = ∑_{n ≥ 1} n σ(n) xⁿ` with
`y_j = x^{j+1}`, where `σ(n)` is the sum of the divisors of `n`. -/
theorem hasSum_lambert_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun j : ℕ => ((j : ℝ) + 1) ^ 2 * (x ^ (j + 1) * ((1 - x ^ (j + 1))⁻¹) ^ 2))
      (∑' n : ℕ+, ((n : ℕ) : ℝ) * (ArithmeticFunction.sigma 1 (n : ℕ) : ℝ) * x ^ (n : ℕ)) := by
  have hsum : Summable (lambertWeight x) :=
    (summable_prod_of_nonneg (lambertWeight_nonneg hx0)).mpr
      ⟨fun k => (lambertWeight_fiber hx0 hx1 k).summable,
        (lambert_fiber_summable hx0 hx1).congr fun k =>
          ((lambertWeight_fiber hx0 hx1 k).tsum_eq).symm⟩
  have h1 : HasSum (fun k : ℕ+ => ((k : ℕ) : ℝ) ^ 2 * (x ^ (k : ℕ) * ((1 - x ^ (k : ℕ))⁻¹) ^ 2))
      (∑' c, lambertWeight x c) :=
    hsum.hasSum.prod_fiberwise (lambertWeight_fiber hx0 hx1)
  have h2 : HasSum
      (fun n : ℕ+ => ((n : ℕ) : ℝ) * (ArithmeticFunction.sigma 1 (n : ℕ) : ℝ) * x ^ (n : ℕ))
      (∑' c, lambertWeight x c) :=
    HasSum.sigma ((sigmaAntidiagonalEquivProd.hasSum_iff).mpr hsum.hasSum)
      (lambertWeight_divisors x)
  rw [h2.tsum_eq]
  have h3 := (hasSum_pnat_iff_hasSum_succ
    (f := fun k : ℕ => (k : ℝ) ^ 2 * (x ^ k * ((1 - x ^ k)⁻¹) ^ 2))).mp h1
  refine h3.congr_fun fun j => ?_
  show ((j : ℝ) + 1) ^ 2 * (x ^ (j + 1) * ((1 - x ^ (j + 1))⁻¹) ^ 2) =
    ((j + 1 : ℕ) : ℝ) ^ 2 * (x ^ (j + 1) * ((1 - x ^ (j + 1))⁻¹) ^ 2)
  rw [Nat.cast_add_one]

/-! ## The mean content -/

/-- **The content averages to zero**: transposing keeps the size and reverses the content. -/
theorem content_moment_zero (x : ℝ) :
    ∑' δ : Diagram, (content δ : ℝ) * x ^ size δ = 0 := by
  have h := transposeEquiv.tsum_eq fun δ => (content δ : ℝ) * x ^ size δ
  have h2 : ∑' δ, (fun δ => (content δ : ℝ) * x ^ size δ) (transposeEquiv δ) =
      -∑' δ : Diagram, (content δ : ℝ) * x ^ size δ := by
    rw [← tsum_neg]
    refine tsum_congr fun δ => ?_
    show (content (transpose δ) : ℝ) * x ^ size (transpose δ) = -((content δ : ℝ) * x ^ size δ)
    rw [content_transpose, size_transpose]
    push_cast
    ring
  linarith

end
end Theory.EuclideanWord.Strings
end

/- math/EuclideanWordTorusSecond.lean -/
section
/-!
# The `1/N²` coefficient of the SU(N) torus partition function in closed form

`EuclideanWordTorusCorrection` proves that `N² (torusZSU N t - φ(t/2)⁻²) → torusCorrection t`, a sum
over pairs of Young diagrams `(λ, μ)` with `q = e^{-t/2}`:

  `torusCorrection t = ∑_{λ,μ} q^{|λ|+|μ|} (t² (c(λ)+c(μ))²/2 + t (|λ|-|μ|)²/2)`.

This file sums the pairs. With `P = ∑_λ q^{|λ|} = φ(t/2)⁻¹` (Euler's product):

* `∑_{λ,μ} q^{|λ|+|μ|} (c(λ)+c(μ))² = 2 P ∑_λ c(λ)² q^{|λ|}` (`pair_content_sum`): the cross term
  is `2 (∑_λ c(λ) q^{|λ|})² = 0`, since transposing reverses the content;
* `∑_{λ,μ} q^{|λ|+|μ|} (|λ|-|μ|)² = 2 P² ∑_{n ≥ 1} n σ(n) qⁿ` (`pair_size_sum`), where `σ(n)` is
  the sum of the divisors of `n`. The series `∑ n σ(n) qⁿ` is the variance of the number of boxes
  of a diagram drawn with probability `q^{|λ|}/P`. It is computed column by column in
  `EuclideanWordTorusMoments` and summed by Lambert's series;

hence (`torusCorrection_closed`)

  `torusCorrection t = t² φ(t/2)⁻¹ ∑_λ c(λ)² q^{|λ|} + t φ(t/2)⁻² ∑_{n ≥ 1} n σ(n) qⁿ`.

The content sum `∑_λ c(λ)² q^{|λ|}` is left as it stands: no closed form for it is proved here.
-/
namespace Theory.EuclideanWord.Strings
noncomputable section
set_option autoImplicit false

open Finset

/-- A sum over pairs of a product of absolutely summable families is the product of the sums. -/
theorem hasSum_mul_pair {f g : Diagram → ℝ} (hf : Summable fun δ => ‖f δ‖)
    (hg : Summable fun δ => ‖g δ‖) :
    HasSum (fun d : Diagram × Diagram => f d.1 * g d.2) ((∑' δ, f δ) * ∑' δ, g δ) := by
  rw [tsum_mul_tsum_of_summable_norm hf hg]
  exact (summable_mul_of_summable_norm hf hg).hasSum

section Pairs

variable {x : ℝ}

/-- The sum over pairs of diagrams of `x^{|λ|+|μ|} (a (c(λ)+c(μ))²/2 + b (|λ|-|μ|)²/2)`. -/
theorem pair_correction_sum (a b : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hM : ∀ k : ℕ, Summable fun δ : Diagram => (size δ : ℝ) ^ k * x ^ size δ) :
    ∑' d : Diagram × Diagram, x ^ (size d.1 + size d.2) *
        (a * ((content d.1 + content d.2 : ℤ) : ℝ) ^ 2 / 2 +
          b * ((size d.1 : ℝ) - size d.2) ^ 2 / 2) =
      a * (∑' δ : Diagram, x ^ size δ) * (∑' δ : Diagram, (content δ : ℝ) ^ 2 * x ^ size δ) +
        b * (∑' δ : Diagram, x ^ size δ) ^ 2 *
          ∑' n : ℕ+, ((n : ℕ) : ℝ) * (ArithmeticFunction.sigma 1 (n : ℕ) : ℝ) * x ^ (n : ℕ) := by
  have hw0 : ∀ δ : Diagram, 0 ≤ x ^ size δ := fun δ => pow_nonneg hx0 _
  have hc : ∀ δ : Diagram, |(content δ : ℝ)| ≤ (size δ : ℝ) ^ 2 := fun δ => by
    exact_mod_cast abs_content_le δ
  have nw : Summable fun δ : Diagram => ‖x ^ size δ‖ :=
    summable_norm_of_le (hM 0) fun δ => le_of_eq (by rw [pow_zero, one_mul, abs_of_nonneg (hw0 δ)])
  have ns : Summable fun δ : Diagram => ‖(size δ : ℝ) * x ^ size δ‖ :=
    summable_norm_of_le (hM 1) fun δ => le_of_eq (by
      rw [pow_one, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (hw0 δ))])
  have ns2 : Summable fun δ : Diagram => ‖(size δ : ℝ) ^ 2 * x ^ size δ‖ :=
    summable_norm_of_le (hM 2) fun δ => le_of_eq (abs_of_nonneg (mul_nonneg (sq_nonneg _) (hw0 δ)))
  have nc : Summable fun δ : Diagram => ‖(content δ : ℝ) * x ^ size δ‖ :=
    summable_norm_of_le (hM 2) fun δ => by
      rw [abs_mul, abs_of_nonneg (hw0 δ)]
      exact mul_le_mul_of_nonneg_right (hc δ) (hw0 δ)
  have nc2 : Summable fun δ : Diagram => ‖(content δ : ℝ) ^ 2 * x ^ size δ‖ :=
    summable_norm_of_le (hM 4) fun δ => by
      rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (hw0 δ))]
      have h1 : (content δ : ℝ) ^ 2 ≤ (size δ : ℝ) ^ 4 := by
        have h2 : (content δ : ℝ) ^ 2 = |(content δ : ℝ)| ^ 2 := (sq_abs _).symm
        rw [h2, show (size δ : ℝ) ^ 4 = ((size δ : ℝ) ^ 2) ^ 2 by ring]
        exact pow_le_pow_left₀ (abs_nonneg _) (hc δ) 2
      exact mul_le_mul_of_nonneg_right h1 (hw0 δ)
  have k1 := hasSum_mul_pair nc2 nw
  have k2 := hasSum_mul_pair nc nc
  have k3 := hasSum_mul_pair nw nc2
  have k4 := hasSum_mul_pair ns2 nw
  have k5 := hasSum_mul_pair ns ns
  have k6 := hasSum_mul_pair nw ns2
  have total : HasSum (fun d : Diagram × Diagram => x ^ (size d.1 + size d.2) *
      (a * ((content d.1 + content d.2 : ℤ) : ℝ) ^ 2 / 2 +
        b * ((size d.1 : ℝ) - size d.2) ^ 2 / 2))
      (a / 2 * ((∑' δ : Diagram, (content δ : ℝ) ^ 2 * x ^ size δ) *
          (∑' δ : Diagram, x ^ size δ) +
        2 * ((∑' δ : Diagram, (content δ : ℝ) * x ^ size δ) *
          (∑' δ : Diagram, (content δ : ℝ) * x ^ size δ)) +
        (∑' δ : Diagram, x ^ size δ) * (∑' δ : Diagram, (content δ : ℝ) ^ 2 * x ^ size δ)) +
      b / 2 * ((∑' δ : Diagram, (size δ : ℝ) ^ 2 * x ^ size δ) * (∑' δ : Diagram, x ^ size δ) -
        2 * ((∑' δ : Diagram, (size δ : ℝ) * x ^ size δ) *
          (∑' δ : Diagram, (size δ : ℝ) * x ^ size δ)) +
        (∑' δ : Diagram, x ^ size δ) * (∑' δ : Diagram, (size δ : ℝ) ^ 2 * x ^ size δ))) := by
    refine ((((k1.add (k2.mul_left 2)).add k3).mul_left (a / 2)).add
      (((k4.sub (k5.mul_left 2)).add k6).mul_left (b / 2))).congr_fun fun d => ?_
    rw [pow_add]
    push_cast
    ring
  have hP : Summable fun δ : Diagram => x ^ size δ := diagram_summable hx0 hx1
  have hPpos : 0 < ∑' δ : Diagram, x ^ size δ :=
    hP.tsum_pos hw0 0 (by rw [size_zero, pow_zero]; exact one_pos)
  have hP2 : (∑' δ : Diagram, x ^ size δ) ^ 2 * ((∑' δ : Diagram, x ^ size δ) ^ 2)⁻¹ = 1 :=
    mul_inv_cancel₀ (pow_ne_zero 2 hPpos.ne')
  have hvar := (size_variance hx0 hx1 hM).unique (hasSum_lambert_sq hx0 hx1)
  have hvar' : (∑' δ : Diagram, x ^ size δ) * (∑' δ : Diagram, (size δ : ℝ) ^ 2 * x ^ size δ) -
      (∑' δ : Diagram, (size δ : ℝ) * x ^ size δ) ^ 2 = (∑' δ : Diagram, x ^ size δ) ^ 2 *
        ∑' n : ℕ+, ((n : ℕ) : ℝ) * (ArithmeticFunction.sigma 1 (n : ℕ) : ℝ) * x ^ (n : ℕ) := by
    rw [← hvar]
    linear_combination (-((∑' δ : Diagram, x ^ size δ) *
      (∑' δ : Diagram, (size δ : ℝ) ^ 2 * x ^ size δ) -
        (∑' δ : Diagram, (size δ : ℝ) * x ^ size δ) ^ 2)) * hP2
  rw [total.tsum_eq, content_moment_zero x]
  linear_combination b * hvar'

/-- **The content term.** `∑_{λ,μ} x^{|λ|+|μ|} (c(λ)+c(μ))² = 2 P ∑_λ c(λ)² x^{|λ|}`. -/
theorem pair_content_sum (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hM : ∀ k : ℕ, Summable fun δ : Diagram => (size δ : ℝ) ^ k * x ^ size δ) :
    ∑' d : Diagram × Diagram, x ^ (size d.1 + size d.2) *
        ((content d.1 + content d.2 : ℤ) : ℝ) ^ 2 =
      2 * (∑' δ : Diagram, x ^ size δ) * ∑' δ : Diagram, (content δ : ℝ) ^ 2 * x ^ size δ := by
  calc ∑' d : Diagram × Diagram, x ^ (size d.1 + size d.2) *
        ((content d.1 + content d.2 : ℤ) : ℝ) ^ 2
      = ∑' d : Diagram × Diagram, x ^ (size d.1 + size d.2) *
          (2 * ((content d.1 + content d.2 : ℤ) : ℝ) ^ 2 / 2 +
            0 * ((size d.1 : ℝ) - size d.2) ^ 2 / 2) := tsum_congr fun d => by ring
    _ = 2 * (∑' δ : Diagram, x ^ size δ) * (∑' δ : Diagram, (content δ : ℝ) ^ 2 * x ^ size δ) +
          0 * (∑' δ : Diagram, x ^ size δ) ^ 2 *
            ∑' n : ℕ+, ((n : ℕ) : ℝ) * (ArithmeticFunction.sigma 1 (n : ℕ) : ℝ) * x ^ (n : ℕ) :=
        pair_correction_sum 2 0 hx0 hx1 hM
    _ = 2 * (∑' δ : Diagram, x ^ size δ) * ∑' δ : Diagram, (content δ : ℝ) ^ 2 * x ^ size δ := by
        ring

/-- **The size term.** `∑_{λ,μ} x^{|λ|+|μ|} (|λ|-|μ|)² = 2 P² ∑_{n ≥ 1} n σ(n) xⁿ`. -/
theorem pair_size_sum (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hM : ∀ k : ℕ, Summable fun δ : Diagram => (size δ : ℝ) ^ k * x ^ size δ) :
    ∑' d : Diagram × Diagram, x ^ (size d.1 + size d.2) * ((size d.1 : ℝ) - size d.2) ^ 2 =
      2 * (∑' δ : Diagram, x ^ size δ) ^ 2 *
        ∑' n : ℕ+, ((n : ℕ) : ℝ) * (ArithmeticFunction.sigma 1 (n : ℕ) : ℝ) * x ^ (n : ℕ) := by
  calc ∑' d : Diagram × Diagram, x ^ (size d.1 + size d.2) * ((size d.1 : ℝ) - size d.2) ^ 2
      = ∑' d : Diagram × Diagram, x ^ (size d.1 + size d.2) *
          (0 * ((content d.1 + content d.2 : ℤ) : ℝ) ^ 2 / 2 +
            2 * ((size d.1 : ℝ) - size d.2) ^ 2 / 2) := tsum_congr fun d => by ring
    _ = 0 * (∑' δ : Diagram, x ^ size δ) * (∑' δ : Diagram, (content δ : ℝ) ^ 2 * x ^ size δ) +
          2 * (∑' δ : Diagram, x ^ size δ) ^ 2 *
            ∑' n : ℕ+, ((n : ℕ) : ℝ) * (ArithmeticFunction.sigma 1 (n : ℕ) : ℝ) * x ^ (n : ℕ) :=
        pair_correction_sum 0 2 hx0 hx1 hM
    _ = 2 * (∑' δ : Diagram, x ^ size δ) ^ 2 *
          ∑' n : ℕ+, ((n : ℕ) : ℝ) * (ArithmeticFunction.sigma 1 (n : ℕ) : ℝ) * x ^ (n : ℕ) := by
        ring

end Pairs

/-- **The `1/N²` coefficient in closed form.** For `t > 0`, with `q = e^{-t/2}` and Euler's
`P = φ(t/2)⁻¹ = ∑_λ q^{|λ|}`,
`torusCorrection t = t² P ∑_λ c(λ)² q^{|λ|} + t P² ∑_{n ≥ 1} n σ(n) qⁿ`. -/
theorem torusCorrection_closed {t : ℝ} (ht : 0 < t) :
    torusCorrection t = t ^ 2 * (ThermalCircle.euler (t / 2))⁻¹ *
        (∑' δ : Diagram, (content δ : ℝ) ^ 2 * Real.exp (-(t / 2)) ^ size δ) +
      t * (ThermalCircle.euler (t / 2))⁻¹ ^ 2 *
        ∑' n : ℕ+, ((n : ℕ) : ℝ) * (ArithmeticFunction.sigma 1 (n : ℕ) : ℝ) *
          Real.exp (-(t / 2)) ^ (n : ℕ) := by
  have hx0 : 0 ≤ Real.exp (-(t / 2)) := (Real.exp_pos _).le
  have hx1 : Real.exp (-(t / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  rw [torusCorrection, pair_correction_sum (t ^ 2) t hx0 hx1 (moment_summable (half_pos ht)),
    diagrams_euler (half_pos ht)]

end
end Theory.EuclideanWord.Strings
end

/- Named claims in the paper. -/
#check Theory.EuclideanWord.Strings.summandSU_exact
#check Theory.EuclideanWord.Strings.content_transpose
#check Theory.EuclideanWord.Strings.torusZSU_first_order
#check Theory.EuclideanWord.Strings.torusZSU_second_order
#check Theory.EuclideanWord.Strings.torusCorrection_pos
#check Theory.EuclideanWord.Strings.torusCorrection_closed

#print axioms Theory.EuclideanWord.Strings.summandSU_exact
#print axioms Theory.EuclideanWord.Strings.content_transpose
#print axioms Theory.EuclideanWord.Strings.torusZSU_first_order
#print axioms Theory.EuclideanWord.Strings.torusZSU_second_order
#print axioms Theory.EuclideanWord.Strings.torusCorrection_pos
#print axioms Theory.EuclideanWord.Strings.torusCorrection_closed
