import Solution.Defs
import Solution.Theta

/-!
# The generating function of `σmex₂ᵒ`

`genfun_sigma : G · F² = A(X²)`, where `G = ∑ σmex₂ᵒ(n) Xⁿ`, `F = (q;q)_∞` (Mathlib's
`pentagonalSeries`) and `A = ∑_{j≥0} c_j X^{T_j}`. Equivalently (Lin–Liu)
`G = (q;q)_∞⁻² ∑_{m≥0} (2m+1)(q^{2m(2m+1)} - q^{(2m+1)(2m+2)})`.
-/

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace Solution

noncomputable section

/-- `(q;q)_∞`, by Euler's pentagonal number theorem (`PowerSeries.WithPiTopology.tprod_one_sub_X_pow`). -/
abbrev F : ℤ⟦X⟧ := pentagonalSeries ℤ

/-- The partition generating function. -/
def Pser : ℤ⟦X⟧ := PowerSeries.mk fun n => (Fintype.card (Nat.Partition n) : ℤ)

/-- The generating function of `σmex₂ᵒ`. -/
def Gser : ℤ⟦X⟧ := PowerSeries.mk fun n => (sigmaMexTwoOdd n : ℤ)

/-! ## `P · F = 1` -/

theorem geom_factor (k : ℕ) (hk : 0 < k) :
    (1 + ∑' j : ℕ, (1 : ℤ) • (X : ℤ⟦X⟧) ^ (k * (j + 1))) * (1 - X ^ k) = 1 := by
  simp only [one_smul]
  have he : ∀ j, j ≤ k * (j + 1) := fun j => by nlinarith
  have hs : HasSum (fun j : ℕ => (X : ℤ⟦X⟧) ^ (k * (j + 1)))
      (ser (fun j => k * (j + 1)) fun _ => 1) := by
    have := hasSum_ser (fun j => k * (j + 1)) he (fun _ => 1)
    simpa only [X_pow_eq] using this
  rw [hs.tsum_eq]
  set G := ser (fun j => k * (j + 1)) fun _ => 1
  have hshift : HasSum (fun j : ℕ => (X : ℤ⟦X⟧) ^ (k * (j + 1 + 1))) (G - X ^ k) := by
    have h1 := (hasSum_nat_add_iff' (f := fun j : ℕ => (X : ℤ⟦X⟧) ^ (k * (j + 1))) 1).mpr hs
    simpa using h1
  have hmul : HasSum (fun j : ℕ => (X : ℤ⟦X⟧) ^ (k * (j + 1 + 1))) (X ^ k * G) := by
    have := hs.mul_left (X ^ k)
    have e : (fun j : ℕ => (X : ℤ⟦X⟧) ^ k * X ^ (k * (j + 1))) =
        fun j : ℕ => (X : ℤ⟦X⟧) ^ (k * (j + 1 + 1)) := by
      funext j; rw [← pow_add]; ring_nf
    rw [e] at this
    exact this
  have : G - X ^ k = X ^ k * G := hshift.unique hmul
  linear_combination this

theorem Pser_mul_F : Pser * F = 1 := by
  have h1 := Nat.Partition.hasProd_genFun (R := ℤ) (fun _ _ => 1)
  have h2 := WithPiTopology.hasProd_one_sub_X_pow ℤ
  have h3 := h1.mul h2
  have hG : Nat.Partition.genFun (R := ℤ) (fun _ _ => 1) = Pser := by
    ext n
    simp [Nat.Partition.coeff_genFun, Pser]
  rw [hG] at h3
  have h4 : HasProd (fun _ : ℕ => (1 : ℤ⟦X⟧)) (Pser * F) := by
    convert h3 using 1 <;> first
      | rfl
      | (funext i; exact (geom_factor (i + 1) (Nat.succ_pos i)).symm)
  exact h4.unique hasProd_one

/-! ## Counting partitions that contain `1, …, j` -/

theorem le_mex_iff {n : ℕ} (p : Nat.Partition n) (m : ℕ) :
    m ≤ mex p ↔ ∀ i, 0 < i → i < m → i ∈ p.parts := by
  unfold mex
  rw [Nat.le_find_iff]
  constructor
  · intro h i hi him
    by_contra hc
    exact h i him ⟨hi, hc⟩
  · rintro h i him ⟨hi, hc⟩
    exact hc (h i hi him)

theorem one_le_mex {n : ℕ} (p : Nat.Partition n) : 1 ≤ mex p := by
  unfold mex
  exact (Nat.find_spec (exists_missing p)).1

theorem mex_le {n : ℕ} (p : Nat.Partition n) : mex p ≤ n + 1 := by
  unfold mex
  apply Nat.find_min'
  refine ⟨Nat.succ_pos n, fun h => ?_⟩
  have := Nat.Partition.le_of_mem_parts h
  omega

/-- The multiset `{1, …, j}`. -/
def Sj (j : ℕ) : Multiset ℕ := (Multiset.range j).map (· + 1)

theorem Sj_nodup (j : ℕ) : (Sj j).Nodup :=
  (Multiset.nodup_range j).map (fun _ _ h => Nat.succ_injective h)

theorem mem_Sj {j x : ℕ} : x ∈ Sj j ↔ 0 < x ∧ x < j + 1 := by
  simp only [Sj, Multiset.mem_map, Multiset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · intro h; exact ⟨x - 1, by omega, by omega⟩

theorem sum_Sj (j : ℕ) : (Sj j).sum = tri j := by
  induction j with
  | zero => simp [Sj, tri]
  | succ j ih =>
    rw [tri_succ, ← ih]
    simp [Sj, Multiset.range_succ]
    ring

theorem Sj_pos {j x : ℕ} (h : x ∈ Sj j) : 0 < x := (mem_Sj.mp h).1

theorem le_mex_iff_Sj {n : ℕ} (p : Nat.Partition n) (j : ℕ) :
    j + 1 ≤ mex p ↔ Sj j ≤ p.parts := by
  rw [le_mex_iff, Multiset.le_iff_subset (Sj_nodup j)]
  constructor
  · intro h x hx
    obtain ⟨h1, h2⟩ := mem_Sj.mp hx
    exact h x h1 h2
  · intro h i hi him
    exact h (mem_Sj.mpr ⟨hi, him⟩)

/-- Number of partitions of `a` with `mex ≥ j + 1`. -/
def cnt (a j : ℕ) : ℕ := (Finset.univ.filter fun p : Nat.Partition a => j + 1 ≤ mex p).card

/-- Removing one copy of each of `1, …, j`. -/
def removeEquiv (a j : ℕ) (h : tri j ≤ a) :
    {p : Nat.Partition a // Sj j ≤ p.parts} ≃ Nat.Partition (a - tri j) where
  toFun p :=
    { parts := p.1.parts - Sj j
      parts_pos := fun hi => p.1.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hi)
      parts_sum := by
        have h1 := add_tsub_cancel_of_le p.2
        have h2 := congrArg Multiset.sum h1
        rw [Multiset.sum_add, p.1.parts_sum, sum_Sj] at h2
        omega }
  invFun q :=
    ⟨{ parts := q.parts + Sj j
       parts_pos := fun hi => by
         rcases Multiset.mem_add.mp hi with hi | hi
         · exact q.parts_pos hi
         · exact Sj_pos hi
       parts_sum := by rw [Multiset.sum_add, q.parts_sum, sum_Sj]; omega },
      Multiset.le_add_left _ _⟩
  left_inv p := by
    apply Subtype.ext
    apply Nat.Partition.ext
    exact tsub_add_cancel_of_le p.2
  right_inv q := by
    apply Nat.Partition.ext
    exact add_tsub_cancel_right _ _

theorem cnt_eq (a j : ℕ) :
    (cnt a j : ℤ) = if tri j ≤ a then (Fintype.card (Nat.Partition (a - tri j)) : ℤ) else 0 := by
  unfold cnt
  have hc : (Finset.univ.filter fun p : Nat.Partition a => j + 1 ≤ mex p) =
      Finset.univ.filter fun p : Nat.Partition a => Sj j ≤ p.parts :=
    Finset.filter_congr fun p _ => le_mex_iff_Sj p j
  rw [hc, ← Fintype.card_subtype]
  split_ifs with h
  · rw [Fintype.card_congr (removeEquiv a j h)]
  · rw [Fintype.card_eq_zero_iff.mpr]
    · simp
    constructor
    rintro ⟨p, hp⟩
    have h1 := add_tsub_cancel_of_le hp
    have h2 := congrArg Multiset.sum h1
    rw [Multiset.sum_add, p.parts_sum, sum_Sj] at h2
    omega

theorem cnt_eq_coeff (a j : ℕ) : (cnt a j : ℤ) = coeff a (X ^ tri j * Pser) := by
  rw [cnt_eq, coeff_X_pow_mul']
  split_ifs <;> simp [Pser]

/-! ## The sum over bipartitions -/

theorem sum_range_cA (v : ℕ) : ∑ j ∈ Finset.range v, cA j = if v % 2 = 1 then (v : ℤ) else 0 := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [Finset.sum_range_succ, ih]
    unfold cA
    rcases Nat.mod_two_eq_zero_or_one v with h | h
    · rw [if_neg (by omega), if_pos h, if_pos (by omega)]; push_cast; ring
    · rw [if_pos h, if_neg (by omega), if_neg (by omega)]; ring

theorem odd_part_eq (v N : ℕ) (hv : v ≤ N) :
    (if v % 2 = 1 then (v : ℤ) else 0) =
      ∑ j ∈ Finset.range N, cA j * (if j + 1 ≤ v then 1 else 0) := by
  have : ∑ j ∈ Finset.range N, cA j * (if j + 1 ≤ v then 1 else 0) =
      ∑ j ∈ Finset.range v, cA j := by
    rw [← Finset.sum_range_add_sum_Ico _ hv]
    rw [Finset.sum_eq_zero (s := Finset.Ico v N) (fun j hj => by
      simp only [Finset.mem_Ico] at hj; rw [if_neg (by omega), mul_zero])]
    rw [add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range] at hj
    rw [if_pos (by omega), mul_one]
  rw [this, sum_range_cA]

/-- Indicator of `mex p ≥ j + 1`. -/
def ind {a : ℕ} (p : Nat.Partition a) (j : ℕ) : ℤ := if j + 1 ≤ mex p then 1 else 0

theorem sum_ind (a j : ℕ) : ∑ p : Nat.Partition a, ind p j = (cnt a j : ℤ) := by
  unfold ind cnt
  rw [Finset.sum_boole]

theorem sigma_eq (n : ℕ) :
    (sigmaMexTwoOdd n : ℤ) =
      ∑ j ∈ Finset.range (n + 1), cA j *
        ∑ a ∈ Finset.range (n + 1), (cnt a j : ℤ) * (cnt (n - a) j : ℤ) := by
  unfold sigmaMexTwoOdd
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
  have step : ∀ a ∈ Finset.range (n + 1), ∀ p : Nat.Partition a, ∀ r : Nat.Partition (n - a),
      (if mexTwo p r % 2 = 1 then (mexTwo p r : ℤ) else 0) =
        ∑ j ∈ Finset.range (n + 1), cA j * (ind p j * ind r j) := by
    intro a ha p r
    have ha' : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hv : mexTwo p r ≤ n + 1 := (min_le_left _ _).trans ((mex_le p).trans (by omega))
    rw [odd_part_eq _ _ hv]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    unfold mexTwo ind
    simp only [le_min_iff]
    split_ifs <;> simp_all
  rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun p _ =>
    Finset.sum_congr rfl fun r _ => step a ha p r]
  have inner : ∀ a, (∑ p : Nat.Partition a, ∑ r : Nat.Partition (n - a),
      ∑ j ∈ Finset.range (n + 1), cA j * (ind p j * ind r j)) =
      ∑ j ∈ Finset.range (n + 1), cA j * ((cnt a j : ℤ) * (cnt (n - a) j : ℤ)) := by
    intro a
    simp_rw [← sum_ind, Finset.sum_mul_sum, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun a _ => inner a, Finset.sum_comm]
  simp_rw [Finset.mul_sum]

/-- Coefficients of `ser e g * S`. -/
theorem coeff_ser_mul (e : ℕ → ℕ) (he : ∀ j, j ≤ e j) (g : ℕ → ℤ) (S : ℤ⟦X⟧) (n : ℕ) :
    coeff n (ser e g * S) =
      ∑ j ∈ Finset.range (n + 1), g j * (if e j ≤ n then coeff (n - e j) S else 0) := by
  have h := ((WithPiTopology.hasSum_iff_hasSum_coeff ℤ).1
    ((hasSum_ser e he g).mul_right S)) n
  have h2 : HasSum (fun j => coeff n (monomial (e j) (g j) * S))
      (∑ j ∈ Finset.range (n + 1), coeff n (monomial (e j) (g j) * S)) := by
    apply hasSum_sum_of_ne_finset_zero
    intro j hj
    simp only [Finset.mem_range, not_lt] at hj
    rw [monomial_eq_C_mul_X_pow, mul_assoc,
      coeff_C_mul, coeff_X_pow_mul', if_neg (by have := he j; omega), mul_zero]
  rw [h.unique h2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [monomial_eq_C_mul_X_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul']

/-- **The generating function of `σmex₂ᵒ`**: `G · (q;q)_∞² = A(q²)`. -/
theorem genfun_sigma : Gser * F ^ 2 = e2 aser := by
  have hP : Gser = e2 aser * Pser ^ 2 := by
    ext n
    rw [aser, expand_ser 2 two_ne_zero tri le_tri, coeff_ser_mul _
      (fun j => by have := le_tri j; omega)]
    rw [Gser, coeff_mk, sigma_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have : ∑ a ∈ Finset.range (n + 1), (cnt a j : ℤ) * (cnt (n - a) j : ℤ) =
        coeff n ((X ^ tri j * Pser) * (X ^ tri j * Pser)) := by
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [cnt_eq_coeff, cnt_eq_coeff]
    rw [this, show (X ^ tri j * Pser) * (X ^ tri j * Pser) = X ^ (2 * tri j) * Pser ^ 2 by ring,
      coeff_X_pow_mul']
  rw [hP, mul_assoc, ← mul_pow, Pser_mul_F, one_pow, mul_one]

end

end Solution
