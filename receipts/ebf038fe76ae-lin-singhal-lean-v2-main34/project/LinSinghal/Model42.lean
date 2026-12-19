import LinSinghal.ModelBasic
/-!
# The monomial model for `(m,d) = (4,2)`

`M42 k` lists the Hilbert functions (trailing zeros removed) of the monomial algebras
`𝕜[x₁,…,x_k]/J` with `x₁^2,…,x_k^2 ∈ J`, for `k ≤ 4`; it is empty for `k > 4`.  Each list
entry for `k ≥ 1` is the Hilbert function of the order ideal described by the column heights in
`H42_k` at the same position; `M42_monomial_k` checks this in the kernel.  The theorem
`facts42` shows that the corrected hypotheses `Facts 2` hold for this model.
Sizes: [1, 2, 4, 9, 25] for k = 0..4; 96 guarded links are checked.
-/
namespace LS

def H42_1_0 : List (List Nat) :=
  [[1], [2]]
def M42_1_0 : List (List Nat) :=
  [[1], [1,1]]

/-- Column heights over `cube 2 0` of the order ideals for `k = 1`, aligned with `M42 1`. -/
def H42_1 : List (List Nat) := H42_1_0

def H42_2_0 : List (List Nat) :=
  [[1,0], [1,1], [2,1], [2,2]]
def M42_2_0 : List (List Nat) :=
  [[1], [1,1], [1,2], [1,2,1]]

/-- Column heights over `cube 2 1` of the order ideals for `k = 2`, aligned with `M42 2`. -/
def H42_2 : List (List Nat) := H42_2_0

def H42_3_0 : List (List Nat) :=
  [[1,0,0,0], [1,0,1,0], [1,1,1,0], [1,1,1,1], [2,1,1,0], [2,1,1,1], [2,1,2,1], [2,2,2,1], [2,2,2,2]]
def M42_3_0 : List (List Nat) :=
  [[1], [1,1], [1,2], [1,2,1], [1,3], [1,3,1], [1,3,2], [1,3,3], [1,3,3,1]]

/-- Column heights over `cube 2 2` of the order ideals for `k = 3`, aligned with `M42 3`. -/
def H42_3 : List (List Nat) := H42_3_0

def H42_4_0 : List (List Nat) :=
  [[1,0,0,0,0,0,0,0], [1,0,0,0,1,0,0,0], [1,0,1,0,1,0,0,0], [1,0,1,0,1,0,1,0], [1,1,1,0,1,0,0,0], [1,1,1,0,1,0,1,0], [2,1,1,0,1,0,0,0], [1,1,1,0,1,1,1,0], [2,1,1,0,1,0,1,0], [1,1,1,1,1,1,1,0]]
def M42_4_0 : List (List Nat) :=
  [[1], [1,1], [1,2], [1,2,1], [1,3], [1,3,1], [1,4], [1,3,2], [1,4,1], [1,3,3]]

def H42_4_1 : List (List Nat) :=
  [[2,1,1,0,1,1,1,0], [1,1,1,1,1,1,1,1], [2,1,1,0,2,1,1,0], [2,1,1,1,1,1,1,1], [2,1,1,1,2,1,1,0], [2,1,1,1,2,1,1,1], [2,1,2,1,2,1,1,0], [2,1,2,1,2,1,1,1], [2,2,2,1,2,1,1,0], [2,1,2,1,2,1,2,1]]
def M42_4_1 : List (List Nat) :=
  [[1,4,2], [1,3,3,1], [1,4,3], [1,4,3,1], [1,4,4], [1,4,4,1], [1,4,5], [1,4,5,1], [1,4,6], [1,4,5,2]]

def H42_4_2 : List (List Nat) :=
  [[2,2,2,1,2,1,1,1], [2,2,2,1,2,1,2,1], [2,2,2,1,2,2,2,1], [2,2,2,2,2,2,2,1], [2,2,2,2,2,2,2,2]]
def M42_4_2 : List (List Nat) :=
  [[1,4,6,1], [1,4,6,2], [1,4,6,3], [1,4,6,4], [1,4,6,4,1]]

/-- Column heights over `cube 2 3` of the order ideals for `k = 4`, aligned with `M42 4`. -/
def H42_4 : List (List Nat) := H42_4_0 ++ H42_4_1 ++ H42_4_2

/-- The model: Hilbert functions of monomial algebras in `k ≤ 4` variables. -/
def M42 : Nat → List (List Nat)
  | 0 => [[1]]
  | 1 => M42_1_0
  | 2 => M42_2_0
  | 3 => M42_3_0
  | 4 => M42_4_0 ++ M42_4_1 ++ M42_4_2
  | _ => []

/-- `M42 k` bucketed by length (the sum of the Hilbert function), for fast membership tests. -/
def Mb42 : Nat → List (List (List Nat))
  | 0 => [[], [[1]]]
  | 1 => [[], [[1]], [[1,1]]]
  | 2 => [[], [[1]], [[1,1]], [[1,2]], [[1,2,1]]]
  | 3 => [[], [[1]], [[1,1]], [[1,2]], [[1,2,1], [1,3]], [[1,3,1]], [[1,3,2]], [[1,3,3]], [[1,3,3,1]]]
  | 4 => [[], [[1]], [[1,1]], [[1,2]], [[1,2,1], [1,3]], [[1,3,1], [1,4]], [[1,3,2], [1,4,1]], [[1,3,3], [1,4,2]], [[1,3,3,1], [1,4,3]], [[1,4,3,1], [1,4,4]], [[1,4,4,1], [1,4,5]], [[1,4,5,1], [1,4,6]], [[1,4,5,2], [1,4,6,1]], [[1,4,6,2]], [[1,4,6,3]], [[1,4,6,4]], [[1,4,6,4,1]]]
  | _ => []

theorem Mb42_flatten : ∀ k, (Mb42 k).flatten = M42 k
  | 0 => by decide +kernel
  | 1 => by decide +kernel
  | 2 => by decide +kernel
  | 3 => by decide +kernel
  | 4 => by decide +kernel
  | _+5 => rfl

/-- Membership in `M42 k`, looked up in the bucket of the right length. -/
def mem42 (k : Nat) (x : List Nat) : Bool := ((Mb42 k).getD (total x) []).contains x

theorem mem42_sound : ∀ k x, mem42 k x = true → x ∈ M42 k := fun k _ h => by
  rw [← Mb42_flatten k]; exact mem_flatten_of_getD h

theorem mono_M42_1_0 : (H42_1_0.all (isDownHeights 2 0) &&
    H42_1_0.map (fun h => strip (hfOfHeights 2 0 1 h)) == M42_1_0) = true := by decide +kernel
/-- Every entry of `M42 1` is the Hilbert function of the order ideal of `{0,…,1}^1` with
the column heights at the same position of `H42_1`. -/
theorem M42_monomial_1 : H42_1.all (isDownHeights 2 0) = true ∧
    H42_1.map (fun h => strip (hfOfHeights 2 0 1 h)) = M42 1 := by
  have h0 := mono_M42_1_0
  simp only [Bool.and_eq_true, beq_iff_eq] at h0
  exact h0

theorem mono_M42_2_0 : (H42_2_0.all (isDownHeights 2 1) &&
    H42_2_0.map (fun h => strip (hfOfHeights 2 1 2 h)) == M42_2_0) = true := by decide +kernel
/-- Every entry of `M42 2` is the Hilbert function of the order ideal of `{0,…,1}^2` with
the column heights at the same position of `H42_2`. -/
theorem M42_monomial_2 : H42_2.all (isDownHeights 2 1) = true ∧
    H42_2.map (fun h => strip (hfOfHeights 2 1 2 h)) = M42 2 := by
  have h0 := mono_M42_2_0
  simp only [Bool.and_eq_true, beq_iff_eq] at h0
  exact h0

theorem mono_M42_3_0 : (H42_3_0.all (isDownHeights 2 2) &&
    H42_3_0.map (fun h => strip (hfOfHeights 2 2 3 h)) == M42_3_0) = true := by decide +kernel
/-- Every entry of `M42 3` is the Hilbert function of the order ideal of `{0,…,1}^3` with
the column heights at the same position of `H42_3`. -/
theorem M42_monomial_3 : H42_3.all (isDownHeights 2 2) = true ∧
    H42_3.map (fun h => strip (hfOfHeights 2 2 3 h)) = M42 3 := by
  have h0 := mono_M42_3_0
  simp only [Bool.and_eq_true, beq_iff_eq] at h0
  exact h0

theorem mono_M42_4_0 : (H42_4_0.all (isDownHeights 2 3) &&
    H42_4_0.map (fun h => strip (hfOfHeights 2 3 4 h)) == M42_4_0) = true := by decide +kernel
theorem mono_M42_4_1 : (H42_4_1.all (isDownHeights 2 3) &&
    H42_4_1.map (fun h => strip (hfOfHeights 2 3 4 h)) == M42_4_1) = true := by decide +kernel
theorem mono_M42_4_2 : (H42_4_2.all (isDownHeights 2 3) &&
    H42_4_2.map (fun h => strip (hfOfHeights 2 3 4 h)) == M42_4_2) = true := by decide +kernel
/-- Every entry of `M42 4` is the Hilbert function of the order ideal of `{0,…,1}^4` with
the column heights at the same position of `H42_4`. -/
theorem M42_monomial_4 : H42_4.all (isDownHeights 2 3) = true ∧
    H42_4.map (fun h => strip (hfOfHeights 2 3 4 h)) = M42 4 := by
  have h0 := mono_M42_4_0
  have h1 := mono_M42_4_1
  have h2 := mono_M42_4_2
  simp only [Bool.and_eq_true, beq_iff_eq] at h0 h1 h2
  refine ⟨?_, ?_⟩
  · show (H42_4_0 ++ H42_4_1 ++ H42_4_2).all _ = true
    simp only [List.all_append, h0.1, h1.1, h2.1, Bool.and_self]
  · show (H42_4_0 ++ H42_4_1 ++ H42_4_2).map _ = M42_4_0 ++ M42_4_1 ++ M42_4_2
    simp only [List.map_append, h0.2, h1.2, h2.2]

theorem checks42_0 : (M42 0).all (checkAll 2 mem42 0) = true := by decide +kernel

theorem ck_M42_1_0 : M42_1_0.all (checkAll 2 mem42 1) = true := by decide +kernel
theorem checks42_1 : (M42 1).all (checkAll 2 mem42 1) = true := ck_M42_1_0

theorem ck_M42_2_0 : M42_2_0.all (checkAll 2 mem42 2) = true := by decide +kernel
theorem checks42_2 : (M42 2).all (checkAll 2 mem42 2) = true := ck_M42_2_0

theorem ck_M42_3_0 : M42_3_0.all (checkAll 2 mem42 3) = true := by decide +kernel
theorem checks42_3 : (M42 3).all (checkAll 2 mem42 3) = true := ck_M42_3_0

theorem ck_M42_4_0 : M42_4_0.all (checkAll 2 mem42 4) = true := by decide +kernel
theorem ck_M42_4_1 : M42_4_1.all (checkAll 2 mem42 4) = true := by decide +kernel
theorem ck_M42_4_2 : M42_4_2.all (checkAll 2 mem42 4) = true := by decide +kernel
theorem checks42_4 : (M42 4).all (checkAll 2 mem42 4) = true := by
  show (M42_4_0 ++ M42_4_1 ++ M42_4_2).all _ = true
  simp only [List.all_append, ck_M42_4_0, ck_M42_4_1, ck_M42_4_2, Bool.and_self]

theorem checks42 : ∀ k, (M42 k).all (checkAll 2 mem42 k) = true
  | 0 => checks42_0
  | 1 => checks42_1
  | 2 => checks42_2
  | 3 => checks42_3
  | 4 => checks42_4
  | _+5 => rfl

/-- The model predicate. -/
def P42 (k : Nat) (a : List Nat) : Prop := strip a ∈ M42 k

/-- **Non-vacuity.**  The monomial model satisfies the corrected hypotheses `Facts 2`. -/
theorem facts42 : Facts 2 P42 := facts_of_checks mem42_sound checks42

end LS
