import LinSinghal.ModelBasic
/-!
# The monomial model for `(m,d) = (3,3)`

`M33 k` lists the Hilbert functions (trailing zeros removed) of the monomial algebras
`𝕜[x₁,…,x_k]/J` with `x₁^3,…,x_k^3 ∈ J`, for `k ≤ 3`; it is empty for `k > 3`.  Each list
entry for `k ≥ 1` is the Hilbert function of the order ideal described by the column heights in
`H33_k` at the same position; `M33_monomial_k` checks this in the kernel.  The theorem
`facts33` shows that the corrected hypotheses `Facts 3` hold for this model.
Sizes: [1, 3, 11, 75] for k = 0..3; 546 guarded links are checked.
-/
namespace LS

def H33_1_0 : List (List Nat) :=
  [[1], [2], [3]]
def M33_1_0 : List (List Nat) :=
  [[1], [1,1], [1,1,1]]

/-- Column heights over `cube 3 0` of the order ideals for `k = 1`, aligned with `M33 1`. -/
def H33_1 : List (List Nat) := H33_1_0

def H33_2_0 : List (List Nat) :=
  [[1,0,0], [1,1,0], [1,1,1], [2,1,0], [2,1,1], [2,2,1], [2,2,2], [3,2,1], [3,2,2], [3,3,2]]
def M33_2_0 : List (List Nat) :=
  [[1], [1,1], [1,1,1], [1,2], [1,2,1], [1,2,2], [1,2,2,1], [1,2,3], [1,2,3,1], [1,2,3,2]]

def H33_2_1 : List (List Nat) :=
  [[3,3,3]]
def M33_2_1 : List (List Nat) :=
  [[1,2,3,2,1]]

/-- Column heights over `cube 3 1` of the order ideals for `k = 2`, aligned with `M33 2`. -/
def H33_2 : List (List Nat) := H33_2_0 ++ H33_2_1

def H33_3_0 : List (List Nat) :=
  [[1,0,0,0,0,0,0,0,0], [1,0,0,1,0,0,0,0,0], [1,0,0,1,0,0,1,0,0], [1,1,0,1,0,0,0,0,0], [1,1,0,1,0,0,1,0,0], [2,1,0,1,0,0,0,0,0], [1,1,0,1,1,0,1,0,0], [2,1,0,1,0,0,1,0,0], [1,1,0,1,1,0,1,1,0], [1,1,1,1,1,0,1,0,0]]
def M33_3_0 : List (List Nat) :=
  [[1], [1,1], [1,1,1], [1,2], [1,2,1], [1,3], [1,2,2], [1,3,1], [1,2,2,1], [1,2,3]]

def H33_3_1 : List (List Nat) :=
  [[2,1,0,1,1,0,1,0,0], [1,1,1,1,1,0,1,1,0], [2,1,0,1,1,0,1,1,0], [2,1,0,2,1,0,1,0,0], [1,1,1,1,1,1,1,1,0], [2,1,0,2,1,0,1,1,0], [2,1,1,2,1,0,1,0,0], [1,1,1,1,1,1,1,1,1], [2,1,0,2,1,0,2,1,0], [2,1,1,2,1,0,1,1,0]]
def M33_3_1 : List (List Nat) :=
  [[1,3,2], [1,2,3,1], [1,3,2,1], [1,3,3], [1,2,3,2], [1,3,3,1], [1,3,4], [1,2,3,2,1], [1,3,3,2], [1,3,4,1]]

def H33_3_2 : List (List Nat) :=
  [[2,2,1,2,1,0,1,0,0], [2,1,1,1,1,1,1,1,1], [2,1,1,2,1,0,2,1,0], [2,2,1,2,1,0,1,1,0], [3,2,1,2,1,0,1,0,0], [2,1,1,2,1,1,1,1,1], [2,1,1,2,1,1,2,1,0], [2,2,1,2,1,0,2,1,0], [3,2,1,2,1,0,1,1,0], [2,1,1,2,1,1,2,1,1]]
def M33_3_2 : List (List Nat) :=
  [[1,3,5], [1,3,3,2,1], [1,3,4,2], [1,3,5,1], [1,3,6], [1,3,4,2,1], [1,3,4,3], [1,3,5,2], [1,3,6,1], [1,3,4,3,1]]

def H33_3_3 : List (List Nat) :=
  [[2,2,1,2,1,1,1,1,1], [2,2,1,2,1,1,2,1,0], [3,2,1,2,1,0,2,1,0], [2,2,1,2,1,1,2,1,1], [2,2,1,2,2,1,2,1,0], [3,2,1,2,1,1,1,1,1], [3,2,1,2,1,1,2,1,0], [2,2,1,2,2,1,2,1,1], [2,2,2,2,2,1,2,1,0], [3,2,1,2,1,1,2,1,1]]
def M33_3_3 : List (List Nat) :=
  [[1,3,5,2,1], [1,3,5,3], [1,3,6,2], [1,3,5,3,1], [1,3,5,4], [1,3,6,2,1], [1,3,6,3], [1,3,5,4,1], [1,3,5,5], [1,3,6,3,1]]

def H33_3_4 : List (List Nat) :=
  [[3,2,1,2,2,1,2,1,0], [2,2,1,2,2,1,2,2,1], [2,2,2,2,2,1,2,1,1], [3,2,1,2,2,1,2,1,1], [3,2,1,3,2,1,2,1,0], [2,2,2,2,2,1,2,2,1], [3,2,1,2,2,1,2,2,1], [3,2,1,3,2,1,2,1,1], [3,2,2,3,2,1,2,1,0], [2,2,2,2,2,2,2,2,1]]
def M33_3_4 : List (List Nat) :=
  [[1,3,6,4], [1,3,5,4,2], [1,3,5,5,1], [1,3,6,4,1], [1,3,6,5], [1,3,5,5,2], [1,3,6,4,2], [1,3,6,5,1], [1,3,6,6], [1,3,5,5,3]]

def H33_3_5 : List (List Nat) :=
  [[3,2,1,3,2,1,2,2,1], [3,2,2,3,2,1,2,1,1], [3,3,2,3,2,1,2,1,0], [2,2,2,2,2,2,2,2,2], [3,2,1,3,2,1,3,2,1], [3,2,2,3,2,1,2,2,1], [3,3,2,3,2,1,2,1,1], [3,2,2,2,2,2,2,2,2], [3,2,2,3,2,1,3,2,1], [3,3,2,3,2,1,2,2,1]]
def M33_3_5 : List (List Nat) :=
  [[1,3,6,5,2], [1,3,6,6,1], [1,3,6,7], [1,3,5,5,3,1], [1,3,6,5,3], [1,3,6,6,2], [1,3,6,7,1], [1,3,6,5,3,1], [1,3,6,6,3], [1,3,6,7,2]]

def H33_3_6 : List (List Nat) :=
  [[3,2,2,3,2,2,2,2,2], [3,2,2,3,2,2,3,2,1], [3,3,2,3,2,1,3,2,1], [3,2,2,3,2,2,3,2,2], [3,3,2,3,2,2,2,2,2], [3,3,2,3,2,2,3,2,1], [3,3,2,3,2,2,3,2,2], [3,3,2,3,3,2,3,2,1], [3,3,2,3,3,2,3,2,2], [3,3,3,3,3,2,3,2,1]]
def M33_3_6 : List (List Nat) :=
  [[1,3,6,6,3,1], [1,3,6,6,4], [1,3,6,7,3], [1,3,6,6,4,1], [1,3,6,7,3,1], [1,3,6,7,4], [1,3,6,7,4,1], [1,3,6,7,5], [1,3,6,7,5,1], [1,3,6,7,6]]

def H33_3_7 : List (List Nat) :=
  [[3,3,2,3,3,2,3,3,2], [3,3,3,3,3,2,3,2,2], [3,3,3,3,3,2,3,3,2], [3,3,3,3,3,3,3,3,2], [3,3,3,3,3,3,3,3,3]]
def M33_3_7 : List (List Nat) :=
  [[1,3,6,7,5,2], [1,3,6,7,6,1], [1,3,6,7,6,2], [1,3,6,7,6,3], [1,3,6,7,6,3,1]]

/-- Column heights over `cube 3 2` of the order ideals for `k = 3`, aligned with `M33 3`. -/
def H33_3 : List (List Nat) := H33_3_0 ++ H33_3_1 ++ H33_3_2 ++ H33_3_3 ++ H33_3_4 ++ H33_3_5 ++ H33_3_6 ++ H33_3_7

/-- The model: Hilbert functions of monomial algebras in `k ≤ 3` variables. -/
def M33 : Nat → List (List Nat)
  | 0 => [[1]]
  | 1 => M33_1_0
  | 2 => M33_2_0 ++ M33_2_1
  | 3 => M33_3_0 ++ M33_3_1 ++ M33_3_2 ++ M33_3_3 ++ M33_3_4 ++ M33_3_5 ++ M33_3_6 ++ M33_3_7
  | _ => []

/-- `M33 k` bucketed by length (the sum of the Hilbert function), for fast membership tests. -/
def Mb33 : Nat → List (List (List Nat))
  | 0 => [[], [[1]]]
  | 1 => [[], [[1]], [[1,1]], [[1,1,1]]]
  | 2 => [[], [[1]], [[1,1]], [[1,1,1], [1,2]], [[1,2,1]], [[1,2,2]], [[1,2,2,1], [1,2,3]], [[1,2,3,1]], [[1,2,3,2]], [[1,2,3,2,1]]]
  | 3 => [[], [[1]], [[1,1]], [[1,1,1], [1,2]], [[1,2,1], [1,3]], [[1,2,2], [1,3,1]], [[1,2,2,1], [1,2,3], [1,3,2]], [[1,2,3,1], [1,3,2,1], [1,3,3]], [[1,2,3,2], [1,3,3,1], [1,3,4]], [[1,2,3,2,1], [1,3,3,2], [1,3,4,1], [1,3,5]], [[1,3,3,2,1], [1,3,4,2], [1,3,5,1], [1,3,6]], [[1,3,4,2,1], [1,3,4,3], [1,3,5,2], [1,3,6,1]], [[1,3,4,3,1], [1,3,5,2,1], [1,3,5,3], [1,3,6,2]], [[1,3,5,3,1], [1,3,5,4], [1,3,6,2,1], [1,3,6,3]], [[1,3,5,4,1], [1,3,5,5], [1,3,6,3,1], [1,3,6,4]], [[1,3,5,4,2], [1,3,5,5,1], [1,3,6,4,1], [1,3,6,5]], [[1,3,5,5,2], [1,3,6,4,2], [1,3,6,5,1], [1,3,6,6]], [[1,3,5,5,3], [1,3,6,5,2], [1,3,6,6,1], [1,3,6,7]], [[1,3,5,5,3,1], [1,3,6,5,3], [1,3,6,6,2], [1,3,6,7,1]], [[1,3,6,5,3,1], [1,3,6,6,3], [1,3,6,7,2]], [[1,3,6,6,3,1], [1,3,6,6,4], [1,3,6,7,3]], [[1,3,6,6,4,1], [1,3,6,7,3,1], [1,3,6,7,4]], [[1,3,6,7,4,1], [1,3,6,7,5]], [[1,3,6,7,5,1], [1,3,6,7,6]], [[1,3,6,7,5,2], [1,3,6,7,6,1]], [[1,3,6,7,6,2]], [[1,3,6,7,6,3]], [[1,3,6,7,6,3,1]]]
  | _ => []

theorem Mb33_flatten : ∀ k, (Mb33 k).flatten = M33 k
  | 0 => by decide +kernel
  | 1 => by decide +kernel
  | 2 => by decide +kernel
  | 3 => by decide +kernel
  | _+4 => rfl

/-- Membership in `M33 k`, looked up in the bucket of the right length. -/
def mem33 (k : Nat) (x : List Nat) : Bool := ((Mb33 k).getD (total x) []).contains x

theorem mem33_sound : ∀ k x, mem33 k x = true → x ∈ M33 k := fun k _ h => by
  rw [← Mb33_flatten k]; exact mem_flatten_of_getD h

theorem mono_M33_1_0 : (H33_1_0.all (isDownHeights 3 0) &&
    H33_1_0.map (fun h => strip (hfOfHeights 3 0 2 h)) == M33_1_0) = true := by decide +kernel
/-- Every entry of `M33 1` is the Hilbert function of the order ideal of `{0,…,2}^1` with
the column heights at the same position of `H33_1`. -/
theorem M33_monomial_1 : H33_1.all (isDownHeights 3 0) = true ∧
    H33_1.map (fun h => strip (hfOfHeights 3 0 2 h)) = M33 1 := by
  have h0 := mono_M33_1_0
  simp only [Bool.and_eq_true, beq_iff_eq] at h0
  exact h0

theorem mono_M33_2_0 : (H33_2_0.all (isDownHeights 3 1) &&
    H33_2_0.map (fun h => strip (hfOfHeights 3 1 4 h)) == M33_2_0) = true := by decide +kernel
theorem mono_M33_2_1 : (H33_2_1.all (isDownHeights 3 1) &&
    H33_2_1.map (fun h => strip (hfOfHeights 3 1 4 h)) == M33_2_1) = true := by decide +kernel
/-- Every entry of `M33 2` is the Hilbert function of the order ideal of `{0,…,2}^2` with
the column heights at the same position of `H33_2`. -/
theorem M33_monomial_2 : H33_2.all (isDownHeights 3 1) = true ∧
    H33_2.map (fun h => strip (hfOfHeights 3 1 4 h)) = M33 2 := by
  have h0 := mono_M33_2_0
  have h1 := mono_M33_2_1
  simp only [Bool.and_eq_true, beq_iff_eq] at h0 h1
  refine ⟨?_, ?_⟩
  · show (H33_2_0 ++ H33_2_1).all _ = true
    simp only [List.all_append, h0.1, h1.1, Bool.and_self]
  · show (H33_2_0 ++ H33_2_1).map _ = M33_2_0 ++ M33_2_1
    simp only [List.map_append, h0.2, h1.2]

theorem mono_M33_3_0 : (H33_3_0.all (isDownHeights 3 2) &&
    H33_3_0.map (fun h => strip (hfOfHeights 3 2 6 h)) == M33_3_0) = true := by decide +kernel
theorem mono_M33_3_1 : (H33_3_1.all (isDownHeights 3 2) &&
    H33_3_1.map (fun h => strip (hfOfHeights 3 2 6 h)) == M33_3_1) = true := by decide +kernel
theorem mono_M33_3_2 : (H33_3_2.all (isDownHeights 3 2) &&
    H33_3_2.map (fun h => strip (hfOfHeights 3 2 6 h)) == M33_3_2) = true := by decide +kernel
theorem mono_M33_3_3 : (H33_3_3.all (isDownHeights 3 2) &&
    H33_3_3.map (fun h => strip (hfOfHeights 3 2 6 h)) == M33_3_3) = true := by decide +kernel
theorem mono_M33_3_4 : (H33_3_4.all (isDownHeights 3 2) &&
    H33_3_4.map (fun h => strip (hfOfHeights 3 2 6 h)) == M33_3_4) = true := by decide +kernel
theorem mono_M33_3_5 : (H33_3_5.all (isDownHeights 3 2) &&
    H33_3_5.map (fun h => strip (hfOfHeights 3 2 6 h)) == M33_3_5) = true := by decide +kernel
theorem mono_M33_3_6 : (H33_3_6.all (isDownHeights 3 2) &&
    H33_3_6.map (fun h => strip (hfOfHeights 3 2 6 h)) == M33_3_6) = true := by decide +kernel
theorem mono_M33_3_7 : (H33_3_7.all (isDownHeights 3 2) &&
    H33_3_7.map (fun h => strip (hfOfHeights 3 2 6 h)) == M33_3_7) = true := by decide +kernel
/-- Every entry of `M33 3` is the Hilbert function of the order ideal of `{0,…,2}^3` with
the column heights at the same position of `H33_3`. -/
theorem M33_monomial_3 : H33_3.all (isDownHeights 3 2) = true ∧
    H33_3.map (fun h => strip (hfOfHeights 3 2 6 h)) = M33 3 := by
  have h0 := mono_M33_3_0
  have h1 := mono_M33_3_1
  have h2 := mono_M33_3_2
  have h3 := mono_M33_3_3
  have h4 := mono_M33_3_4
  have h5 := mono_M33_3_5
  have h6 := mono_M33_3_6
  have h7 := mono_M33_3_7
  simp only [Bool.and_eq_true, beq_iff_eq] at h0 h1 h2 h3 h4 h5 h6 h7
  refine ⟨?_, ?_⟩
  · show (H33_3_0 ++ H33_3_1 ++ H33_3_2 ++ H33_3_3 ++ H33_3_4 ++ H33_3_5 ++ H33_3_6 ++ H33_3_7).all _ = true
    simp only [List.all_append, h0.1, h1.1, h2.1, h3.1, h4.1, h5.1, h6.1, h7.1, Bool.and_self]
  · show (H33_3_0 ++ H33_3_1 ++ H33_3_2 ++ H33_3_3 ++ H33_3_4 ++ H33_3_5 ++ H33_3_6 ++ H33_3_7).map _ = M33_3_0 ++ M33_3_1 ++ M33_3_2 ++ M33_3_3 ++ M33_3_4 ++ M33_3_5 ++ M33_3_6 ++ M33_3_7
    simp only [List.map_append, h0.2, h1.2, h2.2, h3.2, h4.2, h5.2, h6.2, h7.2]

theorem checks33_0 : (M33 0).all (checkAll 3 mem33 0) = true := by decide +kernel

theorem ck_M33_1_0 : M33_1_0.all (checkAll 3 mem33 1) = true := by decide +kernel
theorem checks33_1 : (M33 1).all (checkAll 3 mem33 1) = true := ck_M33_1_0

theorem ck_M33_2_0 : M33_2_0.all (checkAll 3 mem33 2) = true := by decide +kernel
theorem ck_M33_2_1 : M33_2_1.all (checkAll 3 mem33 2) = true := by decide +kernel
theorem checks33_2 : (M33 2).all (checkAll 3 mem33 2) = true := by
  show (M33_2_0 ++ M33_2_1).all _ = true
  simp only [List.all_append, ck_M33_2_0, ck_M33_2_1, Bool.and_self]

theorem ck_M33_3_0 : M33_3_0.all (checkAll 3 mem33 3) = true := by decide +kernel
theorem ck_M33_3_1 : M33_3_1.all (checkAll 3 mem33 3) = true := by decide +kernel
theorem ck_M33_3_2 : M33_3_2.all (checkAll 3 mem33 3) = true := by decide +kernel
theorem ck_M33_3_3 : M33_3_3.all (checkAll 3 mem33 3) = true := by decide +kernel
theorem ck_M33_3_4 : M33_3_4.all (checkAll 3 mem33 3) = true := by decide +kernel
theorem ck_M33_3_5 : M33_3_5.all (checkAll 3 mem33 3) = true := by decide +kernel
theorem ck_M33_3_6 : M33_3_6.all (checkAll 3 mem33 3) = true := by decide +kernel
theorem ck_M33_3_7 : M33_3_7.all (checkAll 3 mem33 3) = true := by decide +kernel
theorem checks33_3 : (M33 3).all (checkAll 3 mem33 3) = true := by
  show (M33_3_0 ++ M33_3_1 ++ M33_3_2 ++ M33_3_3 ++ M33_3_4 ++ M33_3_5 ++ M33_3_6 ++ M33_3_7).all _ = true
  simp only [List.all_append, ck_M33_3_0, ck_M33_3_1, ck_M33_3_2, ck_M33_3_3, ck_M33_3_4, ck_M33_3_5, ck_M33_3_6, ck_M33_3_7, Bool.and_self]

theorem checks33 : ∀ k, (M33 k).all (checkAll 3 mem33 k) = true
  | 0 => checks33_0
  | 1 => checks33_1
  | 2 => checks33_2
  | 3 => checks33_3
  | _+4 => rfl

/-- The model predicate. -/
def P33 (k : Nat) (a : List Nat) : Prop := strip a ∈ M33 k

/-- **Non-vacuity.**  The monomial model satisfies the corrected hypotheses `Facts 3`. -/
theorem facts33 : Facts 3 P33 := facts_of_checks mem33_sound checks33

end LS
