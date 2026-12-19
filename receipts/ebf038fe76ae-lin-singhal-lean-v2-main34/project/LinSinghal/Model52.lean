import LinSinghal.ModelV
/-!
# The monomial model for `(m,d) = (5,2)`

`M52 k` lists the Hilbert functions (trailing zeros removed) of the monomial algebras
`𝕜[x₁,…,x_k]/J` with `x₁^2,…,x_k^2 ∈ J`, for `k ≤ 5`; it is empty for `k > 5`.  Each list
entry for `k ≥ 1` is the Hilbert function of the order ideal described by the column heights in
`H52_k` at the same position; `M52_monomial_k` checks this in the kernel.  The theorem
`facts52` shows that the corrected hypotheses `Facts 2` hold for this model.
Sizes: [1, 2, 4, 9, 25, 95] for k = 0..5; 463 guarded links are checked.
-/
namespace LS

def H52_1_0 : List (List Nat) :=
  [[1], [2]]
def M52_1_0 : List (List Nat) :=
  [[1], [1,1]]

/-- Column heights over `cube 2 0` of the order ideals for `k = 1`, aligned with `M52 1`. -/
def H52_1 : List (List Nat) := H52_1_0

def H52_2_0 : List (List Nat) :=
  [[1,0], [1,1], [2,1], [2,2]]
def M52_2_0 : List (List Nat) :=
  [[1], [1,1], [1,2], [1,2,1]]

/-- Column heights over `cube 2 1` of the order ideals for `k = 2`, aligned with `M52 2`. -/
def H52_2 : List (List Nat) := H52_2_0

def H52_3_0 : List (List Nat) :=
  [[1,0,0,0], [1,0,1,0], [1,1,1,0], [1,1,1,1], [2,1,1,0], [2,1,1,1], [2,1,2,1], [2,2,2,1], [2,2,2,2]]
def M52_3_0 : List (List Nat) :=
  [[1], [1,1], [1,2], [1,2,1], [1,3], [1,3,1], [1,3,2], [1,3,3], [1,3,3,1]]

/-- Column heights over `cube 2 2` of the order ideals for `k = 3`, aligned with `M52 3`. -/
def H52_3 : List (List Nat) := H52_3_0

def H52_4_0 : List (List Nat) :=
  [[1,0,0,0,0,0,0,0], [1,0,0,0,1,0,0,0], [1,0,1,0,1,0,0,0], [1,0,1,0,1,0,1,0], [1,1,1,0,1,0,0,0], [1,1,1,0,1,0,1,0], [2,1,1,0,1,0,0,0], [1,1,1,0,1,1,1,0], [2,1,1,0,1,0,1,0], [1,1,1,1,1,1,1,0]]
def M52_4_0 : List (List Nat) :=
  [[1], [1,1], [1,2], [1,2,1], [1,3], [1,3,1], [1,4], [1,3,2], [1,4,1], [1,3,3]]

def H52_4_1 : List (List Nat) :=
  [[2,1,1,0,1,1,1,0], [1,1,1,1,1,1,1,1], [2,1,1,0,2,1,1,0], [2,1,1,1,1,1,1,1], [2,1,1,1,2,1,1,0], [2,1,1,1,2,1,1,1], [2,1,2,1,2,1,1,0], [2,1,2,1,2,1,1,1], [2,2,2,1,2,1,1,0], [2,1,2,1,2,1,2,1]]
def M52_4_1 : List (List Nat) :=
  [[1,4,2], [1,3,3,1], [1,4,3], [1,4,3,1], [1,4,4], [1,4,4,1], [1,4,5], [1,4,5,1], [1,4,6], [1,4,5,2]]

def H52_4_2 : List (List Nat) :=
  [[2,2,2,1,2,1,1,1], [2,2,2,1,2,1,2,1], [2,2,2,1,2,2,2,1], [2,2,2,2,2,2,2,1], [2,2,2,2,2,2,2,2]]
def M52_4_2 : List (List Nat) :=
  [[1,4,6,1], [1,4,6,2], [1,4,6,3], [1,4,6,4], [1,4,6,4,1]]

/-- Column heights over `cube 2 3` of the order ideals for `k = 4`, aligned with `M52 4`. -/
def H52_4 : List (List Nat) := H52_4_0 ++ H52_4_1 ++ H52_4_2

def H52_5_0 : List (List Nat) :=
  [[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0], [1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0], [1,0,0,0,1,0,0,0,1,0,0,0,0,0,0,0], [1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0], [1,0,1,0,1,0,0,0,1,0,0,0,0,0,0,0], [1,0,1,0,1,0,0,0,1,0,0,0,1,0,0,0], [1,1,1,0,1,0,0,0,1,0,0,0,0,0,0,0], [1,0,1,0,1,0,0,0,1,0,1,0,1,0,0,0], [1,1,1,0,1,0,0,0,1,0,0,0,1,0,0,0], [2,1,1,0,1,0,0,0,1,0,0,0,0,0,0,0]]
def M52_5_0 : List (List Nat) :=
  [[1], [1,1], [1,2], [1,2,1], [1,3], [1,3,1], [1,4], [1,3,2], [1,4,1], [1,5]]

def H52_5_1 : List (List Nat) :=
  [[1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0], [1,1,1,0,1,0,0,0,1,0,1,0,1,0,0,0], [2,1,1,0,1,0,0,0,1,0,0,0,1,0,0,0], [1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0], [1,1,1,0,1,0,0,0,1,1,1,0,1,0,0,0], [2,1,1,0,1,0,0,0,1,0,1,0,1,0,0,0], [1,1,1,0,1,0,1,0,1,0,1,0,1,0,1,0], [1,1,1,0,1,0,1,0,1,1,1,0,1,0,0,0], [2,1,1,0,1,0,0,0,1,1,1,0,1,0,0,0], [1,1,1,0,1,0,1,0,1,1,1,0,1,0,1,0]]
def M52_5_1 : List (List Nat) :=
  [[1,3,3], [1,4,2], [1,5,1], [1,3,3,1], [1,4,3], [1,5,2], [1,4,3,1], [1,4,4], [1,5,3], [1,4,4,1]]

def H52_5_2 : List (List Nat) :=
  [[1,1,1,0,1,1,1,0,1,1,1,0,1,0,0,0], [2,1,1,0,1,0,1,0,1,0,1,0,1,0,1,0], [2,1,1,0,1,0,0,0,2,1,1,0,1,0,0,0], [1,1,1,0,1,1,1,0,1,1,1,0,1,0,1,0], [1,1,1,1,1,1,1,0,1,1,1,0,1,0,0,0], [2,1,1,0,1,0,1,0,1,1,1,0,1,0,1,0], [2,1,1,0,1,0,1,0,2,1,1,0,1,0,0,0], [1,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0], [1,1,1,1,1,1,1,0,1,1,1,0,1,0,1,0], [2,1,1,0,1,0,1,0,2,1,1,0,1,0,1,0]]
def M52_5_2 : List (List Nat) :=
  [[1,4,5], [1,5,3,1], [1,5,4], [1,4,5,1], [1,4,6], [1,5,4,1], [1,5,5], [1,4,5,2], [1,4,6,1], [1,5,5,1]]

def H52_5_3 : List (List Nat) :=
  [[2,1,1,0,1,1,1,0,2,1,1,0,1,0,0,0], [1,1,1,1,1,1,1,0,1,1,1,0,1,1,1,0], [2,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0], [2,1,1,0,1,1,1,0,2,1,1,0,1,0,1,0], [2,1,1,0,2,1,1,0,2,1,1,0,1,0,0,0], [1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,0], [2,1,1,0,1,1,1,0,2,1,1,0,1,1,1,0], [2,1,1,0,2,1,1,0,2,1,1,0,1,0,1,0], [2,1,1,1,2,1,1,0,2,1,1,0,1,0,0,0], [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0]]
def M52_5_3 : List (List Nat) :=
  [[1,5,6], [1,4,6,2], [1,5,5,2], [1,5,6,1], [1,5,7], [1,4,6,3], [1,5,6,2], [1,5,7,1], [1,5,8], [1,4,6,4]]

def H52_5_4 : List (List Nat) :=
  [[2,1,1,1,1,1,1,0,1,1,1,1,1,1,1,0], [2,1,1,0,2,1,1,0,2,1,1,0,1,1,1,0], [2,1,1,1,2,1,1,0,2,1,1,0,1,0,1,0], [2,1,2,1,2,1,1,0,2,1,1,0,1,0,0,0], [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0], [2,1,1,0,2,1,1,0,2,1,1,0,2,1,1,0], [2,1,1,1,2,1,1,0,2,1,1,0,1,1,1,0], [2,1,2,1,2,1,1,0,2,1,1,0,1,0,1,0], [2,2,2,1,2,1,1,0,2,1,1,0,1,0,0,0]]
def M52_5_4 : List (List Nat) :=
  [[1,5,6,3], [1,5,7,2], [1,5,8,1], [1,5,9], [1,4,6,4,1], [1,5,6,4], [1,5,7,3], [1,5,8,2], [1,5,9,1], [1,5,10]]

def H52_5_5 : List (List Nat) :=
  [[2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1], [2,1,1,1,1,1,1,1,2,1,1,1,1,1,1,0], [2,1,1,1,2,1,1,0,2,1,1,0,2,1,1,0], [2,1,2,1,2,1,1,0,2,1,1,0,1,1,1,0], [2,2,2,1,2,1,1,0,2,1,1,0,1,0,1,0], [2,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1], [2,1,1,1,2,1,1,0,2,1,1,1,2,1,1,0], [2,1,2,1,2,1,1,0,2,1,1,0,2,1,1,0], [2,2,2,1,2,1,1,0,2,1,1,0,1,1,1,0], [2,1,1,1,2,1,1,1,2,1,1,1,1,1,1,1]]
def M52_5_5 : List (List Nat) :=
  [[1,5,6,4,1], [1,5,7,4], [1,5,8,3], [1,5,9,2], [1,5,10,1], [1,5,7,4,1], [1,5,8,4], [1,5,9,3], [1,5,10,2], [1,5,8,4,1]]

def H52_5_6 : List (List Nat) :=
  [[2,1,1,1,2,1,1,1,2,1,1,1,2,1,1,0], [2,1,2,1,2,1,1,0,2,1,1,1,2,1,1,0], [2,2,2,1,2,1,1,0,2,1,1,0,2,1,1,0], [2,1,1,1,2,1,1,1,2,1,1,1,2,1,1,1], [2,1,2,1,2,1,1,1,2,1,1,1,1,1,1,1], [2,1,2,1,2,1,1,0,2,1,2,1,2,1,1,0], [2,2,2,1,2,1,1,0,2,1,1,1,2,1,1,0], [2,1,2,1,2,1,1,1,2,1,1,1,2,1,1,1], [2,1,2,1,2,1,1,1,2,1,2,1,2,1,1,0], [2,2,2,1,2,1,1,1,2,1,1,1,1,1,1,1]]
def M52_5_6 : List (List Nat) :=
  [[1,5,8,5], [1,5,9,4], [1,5,10,3], [1,5,8,5,1], [1,5,9,4,1], [1,5,9,5], [1,5,10,4], [1,5,9,5,1], [1,5,9,6], [1,5,10,4,1]]

def H52_5_7 : List (List Nat) :=
  [[2,2,2,1,2,1,1,0,2,1,2,1,2,1,1,0], [2,1,2,1,2,1,1,1,2,1,2,1,2,1,1,1], [2,1,2,1,2,1,2,1,2,1,2,1,2,1,1,0], [2,2,2,1,2,1,1,1,2,1,1,1,2,1,1,1], [2,2,2,1,2,1,1,0,2,2,2,1,2,1,1,0], [2,1,2,1,2,1,2,1,2,1,2,1,2,1,1,1], [2,2,2,1,2,1,1,1,2,1,2,1,2,1,1,1], [2,2,2,1,2,1,1,1,2,2,2,1,2,1,1,0], [2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1], [2,2,2,1,2,1,1,1,2,2,2,1,2,1,1,1]]
def M52_5_7 : List (List Nat) :=
  [[1,5,10,5], [1,5,9,6,1], [1,5,9,7], [1,5,10,5,1], [1,5,10,6], [1,5,9,7,1], [1,5,10,6,1], [1,5,10,7], [1,5,9,7,2], [1,5,10,7,1]]

def H52_5_8 : List (List Nat) :=
  [[2,2,2,1,2,1,2,1,2,2,2,1,2,1,1,0], [2,2,2,1,2,1,2,1,2,1,2,1,2,1,2,1], [2,2,2,1,2,1,2,1,2,2,2,1,2,1,1,1], [2,2,2,1,2,2,2,1,2,2,2,1,2,1,1,0], [2,2,2,1,2,1,2,1,2,2,2,1,2,1,2,1], [2,2,2,1,2,2,2,1,2,2,2,1,2,1,1,1], [2,2,2,2,2,2,2,1,2,2,2,1,2,1,1,0], [2,2,2,1,2,2,2,1,2,2,2,1,2,1,2,1], [2,2,2,2,2,2,2,1,2,2,2,1,2,1,1,1], [2,2,2,1,2,2,2,1,2,2,2,1,2,2,2,1]]
def M52_5_8 : List (List Nat) :=
  [[1,5,10,8], [1,5,10,7,2], [1,5,10,8,1], [1,5,10,9], [1,5,10,8,2], [1,5,10,9,1], [1,5,10,10], [1,5,10,9,2], [1,5,10,10,1], [1,5,10,9,3]]

def H52_5_9 : List (List Nat) :=
  [[2,2,2,2,2,2,2,1,2,2,2,1,2,1,2,1], [2,2,2,2,2,2,2,1,2,2,2,1,2,2,2,1], [2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,1], [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1], [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]]
def M52_5_9 : List (List Nat) :=
  [[1,5,10,10,2], [1,5,10,10,3], [1,5,10,10,4], [1,5,10,10,5], [1,5,10,10,5,1]]

/-- Column heights over `cube 2 4` of the order ideals for `k = 5`, aligned with `M52 5`. -/
def H52_5 : List (List Nat) := H52_5_0 ++ H52_5_1 ++ H52_5_2 ++ H52_5_3 ++ H52_5_4 ++ H52_5_5 ++ H52_5_6 ++ H52_5_7 ++ H52_5_8 ++ H52_5_9

/-- The model: Hilbert functions of monomial algebras in `k ≤ 5` variables. -/
def M52 : Nat → List (List Nat)
  | 0 => [[1]]
  | 1 => M52_1_0
  | 2 => M52_2_0
  | 3 => M52_3_0
  | 4 => M52_4_0 ++ M52_4_1 ++ M52_4_2
  | 5 => M52_5_0 ++ M52_5_1 ++ M52_5_2 ++ M52_5_3 ++ M52_5_4 ++ M52_5_5 ++ M52_5_6 ++ M52_5_7 ++ M52_5_8 ++ M52_5_9
  | _ => []

/-- `M52 k` bucketed by length (the sum of the Hilbert function), for fast membership tests. -/
def Mb52 : Nat → List (List (List Nat))
  | 0 => [[], [[1]]]
  | 1 => [[], [[1]], [[1,1]]]
  | 2 => [[], [[1]], [[1,1]], [[1,2]], [[1,2,1]]]
  | 3 => [[], [[1]], [[1,1]], [[1,2]], [[1,2,1], [1,3]], [[1,3,1]], [[1,3,2]], [[1,3,3]], [[1,3,3,1]]]
  | 4 => [[], [[1]], [[1,1]], [[1,2]], [[1,2,1], [1,3]], [[1,3,1], [1,4]], [[1,3,2], [1,4,1]], [[1,3,3], [1,4,2]], [[1,3,3,1], [1,4,3]], [[1,4,3,1], [1,4,4]], [[1,4,4,1], [1,4,5]], [[1,4,5,1], [1,4,6]], [[1,4,5,2], [1,4,6,1]], [[1,4,6,2]], [[1,4,6,3]], [[1,4,6,4]], [[1,4,6,4,1]]]
  | 5 => [[], [[1]], [[1,1]], [[1,2]], [[1,2,1], [1,3]], [[1,3,1], [1,4]], [[1,3,2], [1,4,1], [1,5]], [[1,3,3], [1,4,2], [1,5,1]], [[1,3,3,1], [1,4,3], [1,5,2]], [[1,4,3,1], [1,4,4], [1,5,3]], [[1,4,4,1], [1,4,5], [1,5,3,1], [1,5,4]], [[1,4,5,1], [1,4,6], [1,5,4,1], [1,5,5]], [[1,4,5,2], [1,4,6,1], [1,5,5,1], [1,5,6]], [[1,4,6,2], [1,5,5,2], [1,5,6,1], [1,5,7]], [[1,4,6,3], [1,5,6,2], [1,5,7,1], [1,5,8]], [[1,4,6,4], [1,5,6,3], [1,5,7,2], [1,5,8,1], [1,5,9]], [[1,4,6,4,1], [1,5,6,4], [1,5,7,3], [1,5,8,2], [1,5,9,1], [1,5,10]], [[1,5,6,4,1], [1,5,7,4], [1,5,8,3], [1,5,9,2], [1,5,10,1]], [[1,5,7,4,1], [1,5,8,4], [1,5,9,3], [1,5,10,2]], [[1,5,8,4,1], [1,5,8,5], [1,5,9,4], [1,5,10,3]], [[1,5,8,5,1], [1,5,9,4,1], [1,5,9,5], [1,5,10,4]], [[1,5,9,5,1], [1,5,9,6], [1,5,10,4,1], [1,5,10,5]], [[1,5,9,6,1], [1,5,9,7], [1,5,10,5,1], [1,5,10,6]], [[1,5,9,7,1], [1,5,10,6,1], [1,5,10,7]], [[1,5,9,7,2], [1,5,10,7,1], [1,5,10,8]], [[1,5,10,7,2], [1,5,10,8,1], [1,5,10,9]], [[1,5,10,8,2], [1,5,10,9,1], [1,5,10,10]], [[1,5,10,9,2], [1,5,10,10,1]], [[1,5,10,9,3], [1,5,10,10,2]], [[1,5,10,10,3]], [[1,5,10,10,4]], [[1,5,10,10,5]], [[1,5,10,10,5,1]]]
  | _ => []

theorem Mb52_flatten : ∀ k, (Mb52 k).flatten = M52 k
  | 0 => by decide +kernel
  | 1 => by decide +kernel
  | 2 => by decide +kernel
  | 3 => by decide +kernel
  | 4 => by decide +kernel
  | 5 => by decide +kernel
  | _+6 => rfl

/-- Membership in `M52 k`, looked up in the bucket of the right length. -/
def mem52 (k : Nat) (x : List Nat) : Bool := ((Mb52 k).getD (total x) []).contains x

theorem mem52_sound : ∀ k x, mem52 k x = true → x ∈ M52 k := fun k _ h => by
  rw [← Mb52_flatten k]; exact mem_flatten_of_getD h

theorem mono_M52_1_0 : (H52_1_0.all (isDownHeights 2 0) &&
    H52_1_0.map (fun h => strip (hfOfHeights 2 0 1 h)) == M52_1_0) = true := by decide +kernel
/-- Every entry of `M52 1` is the Hilbert function of the order ideal of `{0,…,1}^1` with
the column heights at the same position of `H52_1`. -/
theorem M52_monomial_1 : H52_1.all (isDownHeights 2 0) = true ∧
    H52_1.map (fun h => strip (hfOfHeights 2 0 1 h)) = M52 1 := by
  have h0 := mono_M52_1_0
  simp only [Bool.and_eq_true, beq_iff_eq] at h0
  exact h0

theorem mono_M52_2_0 : (H52_2_0.all (isDownHeights 2 1) &&
    H52_2_0.map (fun h => strip (hfOfHeights 2 1 2 h)) == M52_2_0) = true := by decide +kernel
/-- Every entry of `M52 2` is the Hilbert function of the order ideal of `{0,…,1}^2` with
the column heights at the same position of `H52_2`. -/
theorem M52_monomial_2 : H52_2.all (isDownHeights 2 1) = true ∧
    H52_2.map (fun h => strip (hfOfHeights 2 1 2 h)) = M52 2 := by
  have h0 := mono_M52_2_0
  simp only [Bool.and_eq_true, beq_iff_eq] at h0
  exact h0

theorem mono_M52_3_0 : (H52_3_0.all (isDownHeights 2 2) &&
    H52_3_0.map (fun h => strip (hfOfHeights 2 2 3 h)) == M52_3_0) = true := by decide +kernel
/-- Every entry of `M52 3` is the Hilbert function of the order ideal of `{0,…,1}^3` with
the column heights at the same position of `H52_3`. -/
theorem M52_monomial_3 : H52_3.all (isDownHeights 2 2) = true ∧
    H52_3.map (fun h => strip (hfOfHeights 2 2 3 h)) = M52 3 := by
  have h0 := mono_M52_3_0
  simp only [Bool.and_eq_true, beq_iff_eq] at h0
  exact h0

theorem mono_M52_4_0 : (H52_4_0.all (isDownHeights 2 3) &&
    H52_4_0.map (fun h => strip (hfOfHeights 2 3 4 h)) == M52_4_0) = true := by decide +kernel
theorem mono_M52_4_1 : (H52_4_1.all (isDownHeights 2 3) &&
    H52_4_1.map (fun h => strip (hfOfHeights 2 3 4 h)) == M52_4_1) = true := by decide +kernel
theorem mono_M52_4_2 : (H52_4_2.all (isDownHeights 2 3) &&
    H52_4_2.map (fun h => strip (hfOfHeights 2 3 4 h)) == M52_4_2) = true := by decide +kernel
/-- Every entry of `M52 4` is the Hilbert function of the order ideal of `{0,…,1}^4` with
the column heights at the same position of `H52_4`. -/
theorem M52_monomial_4 : H52_4.all (isDownHeights 2 3) = true ∧
    H52_4.map (fun h => strip (hfOfHeights 2 3 4 h)) = M52 4 := by
  have h0 := mono_M52_4_0
  have h1 := mono_M52_4_1
  have h2 := mono_M52_4_2
  simp only [Bool.and_eq_true, beq_iff_eq] at h0 h1 h2
  refine ⟨?_, ?_⟩
  · show (H52_4_0 ++ H52_4_1 ++ H52_4_2).all _ = true
    simp only [List.all_append, h0.1, h1.1, h2.1, Bool.and_self]
  · show (H52_4_0 ++ H52_4_1 ++ H52_4_2).map _ = M52_4_0 ++ M52_4_1 ++ M52_4_2
    simp only [List.map_append, h0.2, h1.2, h2.2]

theorem mono_M52_5_0 : (H52_5_0.all (isDownHeights 2 4) &&
    H52_5_0.map (fun h => strip (hfOfHeights 2 4 5 h)) == M52_5_0) = true := by decide +kernel
theorem mono_M52_5_1 : (H52_5_1.all (isDownHeights 2 4) &&
    H52_5_1.map (fun h => strip (hfOfHeights 2 4 5 h)) == M52_5_1) = true := by decide +kernel
theorem mono_M52_5_2 : (H52_5_2.all (isDownHeights 2 4) &&
    H52_5_2.map (fun h => strip (hfOfHeights 2 4 5 h)) == M52_5_2) = true := by decide +kernel
theorem mono_M52_5_3 : (H52_5_3.all (isDownHeights 2 4) &&
    H52_5_3.map (fun h => strip (hfOfHeights 2 4 5 h)) == M52_5_3) = true := by decide +kernel
theorem mono_M52_5_4 : (H52_5_4.all (isDownHeights 2 4) &&
    H52_5_4.map (fun h => strip (hfOfHeights 2 4 5 h)) == M52_5_4) = true := by decide +kernel
theorem mono_M52_5_5 : (H52_5_5.all (isDownHeights 2 4) &&
    H52_5_5.map (fun h => strip (hfOfHeights 2 4 5 h)) == M52_5_5) = true := by decide +kernel
theorem mono_M52_5_6 : (H52_5_6.all (isDownHeights 2 4) &&
    H52_5_6.map (fun h => strip (hfOfHeights 2 4 5 h)) == M52_5_6) = true := by decide +kernel
theorem mono_M52_5_7 : (H52_5_7.all (isDownHeights 2 4) &&
    H52_5_7.map (fun h => strip (hfOfHeights 2 4 5 h)) == M52_5_7) = true := by decide +kernel
theorem mono_M52_5_8 : (H52_5_8.all (isDownHeights 2 4) &&
    H52_5_8.map (fun h => strip (hfOfHeights 2 4 5 h)) == M52_5_8) = true := by decide +kernel
theorem mono_M52_5_9 : (H52_5_9.all (isDownHeights 2 4) &&
    H52_5_9.map (fun h => strip (hfOfHeights 2 4 5 h)) == M52_5_9) = true := by decide +kernel
/-- Every entry of `M52 5` is the Hilbert function of the order ideal of `{0,…,1}^5` with
the column heights at the same position of `H52_5`. -/
theorem M52_monomial_5 : H52_5.all (isDownHeights 2 4) = true ∧
    H52_5.map (fun h => strip (hfOfHeights 2 4 5 h)) = M52 5 := by
  have h0 := mono_M52_5_0
  have h1 := mono_M52_5_1
  have h2 := mono_M52_5_2
  have h3 := mono_M52_5_3
  have h4 := mono_M52_5_4
  have h5 := mono_M52_5_5
  have h6 := mono_M52_5_6
  have h7 := mono_M52_5_7
  have h8 := mono_M52_5_8
  have h9 := mono_M52_5_9
  simp only [Bool.and_eq_true, beq_iff_eq] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  refine ⟨?_, ?_⟩
  · show (H52_5_0 ++ H52_5_1 ++ H52_5_2 ++ H52_5_3 ++ H52_5_4 ++ H52_5_5 ++ H52_5_6 ++ H52_5_7 ++ H52_5_8 ++ H52_5_9).all _ = true
    simp only [List.all_append, h0.1, h1.1, h2.1, h3.1, h4.1, h5.1, h6.1, h7.1, h8.1, h9.1, Bool.and_self]
  · show (H52_5_0 ++ H52_5_1 ++ H52_5_2 ++ H52_5_3 ++ H52_5_4 ++ H52_5_5 ++ H52_5_6 ++ H52_5_7 ++ H52_5_8 ++ H52_5_9).map _ = M52_5_0 ++ M52_5_1 ++ M52_5_2 ++ M52_5_3 ++ M52_5_4 ++ M52_5_5 ++ M52_5_6 ++ M52_5_7 ++ M52_5_8 ++ M52_5_9
    simp only [List.map_append, h0.2, h1.2, h2.2, h3.2, h4.2, h5.2, h6.2, h7.2, h8.2, h9.2]

theorem checks52_0 : (M52 0).all (checkAll 2 mem52 0) = true := by decide +kernel

theorem ck_M52_1_0 : M52_1_0.all (checkAll 2 mem52 1) = true := by decide +kernel
theorem checks52_1 : (M52 1).all (checkAll 2 mem52 1) = true := ck_M52_1_0

theorem ck_M52_2_0 : M52_2_0.all (checkAll 2 mem52 2) = true := by decide +kernel
theorem checks52_2 : (M52 2).all (checkAll 2 mem52 2) = true := ck_M52_2_0

theorem ck_M52_3_0 : M52_3_0.all (checkAll 2 mem52 3) = true := by decide +kernel
theorem checks52_3 : (M52 3).all (checkAll 2 mem52 3) = true := ck_M52_3_0

theorem ck_M52_4_0 : M52_4_0.all (checkAll 2 mem52 4) = true := by decide +kernel
theorem ck_M52_4_1 : M52_4_1.all (checkAll 2 mem52 4) = true := by decide +kernel
theorem ck_M52_4_2 : M52_4_2.all (checkAll 2 mem52 4) = true := by decide +kernel
theorem checks52_4 : (M52 4).all (checkAll 2 mem52 4) = true := by
  show (M52_4_0 ++ M52_4_1 ++ M52_4_2).all _ = true
  simp only [List.all_append, ck_M52_4_0, ck_M52_4_1, ck_M52_4_2, Bool.and_self]

theorem ck_M52_5_0 : M52_5_0.all (checkAll 2 mem52 5) = true := by decide +kernel
theorem ck_M52_5_1 : M52_5_1.all (checkAll 2 mem52 5) = true := by decide +kernel
theorem ck_M52_5_2 : M52_5_2.all (checkAll 2 mem52 5) = true := by decide +kernel
theorem ck_M52_5_3 : M52_5_3.all (checkAll 2 mem52 5) = true := by decide +kernel
theorem ck_M52_5_4 : M52_5_4.all (checkAll 2 mem52 5) = true := by decide +kernel
theorem ck_M52_5_5 : M52_5_5.all (checkAll 2 mem52 5) = true := by decide +kernel
theorem ck_M52_5_6 : M52_5_6.all (checkAll 2 mem52 5) = true := by decide +kernel
theorem ck_M52_5_7 : M52_5_7.all (checkAll 2 mem52 5) = true := by decide +kernel
theorem ck_M52_5_8 : M52_5_8.all (checkAll 2 mem52 5) = true := by decide +kernel
theorem ck_M52_5_9 : M52_5_9.all (checkAll 2 mem52 5) = true := by decide +kernel
theorem checks52_5 : (M52 5).all (checkAll 2 mem52 5) = true := by
  show (M52_5_0 ++ M52_5_1 ++ M52_5_2 ++ M52_5_3 ++ M52_5_4 ++ M52_5_5 ++ M52_5_6 ++ M52_5_7 ++ M52_5_8 ++ M52_5_9).all _ = true
  simp only [List.all_append, ck_M52_5_0, ck_M52_5_1, ck_M52_5_2, ck_M52_5_3, ck_M52_5_4, ck_M52_5_5, ck_M52_5_6, ck_M52_5_7, ck_M52_5_8, ck_M52_5_9, Bool.and_self]

theorem checks52 : ∀ k, (M52 k).all (checkAll 2 mem52 k) = true
  | 0 => checks52_0
  | 1 => checks52_1
  | 2 => checks52_2
  | 3 => checks52_3
  | 4 => checks52_4
  | 5 => checks52_5
  | _+6 => rfl

/-- The model predicate. -/
def P52 (k : Nat) (a : List Nat) : Prop := strip a ∈ M52 k

/-- **Non-vacuity.**  The monomial model satisfies the corrected hypotheses `Facts 2`. -/
theorem facts52 : Facts 2 P52 := facts_of_checks mem52_sound checks52

theorem vchecks52 : ∀ k, (M52 k).all (vcheck M52 k) = true
  | 0 => by decide +kernel
  | 1 => by decide +kernel
  | 2 => by decide +kernel
  | 3 => by decide +kernel
  | 4 => by decide +kernel
  | 5 => by decide +kernel
  | _+6 => rfl

theorem vmono52 : ∀ e, e ≤ 4 → (M52 e).all (fun b => (M52 4).contains b) = true
  | 0, _ => by decide +kernel
  | 1, _ => by decide +kernel
  | 2, _ => by decide +kernel
  | 3, _ => by decide +kernel
  | 4, _ => by decide +kernel
  | _+5, h => absurd h (by omega)

/-- **Non-vacuity of rule V.**  The monomial model also satisfies `VFacts`. -/
theorem vfacts52 : VFacts P52 := vfacts_of_checks vchecks52 vmono52

end LS
