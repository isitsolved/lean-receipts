import Mathlib.LinearAlgebra.Alternating.Basic
import Physics.Dimension.Fields

section
/-! Multilinearity is checked before the signed average. A curvature
factor owns its two slots; the determinant ignores those slots, so their
product is linear in each carrier argument without a geometric premise. -/

namespace FieldTheory.Cartan.HigherNaturality

open FieldTheory.Cartan.HigherDimensionWitness
open scoped BigOperators
noncomputable section

variable {I E : Type*} [Fintype I] [decI : DecidableEq I]
  [AddCommGroup E] [Module ℝ E]

/-- A function uses each slot in S linearly and is independent of the
other slots. This records exactly the disjoint carrier-slot accounting. -/
private structure Slots (S : Set I) (f : (I → E) → ℝ) : Prop where
  add : ∀ x i, i ∈ S → ∀ u v,
    f (Function.update x i (u + v)) = f (Function.update x i u) + f (Function.update x i v)
  smul : ∀ x i, i ∈ S → ∀ c : ℝ, ∀ u,
    f (Function.update x i (c • u)) = c * f (Function.update x i u)
  skip : ∀ x i, i ∉ S → ∀ u, f (Function.update x i u) = f x

omit [Fintype I] in
private theorem slots_mul {S T : Set I} {f g : (I → E) → ℝ}
    (hf : Slots S f) (hg : Slots T g) (hST : Disjoint S T) :
    Slots (S ∪ T) (fun x => f x * g x) := by
  classical
  have h₁ (i : I) (hi : i ∈ S) : i ∉ T := fun hj => Set.disjoint_left.mp hST hi hj
  have h₂ (i : I) (hi : i ∈ T) : i ∉ S := fun hj => Set.disjoint_left.mp hST hj hi
  constructor
  · intro x i hi u v
    rcases hi with hi | hi
    · simp only [hg.skip x i (h₁ i hi), hf.add x i hi, add_mul]
    · simp only [hf.skip x i (h₂ i hi), hg.add x i hi, mul_add]
  · intro x i hi c u
    rcases hi with hi | hi
    · simp only [hg.skip x i (h₁ i hi), hf.smul x i hi, mul_assoc]
    · simp only [hf.skip x i (h₂ i hi), hg.smul x i hi]
      ring
  · intro x i hi u
    simp only [hf.skip x i (fun hi' => hi (Or.inl hi')) u,
      hg.skip x i (fun hi' => hi (Or.inr hi')) u]

private def slots_full {S : Set I} {f : (I → E) → ℝ} (h : Slots S f)
    (all : ∀ i, i ∈ S) : MultilinearMap ℝ (fun _ : I => E) ℝ where
  toFun := f
  map_update_add' := by
    intro d x i u v
    have hd : d = decI := Subsingleton.elim _ _
    subst d
    exact h.add x i (all i) u v
  map_update_smul' := by
    intro d x i c u
    have hd : d = decI := Subsingleton.elim _ _
    subst d
    exact h.smul x i (all i) c u

abbrev IntVec (I : Type*) := Option I → ℝ
abbrev IntBiv (I : Type*) := Rows (Option I)

def rowData (h : E →ₗ[ℝ] IntVec I) (probe : IntVec I) (x : I → E) : IntBiv I :=
  Matrix.of (fun k => k.elim probe (fun i => h (x i)))

private def painted (h : E →ₗ[ℝ] IntVec I) (probe : IntVec I)
    (fixed : I → Option (IntVec I)) (x : I → E) : IntBiv I :=
  Matrix.of (fun k => k.elim probe (fun i => (fixed i).getD (h (x i))))

omit [Fintype I] in
private theorem paint_free_update (h : E →ₗ[ℝ] IntVec I) (probe : IntVec I)
    (fixed : I → Option (IntVec I)) (x : I → E) (i : I) (hi : fixed i = none) (u : E) :
    painted h probe fixed (Function.update x i u) =
      (painted h probe fixed x).updateRow (some i) (h u) := by
  ext k a
  cases k with
  | none => rfl
  | some k =>
    by_cases he : k = i
    · subst k
      simp [painted, hi]
    · simp [painted, he, Matrix.updateRow_ne]

omit [Fintype I] in
private theorem paint_skip_update (h : E →ₗ[ℝ] IntVec I) (probe : IntVec I)
    (fixed : I → Option (IntVec I)) (x : I → E) (i : I) (hi : fixed i ≠ none) (u : E) :
    painted h probe fixed (Function.update x i u) = painted h probe fixed x := by
  ext k a
  cases k with
  | none => rfl
  | some k =>
    by_cases he : k = i
    · subst k
      cases hfix : fixed i
      · contradiction
      · simp [painted, hfix]
    · simp [painted, he]

private theorem det_slots (h : E →ₗ[ℝ] IntVec I) (probe : IntVec I)
    (fixed : I → Option (IntVec I)) :
    Slots {i | fixed i = none} (fun x => (painted h probe fixed x).det) := by
  constructor
  · intro x i hi u v
    simp only [paint_free_update h probe fixed x i hi, map_add, Matrix.det_updateRow_add]
  · intro x i hi c u
    simp only [paint_free_update h probe fixed x i hi, map_smul, Matrix.det_updateRow_smul]
  · intro x i hi u
    rw [paint_skip_update h probe fixed x i hi u]

omit [Fintype I] in
private theorem pair_slots (K : E →ₗ[ℝ] E →ₗ[ℝ] IntBiv I) (a b : Option I)
    (i j : I) (hij : i ≠ j) :
    Slots {s | s = i ∨ s = j} (fun x => K (x i) (x j) a b) := by
  constructor
  · intro x s hs u v
    rcases hs with rfl | rfl
    · simp [Function.update_of_ne (Ne.symm hij)]
    · simp [Function.update_of_ne hij]
  · intro x s hs c u
    rcases hs with rfl | rfl
    · simp [Function.update_of_ne (Ne.symm hij)]
    · simp [Function.update_of_ne hij]
  · intro x s hs u
    have hi : i ≠ s := fun h => hs (Or.inl h.symm)
    have hj : j ≠ s := fun h => hs (Or.inr h.symm)
    simp [Function.update_of_ne hi, Function.update_of_ne hj]

private def pattern (i j : I) (a b : Option I) (s : I) : Option (IntVec I) :=
  if s = j then some (unitRow b) else if s = i then some (unitRow a) else none

omit [Fintype I] in
private theorem pattern_none (i j : I) (a b : Option I) (s : I) :
    pattern i j a b s = none ↔ ¬(s = i ∨ s = j) := by
  unfold pattern
  split_ifs <;> simp_all

omit [Fintype I] in
private theorem paint_pair (h : E →ₗ[ℝ] IntVec I) (probe : IntVec I) (x : I → E)
    (i j : I) (a b : Option I) :
    painted h probe (pattern i j a b) x =
      ((rowData h probe x).updateRow (some i) (unitRow a)).updateRow (some j) (unitRow b) := by
  ext k z
  cases k
  · rfl
  · simp [painted, rowData, Matrix.updateRow_apply, pattern]
    split_ifs <;> simp_all

private def firstSummand (h : E →ₗ[ℝ] IntVec I) (probe : IntVec I)
    (K : E →ₗ[ℝ] E →ₗ[ℝ] IntBiv I) (i j : I) (hij : i ≠ j) (a b : Option I) :
    MultilinearMap ℝ (fun _ : I => E) ℝ :=
  slots_full (slots_mul (pair_slots K a b i j hij) (det_slots h probe (pattern i j a b))
    (Set.disjoint_left.2 (fun s hs ht => (pattern_none i j a b s).mp ht hs)))
    (fun s => by
      by_cases hs : s = i ∨ s = j
      · exact Or.inl hs
      · exact Or.inr ((pattern_none i j a b s).2 hs))

private def firstMulti (h : E →ₗ[ℝ] IntVec I) (probe : IntVec I)
    (K : E →ₗ[ℝ] E →ₗ[ℝ] IntBiv I) (i j : I) (hij : i ≠ j) :
    MultilinearMap ℝ (fun _ : I => E) ℝ :=
  (1 / 2 : ℝ) • ∑ a, ∑ b, firstSummand h probe K i j hij a b

private theorem firstMulti_eval (h : E →ₗ[ℝ] IntVec I) (probe : IntVec I)
    (K : E →ₗ[ℝ] E →ₗ[ℝ] IntBiv I) (i j : I) (hij : i ≠ j) (x : I → E) :
    firstMulti h probe K i j hij x = contractPair (K (x i) (x j)) (rowData h probe x) (some i) (some j) := by
  simp only [firstMulti, smul_apply, sum_apply, smul_eq_mul, contractPair]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  change K (x i) (x j) a b * (painted h probe (pattern i j a b) x).det = _
  rw [paint_pair]

/-- The actual first determinant channel is one alternating multilinear
map for arbitrary coframe and curvature forms, not just on the witness. -/
theorem first_carrier_natural (h : E →ₗ[ℝ] IntVec I) (probe : IntVec I)
    (K : E →ₗ[ℝ] E →ₗ[ℝ] IntBiv I) (i j : I) (hij : i ≠ j) :
    ∃ A : E [⋀^I]→ₗ[ℝ] ℝ, ∀ x,
      firstChannel (rowData h probe x) (fun p q => K (x p) (x q)) i j = A x := by
  let A := (Fintype.card (Equiv.Perm I) : ℝ)⁻¹ •
    (firstMulti h probe K i j hij).alternatization
  refine ⟨A, fun x => ?_⟩
  unfold firstChannel A
  rw [div_eq_mul_inv, mul_comm]
  simp only [AlternatingMap.smul_apply, smul_eq_mul, MultilinearMap.alternatization_apply,
    MultilinearMap.domDomCongr_apply, firstMulti_eval]
  apply congrArg (fun z : ℝ => (Fintype.card (Equiv.Perm I) : ℝ)⁻¹ * z)
  apply Finset.sum_congr rfl
  intro σ _
  apply congrArg (fun X => Equiv.Perm.sign σ •
    contractPair (K (x (σ i)) (x (σ j))) X (some i) (some j))
  ext p q
  cases p <;> rfl

private def pattern₂ (i j k l : I) (a b c d : Option I) (s : I) : Option (IntVec I) :=
  (pattern i j a b s).orElse (fun _ => pattern k l c d s)

omit [Fintype I] in
private theorem pattern₂_none (i j k l : I) (a b c d : Option I) (s : I) :
    pattern₂ i j k l a b c d s = none ↔ ¬((s = i ∨ s = j) ∨ (s = k ∨ s = l)) := by
  unfold pattern₂ pattern
  split_ifs <;> simp_all

omit [Fintype I] in
private theorem paint_two_pairs (h : E →ₗ[ℝ] IntVec I) (probe : IntVec I) (x : I → E)
    (i j k l : I) (a b c d : Option I) :
    painted h probe (pattern₂ i j k l a b c d) x =
      Matrix.updateRow
        (Matrix.updateRow (Matrix.updateRow (Matrix.updateRow (rowData h probe x)
          (some k) (unitRow c)) (some l) (unitRow d)) (some i) (unitRow a)) (some j) (unitRow b) := by
  ext r z
  cases r
  · rfl
  · simp [painted, rowData, Matrix.updateRow_apply, pattern, pattern₂]
    split_ifs <;> simp_all

private def secondSummand (h : E →ₗ[ℝ] IntVec I) (probe : IntVec I)
    (K : E →ₗ[ℝ] E →ₗ[ℝ] IntBiv I) (i j k l : I)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (a b c d : Option I) : MultilinearMap ℝ (fun _ : I => E) ℝ := by
  have hdis : Disjoint {s | s = k ∨ s = l} {s | s = i ∨ s = j} := by
    apply Set.disjoint_left.mpr
    intro s hs ht
    rcases hs with rfl | rfl <;> rcases ht with he | he
    · exact hik he.symm
    · exact hjk he.symm
    · exact hil he.symm
    · exact hjl he.symm
  have mixed := slots_mul (pair_slots K c d k l hkl) (pair_slots K a b i j hij) hdis
  refine slots_full (slots_mul mixed (det_slots h probe (pattern₂ i j k l a b c d)) ?_) ?_
  · apply Set.disjoint_left.mpr
    intro s hs ht
    exact (pattern₂_none i j k l a b c d s).mp ht (hs.elim Or.inr Or.inl)
  · intro s
    by_cases hs : (s = i ∨ s = j) ∨ (s = k ∨ s = l)
    · exact Or.inl (hs.elim Or.inr Or.inl)
    · exact Or.inr ((pattern₂_none i j k l a b c d s).2 hs)

private def secondMulti (h : E →ₗ[ℝ] IntVec I) (probe : IntVec I)
    (K : E →ₗ[ℝ] E →ₗ[ℝ] IntBiv I) (i j k l : I)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    MultilinearMap ℝ (fun _ : I => E) ℝ :=
  (1 / 4 : ℝ) • ∑ c, ∑ d, ∑ a, ∑ b,
    secondSummand h probe K i j k l hij hik hil hjk hjl hkl a b c d

private theorem secondMulti_eval (h : E →ₗ[ℝ] IntVec I) (probe : IntVec I)
    (K : E →ₗ[ℝ] E →ₗ[ℝ] IntBiv I) (i j k l : I)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (x : I → E) :
    secondMulti h probe K i j k l hij hik hil hjk hjl hkl x =
      contractTwo (K (x i) (x j)) (K (x k) (x l)) (rowData h probe x)
        (some i) (some j) (some k) (some l) := by
  simp only [secondMulti, smul_apply, sum_apply, smul_eq_mul, contractTwo, contractPair, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  change (1/4 : ℝ) * ((K (x k) (x l) c d * K (x i) (x j) a b) *
    (painted h probe (pattern₂ i j k l a b c d) x).det) = _
  rw [paint_two_pairs]
  ring

/-- The actual quadratic-curvature determinant channel is alternating
multilinear in every carrier slot, on arbitrary coframe and curvature. -/
theorem second_carrier_natural (h : E →ₗ[ℝ] IntVec I) (probe : IntVec I)
    (K : E →ₗ[ℝ] E →ₗ[ℝ] IntBiv I) (i j k l : I)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    ∃ A : E [⋀^I]→ₗ[ℝ] ℝ, ∀ x,
      secondChannel (rowData h probe x) (fun p q => K (x p) (x q)) i j k l = A x := by
  let A := (Fintype.card (Equiv.Perm I) : ℝ)⁻¹ •
    (secondMulti h probe K i j k l hij hik hil hjk hjl hkl).alternatization
  refine ⟨A, fun x => ?_⟩
  unfold secondChannel A
  rw [div_eq_mul_inv, mul_comm]
  simp only [AlternatingMap.smul_apply, smul_eq_mul, MultilinearMap.alternatization_apply,
    MultilinearMap.domDomCongr_apply, secondMulti_eval]
  apply congrArg (fun z : ℝ => (Fintype.card (Equiv.Perm I) : ℝ)⁻¹ * z)
  apply Finset.sum_congr rfl
  intro σ _
  apply congrArg (fun X => Equiv.Perm.sign σ •
    contractTwo (K (x (σ i)) (x (σ j))) (K (x (σ k)) (x (σ l))) X
      (some i) (some j) (some k) (some l))
  ext p q
  cases p <;> rfl

section Invariance

open scoped Matrix

variable {J : Type*} [Fintype J] [DecidableEq J]

def pushBiv (M : Rows J) : Rows J →ₗ[ℝ] Rows J where
  toFun K := Mᵀ * K * M
  map_add' K L := by simp [mul_add, add_mul]
  map_smul' r K := by simp

private def pairLinear (X : Rows J) (i j : J) : Rows J →ₗ[ℝ] ℝ where
  toFun K := contractPair K X i j
  map_add' K L := by simp [contractPair, add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' r K := contract_smul r K X i j

private theorem wedge_basis (K : Rows J) (hK : ∀ a b, K a b = -K b a) :
    (1 / 2 : ℝ) • (∑ a, ∑ b, K a b • wedge (unitRow a) (unitRow b)) = K := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, wedge, Matrix.of_apply,
    unitRow, Pi.single_apply, mul_sub, mul_ite, mul_one, mul_zero,
    Finset.sum_sub_distrib]
  have plain :
      (∑ a : J, ∑ b : J, if j = b then if i = a then K a b else 0 else 0) = K i j := by simp
  have cross :
      (∑ a : J, ∑ b : J, if j = a then if i = b then K a b else 0 else 0) = K j i := by
    rw [Finset.sum_comm]
    simp
  rw [plain, cross, hK j i]
  ring

private theorem wedge_push (M : Rows J) (u v : Vector J) :
    pushBiv M (wedge u v) = wedge (u ᵥ* M) (v ᵥ* M) := by
  ext a b
  change (Mᵀ * wedge u v * M) a b = _
  simp only [Matrix.mul_apply, Matrix.transpose_apply, wedge, Matrix.of_apply, Matrix.vecMul,
    dotProduct, Finset.sum_mul, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
  have re (u v : Vector J) :
      (∑ c : J, ∑ d : J, M d a * (u d * v c) * M c b) =
      ∑ c : J, ∑ d : J, u d * M d a * (v c * M c b) := by
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro d _
    ring
  simp_rw [sub_mul, Finset.sum_mul, Finset.sum_sub_distrib]
  rw [re, re]

/-- A determinant-one internal transformation leaves every skew-pair
contraction invariant. In fact the general multiplier is det(M). -/
theorem contractPair_transport (M X K : Rows J) (hK : ∀ a b, K a b = -K b a)
    (i j : J) (hij : i ≠ j) :
    contractPair (pushBiv M K) (X * M) i j = M.det * contractPair K X i j := by
  change pairLinear (X * M) i j (pushBiv M K) = M.det * pairLinear X i j K
  conv_lhs => rw [← wedge_basis K hK]
  conv_rhs => rw [← wedge_basis K hK]
  simp only [map_smul, map_sum, smul_eq_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  change (1/2 : ℝ) * (K a b * contractPair (pushBiv M (wedge (unitRow a) (unitRow b))) (X * M) i j) =
      M.det * ((1/2 : ℝ) * (K a b * contractPair (wedge (unitRow a) (unitRow b)) X i j))
  rw [wedge_push, contract_wedge _ _ _ hij, contract_wedge _ _ _ hij, ← Matrix.updateRow_mul,
    ← Matrix.updateRow_mul, Matrix.det_mul]
  ring

private def outerLinear (X K : Rows J) (i j k l : J) : Rows J →ₗ[ℝ] ℝ where
  toFun L := contractTwo K L X i j k l
  map_add' L Q := by simp [contractTwo, add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' c L := by
    unfold contractTwo
    simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, RingHom.id_apply]
    ring

omit [Fintype J] in
private theorem four_updates (X : Rows J) (i j k l : J)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (u v w z : Vector J) :
    (((X.updateRow k w).updateRow l z).updateRow i u).updateRow j v =
      (((X.updateRow i u).updateRow j v).updateRow k w).updateRow l z := by
  rw [Matrix.updateRow_comm (X.updateRow k w) (Ne.symm hil),
    Matrix.updateRow_comm X (Ne.symm hik),
    Matrix.updateRow_comm ((X.updateRow i u).updateRow k w) (Ne.symm hjl),
    Matrix.updateRow_comm (X.updateRow i u) (Ne.symm hjk)]

omit [DecidableEq J] in
private theorem sum_swap_block (f : J → J → J → J → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc
    _ = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = ∑ c, ∑ a, ∑ b, ∑ d, f a b c d := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d := by
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c _
      rw [Finset.sum_comm]

private theorem contractTwo_flip (X K L : Rows J) (i j k l : J)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    contractTwo K L X i j k l = contractTwo L K X k l i j := by
  simp only [contractTwo, contractPair, Finset.mul_sum]
  rw [sum_swap_block]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  rw [four_updates X i j k l hik hil hjk hjl]
  ring

private theorem outer_wedge (X K : Rows J) (i j k l : J)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (u v : Vector J) :
    contractTwo K (wedge u v) X i j k l = contractPair K ((X.updateRow k u).updateRow l v) i j := by
  rw [contractTwo_flip X K _ i j k l hik hil hjk hjl]
  unfold contractTwo
  simp only [contract_wedge _ _ _ hkl]
  unfold contractPair
  apply congrArg (fun z : ℝ => (1/2 : ℝ) * z)
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [four_updates X k l i j (Ne.symm hik) (Ne.symm hjk) (Ne.symm hil) (Ne.symm hjl)]

/-- Both disjoint pairs push through the same determinant; the response
has exactly one factor det(M), not a factor for each curvature. -/
theorem contractTwo_transport (M X K L : Rows J)
    (hk : ∀ a b, K a b = -K b a) (hl : ∀ a b, L a b = -L b a)
    (i j k l : J) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    contractTwo (pushBiv M K) (pushBiv M L) (X * M) i j k l =
      M.det * contractTwo K L X i j k l := by
  change outerLinear (X * M) (pushBiv M K) i j k l (pushBiv M L) =
    M.det * outerLinear X K i j k l L
  conv_lhs => rw [← wedge_basis L hl]
  conv_rhs => rw [← wedge_basis L hl]
  simp only [map_smul, map_sum, smul_eq_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  change (1/2 : ℝ) * (L a b * contractTwo (pushBiv M K) (pushBiv M (wedge (unitRow a) (unitRow b)))
      (X * M) i j k l) =
    M.det * ((1/2 : ℝ) * (L a b * contractTwo K (wedge (unitRow a) (unitRow b)) X i j k l))
  rw [wedge_push, outer_wedge _ _ i j k l hik hil hjk hjl hkl, ← Matrix.updateRow_mul,
    ← Matrix.updateRow_mul, contractPair_transport _ _ _ hk i j hij,
    outer_wedge _ _ i j k l hik hil hjk hjl hkl]
  ring

end Invariance

section ProperChannels

private def reordered (X : IntBiv I) (σ : Equiv.Perm I) : IntBiv I :=
  Matrix.of (fun p => X (σ.optionCongr p))

omit decI in
private theorem reordered_mul (X M : IntBiv I) (σ : Equiv.Perm I) :
    reordered (X * M) σ = reordered X σ * M := by
  ext i j
  simp [reordered, Matrix.mul_apply]

/-- The explicit first channel transports every internal slot, including
its output test vector, by the determinant-one matrix. -/
theorem first_internal_proper (M X : IntBiv I) (hM : M.det = 1)
    (K : I → I → IntBiv I) (hK : ∀ i j a b, K i j a b = -K i j b a)
    (i j : I) (hij : i ≠ j) :
    firstChannel (X * M) (fun p q => pushBiv M (K p q)) i j = firstChannel X K i j := by
  unfold firstChannel
  apply congrArg (fun z : ℝ => z / (Fintype.card (Equiv.Perm I) : ℝ))
  apply Finset.sum_congr rfl
  intro σ _
  apply congrArg (fun z : ℝ => Equiv.Perm.sign σ • z)
  change contractPair (pushBiv M (K (σ i) (σ j))) (reordered (X * M) σ) (some i) (some j) =
    contractPair (K (σ i) (σ j)) (reordered X σ) (some i) (some j)
  rw [reordered_mul, contractPair_transport _ _ _ (hK (σ i) (σ j)) _ _ (fun h => hij (Option.some.inj h)),
    hM, one_mul]

/-- The second channel transforms by that same single determinant
multiplier. Thus both individual channels and their difference satisfy
the proper internal invariance condition. -/
theorem second_internal_proper (M X : IntBiv I) (hM : M.det = 1)
    (K : I → I → IntBiv I) (hK : ∀ i j a b, K i j a b = -K i j b a)
    (i j k l : I) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    secondChannel (X * M) (fun p q => pushBiv M (K p q)) i j k l =
      secondChannel X K i j k l := by
  unfold secondChannel
  apply congrArg (fun z : ℝ => z / (Fintype.card (Equiv.Perm I) : ℝ))
  apply Finset.sum_congr rfl
  intro σ _
  apply congrArg (fun z : ℝ => Equiv.Perm.sign σ • z)
  change contractTwo (pushBiv M (K (σ i) (σ j))) (pushBiv M (K (σ k) (σ l)))
    (reordered (X * M) σ) (some i) (some j) (some k) (some l) =
    contractTwo (K (σ i) (σ j)) (K (σ k) (σ l)) (reordered X σ) (some i) (some j) (some k) (some l)
  rw [reordered_mul, contractTwo_transport _ _ _ _ (hK (σ i) (σ j)) (hK (σ k) (σ l))
    _ _ _ _ (fun h => hij (Option.some.inj h)) (fun h => hik (Option.some.inj h))
    (fun h => hil (Option.some.inj h)) (fun h => hjk (Option.some.inj h))
    (fun h => hjl (Option.some.inj h)) (fun h => hkl (Option.some.inj h)), hM, one_mul]

end ProperChannels

section Torsion

open scoped Matrix

private def wedgeProbe (v : IntVec I) : IntVec I →ₗ[ℝ] IntBiv I where
  toFun u := wedge u v
  map_add' u u' := by ext a b; simp [wedge, mul_add, add_mul]; ring
  map_smul' c u := by ext a b; simp [wedge]; ring

private def torsionInBiv (v : IntVec I) (T : E →ₗ[ℝ] E →ₗ[ℝ] IntVec I) :
    E →ₗ[ℝ] E →ₗ[ℝ] IntBiv I where
  toFun x := (wedgeProbe v).comp (T x)
  map_add' x y := by
    ext z a b
    simp [LinearMap.comp_apply, map_add]
  map_smul' c x := by
    ext z a b
    simp [LinearMap.comp_apply, map_smul]

/-- Pair the two output indices with probes u and v. The torsion factor
fills one row and the second probe fills the other row of the pair. -/
def torsionChannel (X : IntBiv I) (v : IntVec I) (T : I → I → IntVec I) (i j : I) : ℝ :=
  firstChannel X (fun p q => wedge (T p q) v) i j

theorem torsion_carrier_natural (h : E →ₗ[ℝ] IntVec I) (u v : IntVec I)
    (T : E →ₗ[ℝ] E →ₗ[ℝ] IntVec I) (i j : I) (hij : i ≠ j) :
    ∃ A : E [⋀^I]→ₗ[ℝ] ℝ, ∀ x,
      torsionChannel (rowData h u x) v (fun p q => T (x p) (x q)) i j = A x :=
  first_carrier_natural h u (torsionInBiv v T) i j hij

theorem torsion_internal_proper (M X : IntBiv I) (hM : M.det = 1)
    (v : IntVec I) (T : I → I → IntVec I) (i j : I) (hij : i ≠ j) :
    torsionChannel (X * M) (v ᵥ* M) (fun p q => T p q ᵥ* M) i j =
      torsionChannel X v T i j := by
  simpa only [torsionChannel, wedge_push] using
    first_internal_proper M X hM (fun p q => wedge (T p q) v)
      (fun p q a b => by simp [wedge]; ring) i j hij

omit [Fintype I] in
private theorem reordered_update_none (X : IntBiv I) (σ : Equiv.Perm I) (u : IntVec I) :
    reordered (X.updateRow none u) σ = (reordered X σ).updateRow none u := by
  ext k a
  cases k <;> simp [reordered, Matrix.updateRow_apply]

private theorem probe_flip_det (X : IntBiv I) (i j : I)
    (u v t : IntVec I) :
    (((X.updateRow none u).updateRow (some i) t).updateRow (some j) v).det =
    -(((X.updateRow none v).updateRow (some i) t).updateRow (some j) u).det := by
  let A := Matrix.detRowAlternating (n := Option I) (R := ℝ)
  let L := ((X.updateRow none v).updateRow (some i) t).updateRow (some j) u
  let R := ((X.updateRow none u).updateRow (some i) t).updateRow (some j) v
  let f (k : Option I) := L k
  have eqr : f ∘ Equiv.swap none (some j) = fun k => R k := by
    funext k
    cases k with
    | none =>
      change L (Equiv.swap none (some j) none) = R none
      rw [Equiv.swap_apply_left]
      simp [L, R]
    | some k =>
      by_cases hk : k = j
      · subst k
        change L (Equiv.swap none (some j) (some j)) = R (some j)
        rw [Equiv.swap_apply_right]
        simp [L, R]
      · change L (Equiv.swap none (some j) (some k)) = R (some k)
        rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using hk)]
        simp only [L, R, Matrix.updateRow_ne (fun he => hk (Option.some.inj he))]
        by_cases hi : k = i
        · subst k
          simp
        · simp [Matrix.updateRow_ne (fun he => hi (Option.some.inj he))]
  change A (fun k => R k) = -A f
  rw [← eqr]
  exact A.map_swap f (by simp)

/-- The two probes recover a bivector row, not an arbitrary two-index
output: its value changes sign under exchange. -/
theorem torsion_probe_skew (X : IntBiv I) (u v : IntVec I)
    (T : I → I → IntVec I) (i j : I) (hij : i ≠ j) :
    torsionChannel (X.updateRow none u) v T i j = -torsionChannel (X.updateRow none v) u T i j := by
  unfold torsionChannel firstChannel
  rw [← neg_div]
  apply congrArg (fun z : ℝ => z / (Fintype.card (Equiv.Perm I) : ℝ))
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  change Equiv.Perm.sign σ • contractPair (wedge (T (σ i) (σ j)) v)
    (reordered (X.updateRow none u) σ) (some i) (some j) =
    -(Equiv.Perm.sign σ • contractPair (wedge (T (σ i) (σ j)) u)
    (reordered (X.updateRow none v) σ) (some i) (some j))
  rw [reordered_update_none, reordered_update_none,
    contract_wedge _ _ _ (fun h => hij (Option.some.inj h)),
    contract_wedge _ _ _ (fun h => hij (Option.some.inj h)),
    probe_flip_det (reordered X σ) i j, smul_neg]

end Torsion

section OriginalCurvature

open scoped Matrix

/-- The coframe wedge is bilinear in the carrier variables; no metric or
inverse coframe is used, so this also applies at singular inputs. -/
def coframeCurvature (h : E →ₗ[ℝ] IntVec I) : E →ₗ[ℝ] E →ₗ[ℝ] IntBiv I where
  toFun u :=
    { toFun := fun v => wedge (h u) (h v)
      map_add' v w := by ext a b; simp [wedge, mul_add, add_mul]; ring
      map_smul' c v := by ext a b; simp [wedge]; ring }
  map_add' u v := by
    ext z a b
    simp [wedge, mul_add, add_mul]
    ring
  map_smul' c u := by
    ext z a b
    simp [wedge]
    ring

/-- Calibration commutes with the actual internal action on the
coframe and curvature. The determinant transports the input tensors,
not merely a presupposed shifted curvature. -/
theorem shift_internal_transport (M X : IntBiv I) (R : I → I → IntBiv I) (i j : I) :
    pushBiv M (R i j - coframeWedge X X i j) =
      pushBiv M (R i j) - coframeWedge (X * M) (X * M) i j := by
  rw [map_sub]
  change _ - pushBiv M (wedge (X (some i)) (X (some j))) =
    _ - wedge ((X * M) (some i)) ((X * M) (some j))
  rw [wedge_push]
  rfl

/-- The two actual competing vector responses are alternating and
carrier-natural on the original coframe and curvature, not only once
the scalar witness is known. -/
theorem difference_carrier_natural
    (h : E →ₗ[ℝ] IntVec I) (probe : IntVec I)
    (R : E →ₗ[ℝ] E →ₗ[ℝ] IntBiv I) (i j k l : I)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    ∃ A : E [⋀^I]→ₗ[ℝ] ℝ, ∀ x,
      let X := rowData h probe x
      let K := (fun p q => R (x p) (x q)) - coframeWedge X X
      firstChannel X K i j - secondChannel X K i j k l = A x := by
  let K := R - coframeCurvature h
  obtain ⟨A, hA⟩ := first_carrier_natural h probe K i j hij
  obtain ⟨B, hB⟩ := second_carrier_natural h probe K i j k l hij hik hil hjk hjl hkl
  refine ⟨A-B, fun x => ?_⟩
  dsimp only
  change firstChannel (rowData h probe x) (fun p q => K (x p) (x q)) i j -
    secondChannel (rowData h probe x) (fun p q => K (x p) (x q)) i j k l = _
  rw [hA, hB]
  rfl

end OriginalCurvature

end
end FieldTheory.Cartan.HigherNaturality
end
