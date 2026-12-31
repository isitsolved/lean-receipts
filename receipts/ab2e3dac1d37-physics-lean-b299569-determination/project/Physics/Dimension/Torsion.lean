import Mathlib.Logic.Equiv.Fin.Basic
import Physics.Dimension.Naturality
import Physics.Frame.Planes

section
/-! Reduce the alternating determinant torsion test to one ordered-pair
sum. The permutation count drops out by transitivity on the two slots. -/

namespace FieldTheory.Cartan.HigherTorsionDetection

open FieldTheory.Cartan.HigherDimensionWitness FieldTheory.Cartan.HigherNaturality
open scoped BigOperators

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

private def relabel (X : IntBiv I) (σ : Equiv.Perm I) : IntBiv I :=
  Matrix.of (fun p => X (σ.optionCongr p))

private theorem relabel_det (X : IntBiv I) (σ : Equiv.Perm I) :
    (relabel X σ).det = Equiv.Perm.sign σ • X.det := by
  let f (p : Option I) := X p
  let A := Matrix.detRowAlternating (n := Option I) (R := ℝ)
  change A (f ∘ σ.optionCongr) = Equiv.Perm.sign σ • A f
  rw [A.map_perm, Equiv.optionCongr_sign]

omit [Fintype I] in
private theorem relabel_update (X : IntBiv I) (σ : Equiv.Perm I) (i : I) (u : IntVec I) :
    (relabel X σ).updateRow (some i) u = relabel (X.updateRow (some (σ i)) u) σ := by
  ext p a
  cases p with
  | none => rfl
  | some j =>
    by_cases hj : j = i
    · subst j
      simp [relabel]
    · have hji : σ j ≠ σ i := fun h => hj (σ.injective h)
      simp [relabel, Matrix.updateRow_ne (fun h => hj (Option.some.inj h)),
        Matrix.updateRow_ne (fun h => hji (Option.some.inj h))]

omit [Fintype I] in
private theorem two_point_move (i j a b : I) (hij : i ≠ j) (hab : a ≠ b) :
    ∃ τ : Equiv.Perm I, τ i = a ∧ τ j = b := by
  let τ₁ := Equiv.swap i a
  let y := τ₁ j
  have h₁ : τ₁ i = a := Equiv.swap_apply_left _ _
  have hy : y ≠ a := fun h => hij ((τ₁.injective (h₁.trans h.symm)))
  let τ₂ := Equiv.swap y b
  refine ⟨τ₂ * τ₁, ?_, ?_⟩
  · change τ₂ (τ₁ i) = a
    rw [h₁, Equiv.swap_apply_of_ne_of_ne hy.symm hab]
  · change τ₂ y = b
    exact Equiv.swap_apply_left _ _

private theorem sum_pair_zero (f : I → I → ℝ) (fd : ∀ a, f a a = 0)
    (i j : I) (hij : i ≠ j)
    (hf : ∑ σ : Equiv.Perm I, f (σ i) (σ j) = 0) :
    ∑ a, ∑ b, f a b = 0 := by
  have one (a b : I) : ∑ σ : Equiv.Perm I, f (σ a) (σ b) = 0 := by
    by_cases hab : a = b
    · subst b
      simp [fd]
    · obtain ⟨τ,hτi,hτj⟩ := two_point_move i j a b hij hab
      rw [← hτi, ← hτj]
      have he := Equiv.sum_comp (Equiv.mulRight τ) (fun σ : Equiv.Perm I => f (σ i) (σ j))
      exact he.trans hf
  have hz : (∑ a, ∑ b, ∑ σ : Equiv.Perm I, f (σ a) (σ b)) = 0 := by simp [one]
  have hc : (∑ a, ∑ b, ∑ σ : Equiv.Perm I, f (σ a) (σ b)) =
      (Fintype.card (Equiv.Perm I) : ℝ) * ∑ a, ∑ b, f a b := by
    calc
      _ = ∑ a, ∑ σ : Equiv.Perm I, ∑ b, f (σ a) (σ b) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_comm]
      _ = ∑ σ : Equiv.Perm I, ∑ a, ∑ b, f (σ a) (σ b) := Finset.sum_comm
      _ = _ := by
        have h (σ : Equiv.Perm I) : (∑ a, ∑ b, f (σ a) (σ b)) = ∑ a, ∑ b, f a b := by
          calc
            _ = ∑ a, ∑ b, f (σ a) b := by
              apply Finset.sum_congr rfl
              intro a _
              exact Equiv.sum_comp σ (f (σ a))
            _ = _ := Equiv.sum_comp σ (fun a => ∑ b, f a b)
        simp [h]
  rw [hc] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast
    (Fintype.card_ne_zero : Fintype.card (Equiv.Perm I) ≠ 0))

/-- Replacing the two rows directly is exactly the sign-cancelled
individual summand of the natural torsion channel. -/
def torsionTerm (X : IntBiv I) (v : IntVec I) (T : I → I → IntVec I) (a b : I) : ℝ :=
  if a = b then 0 else
    (((X.updateRow (some a) (T a b)).updateRow (some b) v)).det

theorem torsion_sum_zero (X : IntBiv I) (v : IntVec I) (T : I → I → IntVec I)
    (i j : I) (hij : i ≠ j)
    (hz : torsionChannel X v T i j = 0) :
    ∑ a, ∑ b, torsionTerm X v T a b = 0 := by
  apply sum_pair_zero _ (fun a => by simp [torsionTerm]) i j hij
  unfold torsionChannel firstChannel at hz
  change (∑ σ : Equiv.Perm I, Equiv.Perm.sign σ • contractPair
    (wedge (T (σ i) (σ j)) v) (relabel X σ) (some i) (some j)) /
      (Fintype.card (Equiv.Perm I) : ℝ) = 0 at hz
  have term (σ : Equiv.Perm I) :
      Equiv.Perm.sign σ • contractPair (wedge (T (σ i) (σ j)) v)
        (relabel X σ) (some i) (some j) = torsionTerm X v T (σ i) (σ j) := by
    rw [contract_wedge _ _ _ (fun h => hij (Option.some.inj h)),
      relabel_update, relabel_update, relabel_det, smul_smul]
    simp [torsionTerm, hij]
  have he : (∑ σ : Equiv.Perm I, torsionTerm X v T (σ i) (σ j)) /
      (Fintype.card (Equiv.Perm I) : ℝ) = 0 := by
    simpa only [term] using hz
  exact (div_eq_zero_iff.mp he).resolve_right (by exact_mod_cast
    (Fintype.card_ne_zero : Fintype.card (Equiv.Perm I) ≠ 0))

omit [Fintype I] in
private theorem basis_row (a : Option I) : (1 : IntBiv I) a = unitRow a := by
  funext b
  simp [Matrix.one_apply, unitRow, Pi.single_apply, eq_comm]

private theorem det_one_update (i : Option I) (u : IntVec I) :
    ((1 : IntBiv I).updateRow i u).det = u i := by
  have he : ∑ j, u j • (1 : IntBiv I) j = u := by
    funext a
    simp [basis_row, unitRow, Pi.single_apply, mul_ite]
  conv_lhs => rw [← he]
  rw [Matrix.det_updateRow_sum, Matrix.det_one, smul_eq_mul, mul_one]

private theorem swap_det (X : IntBiv I) {i j : Option I} (hij : i ≠ j) :
    (Matrix.of (fun p => X (Equiv.swap i j p))).det = -X.det := by
  let f (p : Option I) := X p
  let A := Matrix.detRowAlternating (n := Option I) (R := ℝ)
  change A (f ∘ Equiv.swap i j) = -A f
  exact A.map_swap f hij

private theorem row_swap (X : IntBiv I) {i j : Option I} (hij : i ≠ j)
    (u v : IntVec I) :
    ((X.updateRow j u).updateRow i v).det = -((X.updateRow i u).updateRow j v).det := by
  let A := (X.updateRow i u).updateRow j v
  have tt : Matrix.of (fun p => A (Equiv.swap i j p)) =
      (X.updateRow j u).updateRow i v := by
    ext p c
    by_cases hi : p = i
    · subst p
      simp [A]
    by_cases hj : p = j
    · subst p
      simp [A, Matrix.updateRow_ne (Ne.symm hij), Matrix.updateRow_ne hij]
    simp [A, Equiv.swap_apply_of_ne_of_ne hi hj, Matrix.updateRow_ne hi, Matrix.updateRow_ne hj]
  rw [← tt, swap_det _ hij]

private theorem torsionTerm_symm (X : IntBiv I) (v : IntVec I) (T : I → I → IntVec I)
    (hs : ∀ i j, T i j = -T j i) (i j : I) :
    torsionTerm X v T i j = torsionTerm X v T j i := by
  by_cases hij : i = j
  · subst j
    rfl
  simp only [torsionTerm, ite_eq_right hij, ite_eq_right (Ne.symm hij)]
  have hji : (some i : Option I) ≠ some j := fun h => hij (Option.some.inj h)
  rw [hs j i, row_swap X hji]
  simp_rw [Matrix.updateRow_comm X hji]
  rw [show -T i j = (-1 : ℝ) • T i j by simp, Matrix.det_updateRow_smul]
  ring

private theorem trace_read (T : I → I → IntVec I)
    (hs : ∀ i j, T i j = -T j i) (b : I) (i j : I) :
    torsionTerm (1 : IntBiv I) (unitRow (some b)) T i j =
      (if j = b then if i = b then 0 else T i b (some i) else 0) +
      (if i = b then if j = b then 0 else T j b (some j) else 0) := by
  by_cases hij : i = j
  · subst j
    by_cases hi : i = b <;> simp [torsionTerm, hi]
  by_cases hj : j = b
  · subst j
    have h : ((1 : IntBiv I).updateRow (some i) (T i b)).updateRow (some b) (unitRow (some b)) =
        (1 : IntBiv I).updateRow (some i) (T i b) := by
      conv_rhs => rw [← Matrix.updateRow_eq_self ((1 : IntBiv I).updateRow (some i) (T i b)) (some b)]
      congr 1
      rw [Matrix.updateRow_ne (fun he => hij (Option.some.inj he).symm), basis_row]
    simp [torsionTerm, hij, h, det_one_update]
  by_cases hi : i = b
  · subst i
    rw [torsionTerm_symm (1 : IntBiv I) (unitRow (some b)) T hs b j]
    have h : ((1 : IntBiv I).updateRow (some j) (T j b)).updateRow (some b) (unitRow (some b)) =
        (1 : IntBiv I).updateRow (some j) (T j b) := by
      conv_rhs => rw [← Matrix.updateRow_eq_self ((1 : IntBiv I).updateRow (some j) (T j b)) (some b)]
      congr 1
      rw [Matrix.updateRow_ne (fun he => hj (Option.some.inj he).symm), basis_row]
    simp [torsionTerm, hj, h, det_one_update]
  have h0 : (((1 : IntBiv I).updateRow (some i) (T i j)).updateRow (some j) (unitRow (some b))).det = 0 := by
    apply Matrix.det_zero_of_row_eq (i := some j) (j := some b) (fun he => hj (Option.some.inj he))
    rw [Matrix.updateRow_self, Matrix.updateRow_ne (fun he => hj (Option.some.inj he).symm),
      Matrix.updateRow_ne (fun he => hi (Option.some.inj he).symm), basis_row]
  simp [torsionTerm, hij, hi, hj, h0]

/-- At the missing time row, the mixed output is the exact spatial trace
of torsion (the doubled factor is from the two orders of each pair). -/
theorem spatial_trace_readout (T : I → I → IntVec I)
    (hs : ∀ i j, T i j = -T j i) (b : I) :
    (∑ i, ∑ j, torsionTerm (1 : IntBiv I) (unitRow (some b)) T i j) =
      2 * ∑ i, T i b (some i) := by
  have hh : T b b (some b) = 0 := by
    have h := congrFun (hs b b) (some b)
    change _ = -_ at h
    linarith
  have row (i : I) : (if i = b then 0 else T i b (some i)) = T i b (some i) := by
    by_cases hi : i = b
    · subst i
      simp [hh]
    · simp [hi]
  simp only [trace_read T hs, row, Finset.sum_add_distrib]
  have mem : (∑ i : I, ∑ j : I, if i = b then T j b (some j) else 0) =
      ∑ i, T i b (some i) := by
    rw [Finset.sum_comm]
    simp
  rw [mem]
  simp
  ring

def coordinateProbe (a : Option I) : IntBiv I :=
  (1 : IntBiv I).updateRow none (unitRow a)

private theorem special_offdiag (a b : I) (hab : a ≠ b) (t : IntVec I) :
    (((coordinateProbe (some a)).updateRow (some a) t).updateRow (some b) (unitRow (some b))).det =
      -t none := by
  let A := ((coordinateProbe (some a)).updateRow (some a) t).updateRow (some b) (unitRow (some b))
  have hm : Matrix.of (fun p => A (Equiv.swap none (some a) p)) =
      (1 : IntBiv I).updateRow none t := by
    ext p q
    cases p with
    | none =>
      change A (Equiv.swap none (some a) none) q = _
      rw [Equiv.swap_apply_left]
      simp [A, Matrix.updateRow_ne (fun h => hab (Option.some.inj h))]
    | some p =>
      by_cases ha : p = a
      · subst p
        change A (Equiv.swap none (some a) (some a)) q = _
        rw [Equiv.swap_apply_right]
        simp [A, coordinateProbe, basis_row]
      · change A (Equiv.swap none (some a) (some p)) q = _
        rw [Equiv.swap_apply_of_ne_of_ne (by simp) (fun h => ha (Option.some.inj h))]
        by_cases hp : p = b
        · subst p
          simp [A, basis_row]
        · simp [A, coordinateProbe, Matrix.updateRow_ne (fun h => hp (Option.some.inj h)),
            Matrix.updateRow_ne (fun h => ha (Option.some.inj h))]
  have hs := swap_det A (i := none) (j := some a) (by simp)
  rw [hm, det_one_update] at hs
  linarith

private theorem offdiag_pair (T : I → I → IntVec I) (hs : ∀ i j, T i j = -T j i)
    (a b : I) (hab : a ≠ b) (i j : I) :
    torsionTerm (coordinateProbe (some a)) (unitRow (some b)) T i j =
      (if i = a then if j = b then -T a b none else 0 else 0) +
      (if i = b then if j = a then -T a b none else 0 else 0) := by
  have row_a (j : I) :
      torsionTerm (coordinateProbe (some a)) (unitRow (some b)) T a j =
        if j = b then -T a b none else 0 := by
    by_cases hj : j = b
    · subst j
      simp [torsionTerm, hab, special_offdiag a b hab]
    by_cases haj : j = a
    · subst j
      simp [torsionTerm, hab]
    have h0 : (Matrix.updateRow ((coordinateProbe (some a)).updateRow (some a) (T a j))
        (some j) (unitRow (some b))).det = 0 := by
      apply Matrix.det_zero_of_row_eq (i := some j) (j := some b) (fun he => hj (Option.some.inj he))
      rw [Matrix.updateRow_self, Matrix.updateRow_ne (fun he => hj (Option.some.inj he).symm),
        Matrix.updateRow_ne (fun he => hab (Option.some.inj he).symm)]
      rw [coordinateProbe, Matrix.updateRow_ne (by simp), basis_row]
    simp [torsionTerm, Ne.symm haj, hj, h0]
  by_cases hi : i = a
  · subst i
    simpa [hab] using row_a j
  by_cases hj : j = a
  · subst j
    rw [torsionTerm_symm _ _ _ hs i a, row_a]
    simp [hi]
  by_cases hIJ : i = j
  · subst j
    simp [torsionTerm, hi]
  have h0 : (Matrix.updateRow ((coordinateProbe (some a)).updateRow (some i) (T i j))
      (some j) (unitRow (some b))).det = 0 := by
    apply Matrix.det_zero_of_row_eq (i := none) (j := some a) (by simp)
    rw [Matrix.updateRow_ne (by simp), Matrix.updateRow_ne (by simp)]
    rw [Matrix.updateRow_ne (fun he => hj (Option.some.inj he).symm),
      Matrix.updateRow_ne (fun he => hi (Option.some.inj he).symm)]
    unfold coordinateProbe
    rw [Matrix.updateRow_self, Matrix.updateRow_ne (by simp), basis_row]
  simp [torsionTerm, hIJ, hi, hj, h0]

/-- With two distinct spatial probes, the missing time component is the
only surviving torsion entry, in the two equal orders of its carrier pair. -/
theorem offdiag_readout (T : I → I → IntVec I) (hs : ∀ i j, T i j = -T j i)
    (a b : I) (hab : a ≠ b) :
    (∑ i, ∑ j, torsionTerm (coordinateProbe (some a)) (unitRow (some b)) T i j) =
      -2 * T a b none := by
  simp only [offdiag_pair T hs a b hab, Finset.sum_add_distrib]
  have one (x y : I) (z : ℝ) :
      (∑ i : I, ∑ j : I, if i = x then if j = y then z else 0 else 0) = z := by
    simp
  rw [one,one]
  ring

open scoped Matrix

omit [DecidableEq I] in
private theorem relabel_mul (X M : IntBiv I) (σ : Equiv.Perm I) :
    relabel (X*M) σ = relabel X σ * M := by
  ext i j
  simp [relabel, Matrix.mul_apply]

private theorem torsion_zero_transport (X M : IntBiv I) (v : IntVec I)
    (T : I → I → IntVec I) (i j : I) (hij : i ≠ j) (hz : torsionChannel X v T i j = 0) :
    torsionChannel (X * M) (v ᵥ* M) (fun p q => T p q ᵥ* M) i j = 0 := by
  have eq : torsionChannel (X * M) (v ᵥ* M) (fun p q => T p q ᵥ* M) i j =
      torsionChannel X v T i j * M.det := by
    unfold torsionChannel firstChannel
    change (∑ σ : Equiv.Perm I, Equiv.Perm.sign σ • contractPair
      (wedge (T (σ i) (σ j) ᵥ* M) (v ᵥ* M)) (relabel (X*M) σ) (some i) (some j)) /
        (Fintype.card (Equiv.Perm I) : ℝ) =
      ((∑ σ : Equiv.Perm I, Equiv.Perm.sign σ • contractPair
        (wedge (T (σ i) (σ j)) v) (relabel X σ) (some i) (some j)) /
          (Fintype.card (Equiv.Perm I) : ℝ)) * M.det
    have inn (σ : Equiv.Perm I) :
        contractPair (wedge (T (σ i) (σ j) ᵥ* M) (v ᵥ* M)) (relabel (X*M) σ) (some i) (some j) =
        contractPair (wedge (T (σ i) (σ j)) v) (relabel X σ) (some i) (some j) * M.det := by
      rw [relabel_mul, contract_wedge _ _ _ (fun h => hij (Option.some.inj h)),
        contract_wedge _ _ _ (fun h => hij (Option.some.inj h)),
        ← Matrix.updateRow_mul, ← Matrix.updateRow_mul, Matrix.det_mul]
    simp only [inn, ← smul_mul_assoc, ← Finset.sum_mul]
    ring
  rw [eq,hz,zero_mul]

private def basisTests (a : Option I) (x : I → Option I) : IntBiv I :=
  Matrix.of fun p => p.elim (unitRow a) (fun i => unitRow (x i))

private def internalPerm (ρ : Equiv.Perm (Option I)) : IntBiv I :=
  Matrix.of fun i j => if i = ρ j then 1 else 0

private theorem vec_perm (ρ : Equiv.Perm (Option I)) (u : IntVec I) :
    u ᵥ* internalPerm ρ = fun q => u (ρ q) := by
  funext q
  simp [Matrix.vecMul, dotProduct, internalPerm, mul_ite]

private theorem unit_perm (ρ : Equiv.Perm (Option I)) (a : Option I) :
    unitRow (ρ a) ᵥ* internalPerm ρ = unitRow a := by
  rw [vec_perm]
  funext q
  simp [unitRow, Pi.single_apply]

private theorem basis_perm (ρ : Equiv.Perm (Option I)) (a : Option I) :
    basisTests (ρ a) (fun i => ρ (some i)) * internalPerm ρ = coordinateProbe a := by
  ext i j
  have e : (basisTests (ρ a) (fun i => ρ (some i)) * internalPerm ρ) i =
      (basisTests (ρ a) (fun i => ρ (some i))) i ᵥ* internalPerm ρ := rfl
  rw [show (basisTests (ρ a) (fun i => ρ (some i)) * internalPerm ρ) i j = _ from congrFun e j]
  cases i with
  | none =>
    change (unitRow (ρ a) ᵥ* internalPerm ρ) j = coordinateProbe a none j
    rw [unit_perm]
    simp [coordinateProbe]
  | some i =>
    change (unitRow (ρ (some i)) ᵥ* internalPerm ρ) j = coordinateProbe a (some i) j
    rw [unit_perm]
    simp [coordinateProbe, basis_row]

omit [Fintype I] in
private theorem coordinateProbe_none : (coordinateProbe (none : Option I)) = 1 := by
  unfold coordinateProbe
  conv_rhs => rw [← Matrix.updateRow_eq_self (1 : IntBiv I) none]
  rw [basis_row]

/-- Transport along a relabeling of the omitted carrier direction;
the original tests are just the same basis vectors in a different order. -/
theorem omitted_axis_tests (T : Option I → Option I → IntVec I)
    (i j : I) (hij : i ≠ j)
    (h0 : ∀ x : I → Option I, ∀ a b : Option I,
      torsionChannel (basisTests a x) (unitRow b) (fun p q => T (x p) (x q)) i j = 0)
    (ρ : Equiv.Perm (Option I)) (a b : Option I) :
    torsionChannel (coordinateProbe a) (unitRow b)
      (fun p q c => T (ρ (some p)) (ρ (some q)) (ρ c)) i j = 0 := by
  have hz := torsion_zero_transport
    (basisTests (ρ a) (fun p => ρ (some p))) (internalPerm ρ) (unitRow (ρ b))
    (fun p q => T (ρ (some p)) (ρ (some q))) i j hij
    (h0 (fun p => ρ (some p)) (ρ a) (ρ b))
  simp only [basis_perm, unit_perm] at hz
  simpa only [vec_perm] using hz

/-- The determinant torsion output is injective at every normalized
coframe. Spatially omitted tests read the off-diagonal and trace parts,
then the existing detector inversion recovers the full tensor. -/
theorem determinant_detector_zero {n : ℕ} (hD : 3 ≤ n+1)
    (T : Option (Fin n) → Option (Fin n) → IntVec (Fin n))
    (hT : ∀ a b, T a b = -T b a) (i j : Fin n) (hij : i ≠ j)
    (h0 : ∀ x : Fin n → Option (Fin n), ∀ a b : Option (Fin n),
      torsionChannel (basisTests a x) (unitRow b) (fun p q => T (x p) (x q)) i j = 0) :
    T = 0 := by
  let J := Option (Fin n)
  let e : J ≃ Fin (n+1) := (finSuccEquiv n).symm
  let U : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℝ :=
    fun c a b => T (e.symm a) (e.symm b) (e.symm c)
  have detZero : FieldTheory.Cartan.torsionDetector U = 0 := by
    funext s a b
    -- Move the missing direction s to none, and express all remaining
    -- basis labels using the same permutation.
    let s₀ := e.symm s
    let ρ : Equiv.Perm J := Equiv.swap none s₀
    have hs : ρ none = s₀ := Equiv.swap_apply_left _ _
    let Tρ (p q : Fin n) (c : J) := T (ρ (some p)) (ρ (some q)) (ρ c)
    have hsk (p q : Fin n) : Tρ p q = -Tρ q p := by
      funext c
      exact congrFun (hT (ρ (some p)) (ρ (some q))) (ρ c)
    have off (p q : Fin n) (hpq : p ≠ q) :
        T (ρ (some p)) (ρ (some q)) s₀ = 0 := by
      have z := torsion_sum_zero _ _ _ i j hij
        (omitted_axis_tests T i j hij h0 ρ (some p) (some q))
      rw [offdiag_readout Tρ hsk p q hpq] at z
      have zz : Tρ p q none = 0 := by linarith
      simpa [Tρ, hs] using zz
    have tr (q : Fin n) : ∑ p : Fin n, T (ρ (some p)) (ρ (some q)) (ρ (some p)) = 0 := by
      have hz := omitted_axis_tests T i j hij h0 ρ none (some q)
      rw [coordinateProbe_none] at hz
      have z := torsion_sum_zero _ _ _ i j hij hz
      rw [spatial_trace_readout Tρ hsk q] at z
      exact (mul_eq_zero.mp z).resolve_left (by norm_num)
    let a₀ := ρ.symm (e.symm a)
    let b₀ := ρ.symm (e.symm b)
    have ha : e.symm a = ρ a₀ := (ρ.apply_symm_apply _).symm
    have hb : e.symm b = ρ b₀ := (ρ.apply_symm_apply _).symm
    have index_a : s = a ↔ a₀ = none := by
      constructor
      · intro hh
        subst a
        exact ρ.symm_apply_eq.mpr hs.symm
      · intro hh
        apply e.symm.injective
        rw [ha, hh]
        exact hs.symm
    have index_b : s = b ↔ b₀ = none := by
      constructor
      · intro hh
        subst b
        exact ρ.symm_apply_eq.mpr hs.symm
      · intro hh
        apply e.symm.injective
        rw [hb, hh]
        exact hs.symm
    have trace_at (d : Fin (n+1)) :
        FieldTheory.Cartan.torsionTrace U d =
          T s₀ (e.symm d) s₀ + ∑ p : Fin n, T (ρ (some p)) (e.symm d) (ρ (some p)) := by
      unfold FieldTheory.Cartan.torsionTrace
      have hsum : (∑ c : Fin (n+1), U c c d) =
          ∑ c : J, T (ρ c) (e.symm d) (ρ c) := by
        calc
          _ = ∑ c : J, U ((ρ.trans e) c) ((ρ.trans e) c) d :=
            (Equiv.sum_comp (ρ.trans e) (fun c => U c c d)).symm
          _ = _ := by simp [U]
      rw [hsum, Fintype.sum_option, hs]
    change FieldTheory.Cartan.torsionDetector U s a b = 0
    unfold FieldTheory.Cartan.torsionDetector
    simp only [index_a,index_b]
    cases h₁ : a₀ with
    | none =>
      cases h₂ : b₀ with
      | none =>
        simp only [ite_true]
        have hsame : a = b := by
          apply e.symm.injective
          rw [ha,hb,h₁,h₂]
        subst b
        have he := congrFun (hT (e.symm a) (e.symm a)) s₀
        change U s a a = -U s a a at he
        linarith
      | some q =>
        have htrace := trace_at b
        rw [hb,h₂,tr q,add_zero] at htrace
        simp only [reduceCtorEq, ite_false, ite_true, add_zero]
        change T (e.symm a) (e.symm b) s₀ - _ = 0
        rw [htrace,ha,h₁,hs,hb,h₂,sub_self]
    | some p =>
      cases h₂ : b₀ with
      | none =>
        have htrace := trace_at a
        rw [ha,h₁,tr p,add_zero] at htrace
        simp only [reduceCtorEq, ite_false, ite_true, sub_zero]
        change T (e.symm a) (e.symm b) s₀ + _ = 0
        rw [htrace,hb,h₂,hs,ha,h₁]
        have he := congrFun (hT (ρ (some p)) s₀) s₀
        change T _ _ _ = -T _ _ _ at he
        linarith
      | some q =>
        simp only [reduceCtorEq, ite_false, add_zero, sub_zero]
        change T (e.symm a) (e.symm b) s₀ = 0
        rw [ha,hb,h₁,h₂]
        by_cases hpq : p = q
        · subst q
          have he := congrFun (hT (ρ (some p)) (ρ (some p))) s₀
          change T _ _ _ = -T _ _ _ at he
          linarith
        · exact off p q hpq
  have zz := (FieldTheory.Cartan.torsionDetector_zero_iff hD U).mp detZero
  funext a b c
  have hh := congrFun (congrFun (congrFun zz (e c)) (e a)) (e b)
  simpa [U] using hh

/-- At any invertible coframe, the actual higher-dimensional determinant
torsion row vanishes on all tests if and only if torsion itself vanishes. -/
theorem torsion_row_zero_iff {n : ℕ} (hD : 3 ≤ n + 1)
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : E ≃ₗ[ℝ] IntVec (Fin n))
    (T : E →ₗ[ℝ] E →ₗ[ℝ] IntVec (Fin n))
    (hT : ∀ u v, T u v = -T v u) (i j : Fin n) (hij : i ≠ j) :
    (∀ x : Fin n → E, ∀ a b : IntVec (Fin n),
      torsionChannel (rowData h.toLinearMap a x) b (fun p q => T (x p) (x q)) i j = 0) ↔ T = 0 := by
  constructor
  · intro z
    let unit (a : Option (Fin n)) := h.symm (unitRow a)
    let t (a b : Option (Fin n)) := T (unit a) (unit b)
    have hz : t = 0 := determinant_detector_zero hD t (fun a b => hT (unit a) (unit b)) i j hij (by
      intro x a b
      have hh := z (fun p => unit (x p)) (unitRow a) (unitRow b)
      have eq : rowData h.toLinearMap (unitRow a) (fun p => unit (x p)) = basisTests a x := by
        ext k c
        cases k
        · rfl
        · simp [rowData, basisTests, unit]
      rw [eq] at hh
      exact hh)
    have basis (u : E) : ∑ a, h u a • unit a = u := by
      apply h.injective
      simp only [map_sum, map_smul, unit, LinearEquiv.apply_symm_apply]
      funext c
      simp [unitRow, Pi.single_apply, mul_ite]
    have vanish (a b : Option (Fin n)) : T (unit a) (unit b) = 0 :=
      congrFun (congrFun hz a) b
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro v
    change T u v = 0
    rw [← basis u, ← basis v, map_sum]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, vanish, smul_zero, Finset.sum_const_zero]
  · intro hz
    subst T
    intro x a b
    unfold torsionChannel firstChannel
    simp [contractPair, wedge]

section CandidateClass

abbrev CarrierOrd (m : ℕ) := Fin (m+4)
abbrev FullInput (m : ℕ) := CarrierOrd m → CarrierOrd m → IntBiv (CarrierOrd m)

/-- The two competing rows use exactly the original R−h∧h shift. -/
def vectorRow (m : ℕ) (difference : Bool) (X : IntBiv (CarrierOrd m)) (R : FullInput m) : ℝ :=
  let K := R - coframeWedge X X
  if difference then firstChannel X K 0 1 - secondChannel X K 0 1 2 3
  else firstChannel X K 0 1

def commonTorsion (m : ℕ) (X : IntBiv (CarrierOrd m)) (v : IntVec (CarrierOrd m))
    (T : CarrierOrd m → CarrierOrd m → IntVec (CarrierOrd m)) : ℝ :=
  torsionChannel X v T 0 1

private theorem slots_ne (m : ℕ) :
    (0 : CarrierOrd m) ≠ 1 ∧ (0 : CarrierOrd m) ≠ 2 ∧ (0 : CarrierOrd m) ≠ 3 ∧
      (1 : CarrierOrd m) ≠ 2 ∧ (1 : CarrierOrd m) ≠ 3 ∧ (2 : CarrierOrd m) ≠ 3 := by
  have mod₂ : 2 % (m+4) = 2 := Nat.mod_eq_of_lt (by omega)
  have mod₃ : 3 % (m+4) = 3 := Nat.mod_eq_of_lt (by omega)
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> intro h <;> have he := congrArg Fin.val h <;>
    norm_num [CarrierOrd, mod₂, mod₃] at he

/-- Carrier pullback, proper internal covariance, calibration at all
coframes, and the torsion detector for the actual two response rows. -/
structure HigherClass (m : ℕ) (difference : Bool) : Prop where
  carrier : ∀ {E : Type} [AddCommGroup E] [Module ℝ E]
      (h : E →ₗ[ℝ] IntVec (CarrierOrd m)) (u v : IntVec (CarrierOrd m))
      (T : E →ₗ[ℝ] E →ₗ[ℝ] IntVec (CarrierOrd m)) (R : E →ₗ[ℝ] E →ₗ[ℝ] IntBiv (CarrierOrd m)),
      ∃ A B : E [⋀^(CarrierOrd m)]→ₗ[ℝ] ℝ, ∀ x,
        commonTorsion m (rowData h u x) v (fun p q => T (x p) (x q)) = A x ∧
        vectorRow m difference (rowData h u x) (fun p q => R (x p) (x q)) = B x
  internal : ∀ (M X : IntBiv (CarrierOrd m)), M.det = 1 →
    ∀ (v : IntVec (CarrierOrd m)) (T : CarrierOrd m → CarrierOrd m → IntVec (CarrierOrd m))
      (R : FullInput m), (∀ i j a b, R i j a b = -R i j b a) →
      commonTorsion m (X*M) (v ᵥ* M) (fun p q => T p q ᵥ* M) = commonTorsion m X v T ∧
      vectorRow m difference (X*M) (fun p q => pushBiv M (R p q)) = vectorRow m difference X R
  bivector_skew : ∀ (X : IntBiv (CarrierOrd m)) (u v : IntVec (CarrierOrd m))
      (T : CarrierOrd m → CarrierOrd m → IntVec (CarrierOrd m)),
    commonTorsion m (X.updateRow none u) v T = -commonTorsion m (X.updateRow none v) u T
  calibration : ∀ (X : IntBiv (CarrierOrd m)) (v : IntVec (CarrierOrd m)),
    commonTorsion m X v 0 = 0 ∧ vectorRow m difference X (coframeWedge X X) = 0
  detects : ∀ {E : Type} [AddCommGroup E] [Module ℝ E]
    (h : E ≃ₗ[ℝ] IntVec (CarrierOrd m))
    (T : E →ₗ[ℝ] E →ₗ[ℝ] IntVec (CarrierOrd m)), (∀ a b, T a b = -T b a) →
    ((∀ x : CarrierOrd m → E, ∀ a b : IntVec (CarrierOrd m),
      commonTorsion m (rowData h.toLinearMap a x) b (fun p q => T (x p) (x q)) = 0) ↔ T = 0)

/-- Both vector candidates with the same determinant torsion row meet
the raw response conditions, including when the coframe is singular. -/
theorem candidates_in_class (m : ℕ) (difference : Bool) : HigherClass m difference := by
  obtain ⟨hij,hik,hil,hjk,hjl,hkl⟩ := slots_ne m
  constructor
  · intro E _ _ h u v T R
    obtain ⟨A,hA⟩ := torsion_carrier_natural h u v T 0 1 hij
    cases difference
    · obtain ⟨B,hB⟩ := first_carrier_natural h u (R - coframeCurvature h) 0 1 hij
      refine ⟨A, B, fun x => ⟨hA x, ?_⟩⟩
      exact hB x
    · obtain ⟨B,hB⟩ := difference_carrier_natural h u R 0 1 2 3 hij hik hil hjk hjl hkl
      exact ⟨A,B,fun x => ⟨hA x,hB x⟩⟩
  · intro M X hM v T R hR
    refine ⟨torsion_internal_proper M X hM v T 0 1 hij, ?_⟩
    let K := R - coframeWedge X X
    have hK (p q a b : _) : K p q a b = -K p q b a := by
      change R p q a b - wedge (X (some p)) (X (some q)) a b =
        -(R p q b a - wedge (X (some p)) (X (some q)) b a)
      rw [hR p q a b]
      simp only [wedge, Matrix.of_apply]
      ring
    have move : (fun p q => pushBiv M (R p q)) - coframeWedge (X*M) (X*M) =
        (fun p q => pushBiv M (K p q)) := funext fun p => funext fun q =>
      (shift_internal_transport M X R p q).symm
    unfold vectorRow
    dsimp only
    rw [move, first_internal_proper M X hM K hK 0 1 hij,
      second_internal_proper M X hM K hK 0 1 2 3 hij hik hil hjk hjl hkl]
  · intro X u v T
    exact torsion_probe_skew X u v T 0 1 hij
  · intro X v
    constructor
    · simp [commonTorsion, torsionChannel, firstChannel, contractPair, wedge]
    · simp [vectorRow, firstChannel, secondChannel, contractPair, contractTwo]
  · intro E _ _ h T hT
    exact torsion_row_zero_iff (by omega : 3 ≤ (m+4)+1) h T hT 0 1 hij

open FieldTheory.Cartan.HigherDeSitter

private def actualCurvature (m : ℕ) (H : ℝ) (p : Point (CarrierOrd m))
    (axes : CarrierOrd m → Point (CarrierOrd m)) : FullInput m :=
  fun i j => curvatureEval H p (axes i) (axes j)

/-- In every D=(m+4)+1, two candidates in the calibrated response class
have different vacuum sets on the same smooth, torsion-free flat-slicing
field. The difference candidate is itself nonzero on another rescaling. -/
theorem higher_dimension_vacuum_disagreement (m : ℕ) (H : ℝ) (hH : H ≠ 0) :
    HigherClass m false ∧ HigherClass m true ∧
    (let c := (Real.sqrt 2)⁻¹
     (∀ p : Point (CarrierOrd m), ∀ a i j, solderTorsion H c p a i j = 0) ∧
     (∀ p probe : Point (CarrierOrd m), ∀ axes : CarrierOrd m → Point (CarrierOrd m),
       vectorRow m true (testRows H c p probe axes) (actualCurvature m H p axes) = 0) ∧
     (∀ p : Point (CarrierOrd m),
       vectorRow m false (testRows H c p (timeProbe H c) coordinateAxes)
         (actualCurvature m H p coordinateAxes) ≠ 0)) ∧
    (let c : ℝ := 1/2
     ∀ p : Point (CarrierOrd m),
       (∀ a i j, solderTorsion H c p a i j = 0) ∧
       vectorRow m true (testRows H c p (timeProbe H c) coordinateAxes)
         (actualCurvature m H p coordinateAxes) ≠ 0) := by
  refine ⟨candidates_in_class _ _, candidates_in_class _ _, ?_, ?_⟩
  · exact smooth_disagreement m H hH
  · exact (calibrated_and_difference_nontrivial m H hH).2

end CandidateClass

end
end FieldTheory.Cartan.HigherTorsionDetection
end
