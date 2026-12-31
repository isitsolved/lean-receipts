import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Physics.Cartan.Invariant
import Physics.Cartan.Restrictions

section
/-! The finite invariant-tensor checks obtained from real internal
coordinate actions, before any analytic continuation of the representation. -/

namespace FieldTheory.Cartan.ProperEquivariance

open FieldTheory.Cartan.Contractions FieldTheory.Cartan.VectorContraction FieldTheory.Cartan.CoefficientExtraction
open FieldTheory.Cartan.Continue FieldTheory.Cartan.Invariant FieldTheory.Cartan.RealCoefficients
open scoped BigOperators
noncomputable section

abbrev Mat (R : Type*) := Idx → Idx → R

/-- The real 0b boost in null coordinates with multiplier s. -/
def realBoost (b : Idx) (s : ℝ) (p q : Idx) : ℝ :=
  let d := (s + s⁻¹) / 2
  let o := (s - s⁻¹) / 2
  if q = 0 then if p = 0 then d else if p = b then o else 0
  else if q = b then if p = b then d else if p = 0 then o else 0
  else if p = q then 1 else 0

/-- The real signed permutation of the indicated spatial quarter-turn. -/
def realTurn (a b p q : Idx) : ℝ :=
  if p = turn a b q then if q = b then -1 else 1 else 0

private def phase (a : Idx) : ℂ := if a = 0 then Complex.I else 1

private theorem wick_entry (S : Curvature) (i j k l : Idx) :
    wick S i j k l = phase i * phase j * phase k * phase l * (S i j k l : ℂ) := rfl

private theorem phase_boost (b : Idx) (hb : b ≠ 0) (n : ℕ) (p q : Idx) :
    evaluate (posUnit n) (boost 0 b p q) * phase p =
      phase q * (realBoost b ((n : ℝ) + 1) p q : ℂ) := by
  let d := LaurentPolynomial.C (1 / 2 : ℂ) * (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1))
  let o := LaurentPolynomial.C (1 / 2 : ℂ) * (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1))
  let r : ℝ := (n : ℝ) + 1
  change evaluate (posUnit n)
    (if q = 0 then if p = 0 then d else if p = b then LaurentPolynomial.C Complex.I * o else 0
      else if q = b then if p = b then d else if p = 0 then LaurentPolynomial.C (-Complex.I) * o else 0
      else if p = q then 1 else 0) * phase p = phase q * (realBoost b r p q : ℂ)
  have dd : evaluate (posUnit n) d = (((r + r⁻¹) / 2 : ℝ) : ℂ) := by
    simp [d, evaluate, posUnit, r, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, div_eq_mul_inv]
    ring
  have oo : evaluate (posUnit n) o = (((r - r⁻¹) / 2 : ℝ) : ℂ) := by
    simp [o, evaluate, posUnit, r, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, div_eq_mul_inv]
    ring
  have ee (z : ℂ) : evaluate (posUnit n) (LaurentPolynomial.C z) = z := by
    simp [evaluate, LaurentPolynomial.eval₂_C]
  unfold realBoost
  split_ifs <;> simp_all [phase]
  · ring
  · rw [show Complex.I * (((r : ℂ) - (r : ℂ)⁻¹) / 2) * Complex.I =
        (Complex.I * Complex.I) * (((r : ℂ) - (r : ℂ)⁻¹) / 2) by ring,
      Complex.I_mul_I]
    ring

private theorem phase_turn (a b : Idx) (ha : a ≠ 0) (hb : b ≠ 0) (p q : Idx) :
    (if p = turn a b q then turnSign b q else 0) * phase p =
      phase q * (realTurn a b p q : ℂ) := by
  by_cases h : p = turn a b q
  · subst p
    by_cases hq : q = 0
    · subst q
      simp [realTurn, turn, turnSign, phase, Ne.symm ha, Ne.symm hb]
    · have ht : turn a b q ≠ 0 := by unfold turn; split_ifs <;> assumption
      by_cases he : q = b
      · subst q
        simp [realTurn, turnSign, phase, hb, ht]
      · simp [realTurn, turnSign, phase, hq, ht, he]
  · simp [realTurn, h]

private theorem transfer_transform (A : Mat ℂ) (M : Mat ℝ) (S : Curvature)
    (hA : ∀ p q, A p q * phase p = phase q * (M p q : ℂ)) (i j k l : Idx) :
    transform A (wick S) i j k l =
      phase i * phase j * phase k * phase l * ((transform (R := ℝ) M S i j k l : ℝ) : ℂ) := by
  change _ = _ * Complex.ofRealHom (transform (R := ℝ) M S i j k l)
  simp only [transform, wick_entry, map_sum, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ =>
    Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_))))
  calc
    _ = (A p i * phase p) * (A q j * phase q) * (A r k * phase r) * (A s l * phase s) *
        (S p q r s : ℂ) := by ring
    _ = _ := by
      rw [hA,hA,hA,hA]
      change _ = phase i * phase j * phase k * phase l *
        ((M p i : ℂ) * (M q j : ℂ) * (M r k : ℂ) * (M s l : ℂ) * (S p q r s : ℂ))
      ring

/-- A real boost identity is exactly the boost identity the existing
Laurent continuation tests after the fixed one-axis basis rotation. -/
theorem boostTest_of_real (S : Curvature)
    (h : ∀ b, b ≠ 0 → ∀ s : ℝ, 0 < s → ∀ i j k l,
      transform (realBoost b s) S i j k l = S i j k l) :
    FieldTheory.Cartan.RawVacuum.BoostTest S := by
  intro b hb n i j k l
  rw [transfer_transform _ _ _ (phase_boost b hb n), h b hb _ (by positivity), ← wick_entry]

/-- Spatial quarters require no continuation and inherit the real identity. -/
theorem spatialTest_of_real (S : Curvature)
    (h : ∀ a b, a ≠ b → a ≠ 0 → b ≠ 0 → ∀ i j k l,
      transform (realTurn a b) S i j k l = S i j k l) :
    FieldTheory.Cartan.RawVacuum.SpatialTest S := by
  intro a b hab ha hb i j k l
  have ht := transfer_transform _ _ S (phase_turn a b ha hb) i j k l
  rw [h a b hab ha hb, ← wick_entry] at ht
  symm
  simpa [transform, ite_mul, mul_ite] using ht

section RawAction

open FieldTheory.Cartan.RawRestrictions

def actOne (M : Mat ℝ) : Internal →ₗ[ℝ] Internal where
  toFun x a := ∑ i, M a i * x i
  map_add' x y := by
    funext a
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    funext a
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

def actTwo (M : Mat ℝ) : InternalTwo →ₗ[ℝ] InternalTwo where
  toFun x a := ∑ i, ∑ j, (M a.1 i * M a.2 j) * x (i,j)
  map_add' x y := by
    funext a
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    funext a
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

def actJoint (M : Mat ℝ) :
    (Idx ⊕ (Idx × Idx) → ℝ) →ₗ[ℝ] (Idx ⊕ (Idx × Idx) → ℝ) where
  toFun x := Sum.elim (actOne M (x ∘ Sum.inl)) (actTwo M (x ∘ Sum.inr))
  map_add' x y := by
    funext a
    cases a <;> simp [show (x + y) ∘ Sum.inl = x ∘ Sum.inl + y ∘ Sum.inl from rfl,
      show (x + y) ∘ Sum.inr = x ∘ Sum.inr + y ∘ Sum.inr from rfl]
  map_smul' c x := by
    funext a
    cases a <;> simp [show (c • x) ∘ Sum.inl = c • (x ∘ Sum.inl) from rfl,
      show (c • x) ∘ Sum.inr = c • (x ∘ Sum.inr) from rfl]

/-- Real equivariance of the vector row written as a scalar invariant:
pair its covector output with the transformed internal test axis. -/
abbrev VectorEqAt (M : Mat ℝ) (V : RawVec) : Prop :=
  ∀ d : RawData, ∀ a : Idx,
    (∑ b, M b a * V b (mapData (actOne M) (actJoint M) d)) = V a d

private theorem action_axis (M : Mat ℝ) (a : Idx) :
    actOne M (VectorContraction.axis a) = ∑ b, M b a • VectorContraction.axis b := by
  funext b
  simp [actOne, VectorContraction.axis, Pi.single_apply, mul_ite]

private theorem action_wedge (M : Mat ℝ) (b c : Idx) :
    actTwo M (wedgeAxis b c) =
      ∑ p, ∑ q, (M p b * M q c) • wedgeAxis p q := by
  funext ⟨i,j⟩
  change (∑ p, ∑ q, M i p * M j q * ((Pi.single (b,c) 1 : InternalTwo) (p,q) -
      (Pi.single (c,b) 1 : InternalTwo) (p,q))) = _
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, wedgeAxis, Pi.sub_apply,
    Pi.single_apply, Prod.mk.injEq, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib]
  have eval (f : Idx → Idx → ℝ) (a b : Idx) :
      (∑ p, ∑ q, if p = a ∧ q = b then f p q else 0) = f a b := by
    simp only [ite_and]
    simp
  have swapped (f : Idx → Idx → ℝ) (a b : Idx) :
      (∑ p, ∑ q, if a = q ∧ b = p then f p q else 0) = f b a := by
    rw [Finset.sum_comm]
    simp only [ite_and]
    simp
  have plain (f : Idx → Idx → ℝ) (a b : Idx) :
      (∑ p, ∑ q, if a = p ∧ b = q then f p q else 0) = f a b := by
    simp only [ite_and]
    simp
  rw [eval, eval, plain, swapped]
  ring

private theorem restriction_commutes (M : Mat ℝ) (V : RawVec) (a : Idx)
    (d : Data (U := Internal) (V := InternalTwo)) :
    restrictVec V a (mapData (actOne M) (actTwo M) d) =
      V a (mapData (actOne M) (actJoint M) (combined d.one 0 d.two)) := by
  change V a (combined (actOne M ∘ d.one) 0 (fun i j => actTwo M (d.two i j))) = _
  congr 1
  unfold mapData combined
  congr 1
  funext i j z
  cases z
  · change 0 = actOne M (0 : Internal) _
    rw [map_zero]
    rfl
  · rfl

private theorem sum_swap_blocks (f : Idx → Idx → Idx → Idx → ℝ) :
    (∑ a, ∑ d, ∑ b, ∑ c, f b c a d) = ∑ b, ∑ c, ∑ a, ∑ d, f b c a d := by
  calc
    _ = ∑ a, ∑ b, ∑ d, ∑ c, f b c a d := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = ∑ b, ∑ a, ∑ d, ∑ c, f b c a d := Finset.sum_comm
    _ = ∑ b, ∑ a, ∑ c, ∑ d, f b c a d := by
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_comm]

/-- Real raw equivariance descends to the alternating rank-four tensor
extracted from the same response. No independent tensor invariance input. -/
theorem tensor_invariant_of_raw (M : Mat ℝ) (V : RawVec) (nV : ∀ a, NaturalAlt (V a))
    (hV : VectorEqAt M V) (i j k l : Idx) :
    transform M (tensor (restrictVec V)) i j k l = tensor (restrictVec V) i j k l := by
  let h := VectorContraction.axis l
  let v := wedgeAxis i j
  let d := sparse h v
  have he := hV (combined d.one 0 d.two) k
  have hh (a : Idx) :
      V a (mapData (actOne M) (actJoint M) (combined d.one 0 d.two)) =
        coefficient (restrictVec V a) (actOne M h) (actTwo M v) := by
    rw [← restriction_commutes M V a d]
    exact coefficient_map (actOne M) (actTwo M) (restrictVec V a) h v
  have hb : V k (combined d.one 0 d.two) = tensor (restrictVec V) i j k l := rfl
  simp only [hh, hb] at he
  simp only [h, v, action_axis, action_wedge] at he
  let L (a : Idx) := coefficientBilinear (restrictVec V a) (natural_restrictVec V nV a)
  change (∑ a, M a k * L a (∑ b, M b l • VectorContraction.axis b)
    (∑ p, ∑ q, (M p i * M q j) • wedgeAxis p q)) = _ at he
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum] at he
  rw [← he]
  unfold transform
  rw [← sum_swap_blocks (fun p q a b =>
    M p i * M q j * M a k * M b l * tensor (restrictVec V) p q a b)]
  apply Finset.sum_congr rfl
  intro a _
  calc
    _ = ∑ b, ∑ c, ∑ d', M b i * M c j * M a k * M d' l * tensor (restrictVec V) b c a d' := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro d' _
      change _ = M a k * ((M b i * M c j) * (M d' l * tensor (restrictVec V) b c a d'))
      ring

/-- The real internal boost and proper spatial rotation equations of
the original vector response give both invariant coefficient tests. -/
theorem tests_of_raw_equivariance (V : RawVec) (nV : ∀ a, NaturalAlt (V a))
    (hB : ∀ b, b ≠ 0 → ∀ s : ℝ, 0 < s → VectorEqAt (realBoost b s) V)
    (hS : ∀ a b, a ≠ b → a ≠ 0 → b ≠ 0 → VectorEqAt (realTurn a b) V) :
    FieldTheory.Cartan.RawVacuum.BoostTest (tensor (restrictVec V)) ∧
    FieldTheory.Cartan.RawVacuum.SpatialTest (tensor (restrictVec V)) :=
  ⟨boostTest_of_real _ (fun b hb s hs => tensor_invariant_of_raw _ V nV (hB b hb s hs)),
   spatialTest_of_real _ (fun a b hab ha hb => tensor_invariant_of_raw _ V nV (hS a b hab ha hb))⟩

end RawAction

section ProperGroup

/-- Real proper orthochronous Lorentz matrices in the ordered orthonormal
frame: determinant one, preserve the form, and preserve the positive cone. -/
def Proper (M : Mat ℝ) : Prop :=
  Matrix.det (Matrix.of M) = 1 ∧ 0 < M 0 0 ∧
  ∀ i j, (∑ p, sign p * M p i * M p j) = FieldTheory.Cartan.lorentzMetric i j

private theorem lorentzEntry (i j : Idx) :
    FieldTheory.Cartan.lorentzMetric i j = if i = j then sign i else 0 := rfl

private theorem realBoostProper (b : Idx) (hb : b ≠ 0) (s : ℝ) (hs : 0 < s) :
    Proper (realBoost b s) := by
  let d := (s + s⁻¹) / 2
  let o := (s - s⁻¹) / 2
  have det : d * d - o * o = 1 := by
    dsimp [d,o]
    field_simp
    ring
  refine ⟨?_, by simpa [realBoost] using (by positivity : 0 < (s + s⁻¹) / 2), ?_⟩
  · rw [Matrix.det_succ_row_zero]
    fin_cases b <;> first
    | contradiction
    | norm_num [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.sum_univ_succ,
        realBoost, Fin.succAbove]
      change d * d - o * o = 1
      exact det
  · intro i j
    rw [lorentzEntry]
    fin_cases b <;> first
    | contradiction
    | fin_cases i <;> fin_cases j <;>
        norm_num [Fin.sum_univ_succ, realBoost, sign] <;>
        (dsimp [d, o] at det; linarith only [det])

private theorem realTurnProper (a b : Idx) (hab : a ≠ b) (ha : a ≠ 0) (hb : b ≠ 0) :
    Proper (realTurn a b) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.det_succ_row_zero]
    fin_cases a <;> fin_cases b <;> first
    | contradiction
    | norm_num [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.sum_univ_succ,
        realTurn, turn, Fin.succAbove]
  · norm_num [realTurn, turn, Ne.symm ha, Ne.symm hb]
  · intro i j
    rw [lorentzEntry]
    fin_cases a <;> fin_cases b <;> first
    | contradiction
    | fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_succ, realTurn, turn, sign]

/-- Full real proper-Lorentz equivariance of the original vector response
implies both sparse-coefficient tests used in the field theorem. -/
theorem tests_of_proper_equivariance (V : FieldTheory.Cartan.RawRestrictions.RawVec)
    (nV : ∀ a, NaturalAlt (V a))
    (h : ∀ M, Proper M → VectorEqAt M V) :
    FieldTheory.Cartan.RawVacuum.BoostTest (tensor (FieldTheory.Cartan.RawRestrictions.restrictVec V)) ∧
    FieldTheory.Cartan.RawVacuum.SpatialTest (tensor (FieldTheory.Cartan.RawRestrictions.restrictVec V)) :=
  tests_of_raw_equivariance V nV (fun b hb s hs => h _ (realBoostProper b hb s hs))
    (fun a b hab ha hb => h _ (realTurnProper a b hab ha hb))

/-- The path used for the central parity, comprising the real 01 plane
boost and a 23 half-turn. The real matrices only need s>0. -/
def centralPath (s : ℝ) (p q : Idx) : ℝ :=
  (if p = 2 ∨ p = 3 then -1 else 1) * realBoost 1 s p q

theorem centralPath_proper (s : ℝ) (hs : 0 < s) : Proper (centralPath s) := by
  have h := realBoostProper 1 (by decide) s hs
  have ep (p : Idx) : (if p = 2 ∨ p = 3 then (-1 : ℝ) else 1) *
      (if p = 2 ∨ p = 3 then (-1 : ℝ) else 1) = 1 := by split_ifs <;> norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.det_succ_row_zero]
    norm_num [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.sum_univ_succ,
      centralPath, realBoost, Fin.succAbove]
    field_simp
    ring
  · simpa [centralPath] using h.2.1
  · intro i j
    rw [← h.2.2 i j]
    apply Finset.sum_congr rfl
    intro p _
    unfold centralPath
    calc
      _ = ((if p = 2 ∨ p = 3 then (-1 : ℝ) else 1) *
          (if p = 2 ∨ p = 3 then (-1 : ℝ) else 1)) *
            (sign p * realBoost 1 s p i * realBoost 1 s p j) := by ring
      _ = _ := by rw [ep, one_mul]

private def minusIdentity (p q : Idx) : ℝ := if p = q then -1 else 0

end ProperGroup

section Parity

open FieldTheory.Cartan.RawRestrictions FieldTheory.Cartan.Naturality FieldTheory.Cartan.Coordinates

private abbrev LP := LaurentPolynomial ℂ

private def castLP : ℝ →+* LP := LaurentPolynomial.C.comp Complex.ofRealHom

private def centralLaurent (p q : Idx) : LP :=
  let d := LaurentPolynomial.C (1 / 2 : ℂ) * (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1))
  let o := LaurentPolynomial.C (1 / 2 : ℂ) * (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1))
  if p = 0 then if q = 0 then d else if q = 1 then o else 0
  else if p = 1 then if q = 1 then d else if q = 0 then o else 0
  else if p = q then -1 else 0

private theorem centralLaurent_pos (n : ℕ) (p q : Idx) :
    evaluate (posUnit n) (centralLaurent p q) = (centralPath ((n : ℝ) + 1) p q : ℂ) := by
  fin_cases p <;> fin_cases q <;>
    norm_num [centralLaurent, centralPath, realBoost, evaluate, posUnit,
      LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, div_eq_mul_inv] <;> ring

private theorem centralLaurent_neg (p q : Idx) :
    evaluate FieldTheory.Cartan.CentralSign.minusUnit (centralLaurent p q) =
      (minusIdentity p q : ℂ) := by
  fin_cases p <;> fin_cases q <;>
    norm_num [centralLaurent, minusIdentity, FieldTheory.Cartan.CentralSign.minusUnit, evaluate,
      LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T]

private abbrev RawEntry := Entry (Fin 3) Idx (Idx ⊕ (Idx × Idx))

private def transformedEntries (d : RawData) : RawEntry → LP
  | .inl (i, a) => ∑ u, centralLaurent a u * castLP (d.one i u)
  | .inr (p, .inl a) =>
      ∑ u, centralLaurent a u * castLP (d.two p.val.1 p.val.2 (.inl u))
  | .inr (p, .inr (a,b)) =>
      ∑ u, ∑ v, centralLaurent a u * centralLaurent b v *
        castLP (d.two p.val.1 p.val.2 (.inr (u,v)))

private theorem eval_cast (s : ℂˣ) : (evaluate s).comp castLP = Complex.ofRealHom := by
  ext a
  simp [castLP, evaluate, LaurentPolynomial.eval₂_C]

private theorem transformedEntries_eval (M : Mat ℝ) (s : ℂˣ)
    (hM : ∀ p q, evaluate s (centralLaurent p q) = (M p q : ℂ))
    (d : RawData) (e : RawEntry) :
    evaluate s (transformedEntries d e) =
      (FieldTheory.Cartan.WedgeExpansion.encode (mapData (actOne M) (actJoint M) d) e : ℂ) := by
  have cast (a : ℝ) : evaluate s (castLP a) = (a : ℂ) :=
    DFunLike.congr_fun (eval_cast s) a
  rcases e with (⟨i,a⟩ | ⟨p,z⟩)
  · change _ = Complex.ofRealHom (∑ u, M a u * d.one i u)
    simp only [transformedEntries, map_sum, map_mul, hM, cast]
    rfl
  rcases z with a | ⟨a,b⟩
  · change _ = Complex.ofRealHom (∑ u, M a u * d.two p.val.1 p.val.2 (.inl u))
    simp only [transformedEntries, map_sum, map_mul, hM, cast]
    rfl
  · change _ = Complex.ofRealHom
      (∑ u, ∑ v, M a u * M b v * d.two p.val.1 p.val.2 (.inr (u,v)))
    simp only [transformedEntries, map_sum, map_mul, hM, cast]
    rfl

private theorem polynomial_raw_eval (M : Mat ℝ) (s : ℂˣ)
    (hM : ∀ p q, evaluate s (centralLaurent p q) = (M p q : ℂ))
    (d : RawData) (hd : ∀ i, d.two i i = 0) (hs : ∀ i j, d.two i j = -d.two j i)
    (F : RawData → ℝ) (P : MvPolynomial RawEntry ℝ)
    (hp : ∀ x, MvPolynomial.eval x P = F (decode x)) :
    evaluate s (MvPolynomial.eval₂ castLP (transformedEntries d) P) =
      (F (mapData (actOne M) (actJoint M) d) : ℂ) := by
  let e := mapData (actOne M) (actJoint M) d
  have ed (i : Fin 3) : e.two i i = 0 := by simp [e, mapData, hd]
  have es (i j : Fin 3) : e.two i j = -e.two j i := by
    change actJoint M (d.two i j) = - actJoint M (d.two j i)
    rw [hs, map_neg]
  have he : ((⇑(evaluate s)) ∘ transformedEntries d) =
      Complex.ofRealHom ∘ FieldTheory.Cartan.WedgeExpansion.encode e := by
    funext x
    exact transformedEntries_eval M s hM d x
  rw [MvPolynomial.eval₂_comp_left, eval_cast, he, ← MvPolynomial.eval₂_comp,
    hp, FieldTheory.Cartan.WedgeExpansion.decode_encode e ed es]
  rfl

/-- Scalarization of a covariant output with r slots: each output test
axis is carried by the corresponding matrix column. -/
def OutputEqAt (r : ℕ) (M : Mat ℝ) (F : (Fin r → Idx) → RawData → ℝ) : Prop :=
  ∀ d : RawData, (∀ i, d.two i i = 0) → (∀ i j, d.two i j = -d.two j i) →
    ∀ a : Fin r → Idx,
      (∑ b : Fin r → Idx, (∏ i, M (b i) (a i)) *
        F b (mapData (actOne M) (actJoint M) d)) = F a d

private theorem eqAt_central (r : ℕ) (F : (Fin r → Idx) → RawData → ℝ)
    (nF : ∀ b, NaturalAlt (F b))
    (h : ∀ M, Proper M → OutputEqAt r M F) :
    OutputEqAt r minusIdentity F := by
  classical
  have exist (b : Fin r → Idx) :
      ∃ P : MvPolynomial RawEntry ℝ,
        ∀ x, MvPolynomial.eval x P = F b (decode x) := by
    have n : FieldTheory.Cartan.ResponseCollapse.Natural (F b) := by
      intro e ed es
      obtain ⟨A,hA⟩ := nF b e ed es
      exact ⟨A.toMultilinearMap, hA⟩
    obtain ⟨p,hp,_⟩ := natural_polynomial (F b) n
    exact ⟨p,hp⟩
  choose P hP using exist
  intro d hd hs a
  let f : LP := (∑ b : Fin r → Idx, (∏ i, centralLaurent (b i) (a i)) *
    MvPolynomial.eval₂ castLP (transformedEntries d) (P b)) - castLP (F a d)
  have ev (M : Mat ℝ) (s : ℂˣ)
      (hm : ∀ p q, evaluate s (centralLaurent p q) = (M p q : ℂ)) :
      evaluate s f = Complex.ofRealHom ((∑ b : Fin r → Idx, (∏ i, M (b i) (a i)) *
        F b (mapData (actOne M) (actJoint M) d)) - F a d) := by
    have cf (x : ℝ) : evaluate s (castLP x) = (x : ℂ) :=
      DFunLike.congr_fun (eval_cast s) x
    simp only [f, map_sub, map_sum, map_mul, map_prod, hm, cf,
      polynomial_raw_eval M s hm d hd hs _ _ (hP _)]
    rfl
  have hz : f = 0 := laurent_eq_zero f fun n => by
    change evaluate (posUnit n) f = 0
    rw [ev (centralPath ((n : ℝ) + 1)) (posUnit n) (centralLaurent_pos n),
      h _ (centralPath_proper _ (by positivity)) d hd hs a, sub_self, map_zero]
  have he := ev minusIdentity FieldTheory.Cartan.CentralSign.minusUnit centralLaurent_neg
  rw [hz, map_zero] at he
  exact sub_eq_zero.mp (Complex.ofReal_injective (he.symm.trans (map_zero Complex.ofRealHom).symm))

private theorem sign_input (h : Fin 3 → Internal)
    (t : Fin 3 → Fin 3 → Internal) (r : Fin 3 → Fin 3 → InternalTwo) :
    mapData (actOne minusIdentity) (actJoint minusIdentity) (combined h t r) =
      combined (-h) (-t) r := by
  have one (v : Internal) (a : Idx) : actOne minusIdentity v a = -v a := by
    change (∑ i, (if a = i then -1 else 0) * v i) = _
    simp [ite_mul]
  have two (v : InternalTwo) (a b : Idx) : actTwo minusIdentity v (a,b) = v (a,b) := by
    change (∑ i, ∑ j, ((if a = i then -1 else 0) *
      (if b = j then -1 else 0)) * v (i,j)) = _
    simp [ite_mul, mul_ite]
  unfold mapData combined
  congr 1
  · funext i a
    exact one (h i) a
  · funext i j z
    cases z with
    | inl a => exact one (t i j) a
    | inr p => exact two (r i j) p.1 p.2

private theorem sign_weight {r : ℕ} (a b : Fin r → Idx) :
    (∏ i, minusIdentity (b i) (a i)) = if b = a then (-1 : ℝ)^r else 0 := by
  classical
  by_cases h : b = a
  · subst b
    simp [minusIdentity]
  · have hn : ∃ i, b i ≠ a i := by
      by_contra! H
      exact h (funext H)
    obtain ⟨i, hi⟩ := hn
    rw [ite_eq_right h]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [minusIdentity, hi]

/-- Polynomial raw equivariance on the real proper group forces the
central-sign test separately on every output component, including
one covariant slot (vector) and two (bivector). -/
theorem parity_of_proper_equivariance (r : ℕ) (F : (Fin r → Idx) → RawData → ℝ)
    (nF : ∀ a, NaturalAlt (F a))
    (h : ∀ M, Proper M → OutputEqAt r M F) :
    ∀ a, Parity ((-1 : ℝ)^r) (F a) := by
  classical
  intro a h₀ t k ht hk
  let d := combined h₀ t k
  have dd (i : Fin 3) : d.two i i = 0 := by
    funext z
    cases z <;> simp [d, combined, ht.1, hk.1]
  have ds (i j : Fin 3) : d.two i j = -d.two j i := by
    funext z
    cases z <;> simp [d, combined, ht.2 i j, hk.2 i j]
  have he := eqAt_central r F nF h d dd ds a
  change (∑ b : Fin r → Idx, (∏ i, minusIdentity (b i) (a i)) *
    F b (mapData (actOne minusIdentity) (actJoint minusIdentity) (combined h₀ t k))) = _ at he
  simp only [sign_weight, sign_input, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at he
  have sq : (-1 : ℝ)^r * (-1 : ℝ)^r = 1 := by
    rw [← pow_two, ← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  change F a (combined (-h₀) (-t) k) = (-1 : ℝ)^r * F a d
  rw [← he, ← mul_assoc, sq, one_mul]

end Parity

end
end FieldTheory.Cartan.ProperEquivariance
end

section
/-! No central-sign or sparse-tensor identity is a hypothesis of the
four-dimensional field theorem. Both come from the real internal
proper-Lorentz equivariance of the original response. -/

namespace FieldTheory.Cartan.ProperVacuum

open FieldTheory.Cartan FieldTheory.Cartan.Contractions FieldTheory.Cartan.CoefficientExtraction
open FieldTheory.Cartan.RawRestrictions FieldTheory.Cartan.ProperEquivariance
open scoped BigOperators ContDiff

private theorem parity_vec (V : RawVec) (nV : ∀ a, NaturalAlt (V a))
    (hV : ∀ M, Proper M → VectorEqAt M V) :
    ∀ a, Parity (-1) (V a) := by
  let F (i : Fin 1 → Idx) := V (i 0)
  have hh (M : Mat ℝ) (hM : Proper M) : OutputEqAt 1 M F := by
    intro d _ _ a
    let G (b : Idx) := M b (a 0) * V b (mapData (actOne M) (actJoint M) d)
    have hsum : (∑ b : Fin 1 → Idx, (∏ i, M (b i) (a i)) *
        F b (mapData (actOne M) (actJoint M) d)) = ∑ b, G b := by
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) Idx) _ G (fun b => ?_)
      simp [F, G, Equiv.funUnique]
    rw [hsum]
    exact hV M hM d (a 0)
  intro a
  simpa [F] using parity_of_proper_equivariance 1 F (fun i => nV (i 0)) hh (fun _ => a)

private theorem parity_biv (B : RawBiv) (nB : ∀ a b, NaturalAlt (B a b))
    (hB : ∀ M, Proper M → OutputEqAt 2 M (fun i => B (i 0) (i 1))) :
    ∀ a b, Parity 1 (B a b) := by
  intro a b
  simpa using parity_of_proper_equivariance 2 (fun i => B (i 0) (i 1))
    (fun i => nB (i 0) (i 1)) hB ![a,b]

/-- Four-dimensional proper-Lorentz-equivariant calibrated responses
have exactly the Levi-Civita/Einstein zero set on an open coframe patch.
Internal equivariance is imposed only in the real proper group.
The finite boost, quarter-turn, and central-sign tests are derived. -/
theorem proper_raw_iff_einstein
    (B : RawBiv) (V : RawVec)
    (nB : ∀ a b, NaturalAlt (B a b)) (nV : ∀ a, NaturalAlt (V a))
    (hB : ∀ M, Proper M → OutputEqAt 2 M (fun i => B (i 0) (i 1)))
    (hV : ∀ M, Proper M → VectorEqAt M V)
    (detect : ∀ T : Torsion, (∀ a i j, T a i j = -T a j i) →
      (∀ s a b, RawVacuum.bivectorVolume (restrictBiv B) T s a b = 0) → T = 0)
    (nonzero : ∃ K : Curvature, SkewLeft K ∧ SkewRight K ∧
      (∀ a i j d, bianchiRow K a i j d = 0) ∧
      ∃ s a, VectorContraction.rawVolume (restrictVec V) K s a ≠ 0)
    (E : FieldVacuum.Frame) (Γ : FieldVacuum.Connection) {U : Set FieldVacuum.Point}
    (hU : IsOpen U) (hg : FieldVacuum.LorentzOn U Γ)
    (hframe : ∀ x ∈ U, ∀ i, ContDiffAt ℝ 2 (FieldVacuum.axis E i) x)
    (hdual : ∀ x ∈ U, DifferentiableAt ℝ (fun y => (E y).symm.toContinuousLinearMap) x)
    (H : ℝ) (cal : CalibratedAxes V H) :
    (∀ x ∈ U, originalVolumes B V (FieldVacuum.torsion E Γ x)
      (FieldVacuum.curvature E Γ x) = 0) ↔
      Set.EqOn Γ (FieldVacuum.levi E) U ∧ ∀ x ∈ U, ∀ a b,
        curvatureRicci (FieldVacuum.curvature E (FieldVacuum.levi E) x) a b =
          3 * H^2 * lorentzMetric a b := by
  obtain ⟨boost, spatial⟩ := tests_of_proper_equivariance V nV hV
  exact original_raw_iff_einstein B V nB nV
    (parity_biv B nB hB) (parity_vec V nV hV) detect boost spatial nonzero
    E Γ hU hg hframe hdual H cal

end FieldTheory.Cartan.ProperVacuum
end
