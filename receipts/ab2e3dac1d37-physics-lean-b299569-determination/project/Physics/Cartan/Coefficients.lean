import Mathlib.Algebra.BigOperators.Option
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

section
/-! Two-point interpolation for response coefficients, with no regularity
hypothesis on the function being interpolated. -/

namespace FieldTheory.Cartan.Interpolation

variable {I : Type*} [DecidableEq I]

/-- Affineness in an individual scalar entry, with all other entries fixed. -/
def SeparatelyAffine (f : (I → ℝ) → ℝ) : Prop :=
  ∀ x i t, f (Function.update x i t) =
    (1 - t) * f (Function.update x i 0) + t * f (Function.update x i 1)

/-- Only the entries in S vary; the proof interpolates them one at a time. -/
theorem interpolate_on (f : (I → ℝ) → ℝ) (affine : SeparatelyAffine f)
    (S : Finset I) (fixed : I → ℝ) :
    ∃ p : MvPolynomial I ℝ, ∀ x, MvPolynomial.eval x p =
      f (fun i => if i ∈ S then x i else fixed i) := by
  classical
  induction S using Finset.induction_on generalizing fixed with
  | empty =>
    exact ⟨MvPolynomial.C (f fixed), by simp⟩
  | @insert i S hi ih =>
    obtain ⟨p₀, h₀⟩ := ih (Function.update fixed i 0)
    obtain ⟨p₁, h₁⟩ := ih (Function.update fixed i 1)
    refine ⟨(1 - MvPolynomial.X i) * p₀ + MvPolynomial.X i * p₁, ?_⟩
    intro x
    simp only [map_add, map_mul, map_sub, map_one, MvPolynomial.eval_X, h₀, h₁]
    let y := fun j => if j ∈ S then x j else fixed j
    have eq' (t : ℝ) :
        Function.update y i t = fun j => if j ∈ S then x j else Function.update fixed i t j := by
      funext j
      by_cases hji : j = i
      · subst j
        simp [hi]
      · simp [Function.update, hji, y]
    rw [← eq', ← eq', ← affine y i (x i)]
    congr 1
    funext j
    by_cases hji : j = i
    · subst j
      simp
    · simp [Function.update, hji, y]

/-- In finitely many entries, separate affineness forces polynomiality.
Only two values per entry ever need to be read. -/
theorem polynomial_of_separately_affine [Fintype I]
    (f : (I → ℝ) → ℝ) (h : SeparatelyAffine f) :
    ∃ p : MvPolynomial I ℝ, ∀ x, MvPolynomial.eval x p = f x := by
  obtain ⟨p, hp⟩ := interpolate_on f h Finset.univ 0
  exact ⟨p, by simpa using hp⟩

section Weight

open MvPolynomial
open scoped BigOperators

/-- An entry's weight is 1 if the carrier slot occurs in it, and 0 if
it does not. The formula allows arbitrary natural weights. -/
def weightedDegree (w : I → ℕ) (d : I →₀ ℕ) : ℕ :=
  ∑ i ∈ d.support, w i * d i

private noncomputable def scaleVariables (w : I → ℕ) : MvPolynomial I ℝ →+* MvPolynomial I ℝ :=
  eval₂Hom C (fun i => C ((2 : ℝ) ^ w i) * X i)

private theorem scale_coeff (w : I → ℕ) (d : I →₀ ℕ) (p : MvPolynomial I ℝ) :
    (scaleVariables w p).coeff d = (2 : ℝ) ^ weightedDegree w d * p.coeff d := by
  induction p using MvPolynomial.induction_on' with
  | monomial e a =>
    have em : scaleVariables w (monomial e a) =
        monomial e ((2 : ℝ) ^ weightedDegree w e * a) := by
      rw [scaleVariables, eval₂Hom_monomial, monomial_eq]
      simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod,
        ← pow_mul, Finset.prod_pow_eq_pow_sum, weightedDegree, map_mul, mul_assoc]
      rw [mul_left_comm]
    rw [em]
    by_cases h : e = d <;> simp [coeff_monomial, h]
  | add p q hp hq =>
    simp [hp, hq, mul_add]

/-- One scaling test (by two) in each carrier slot kills every monomial
whose total incidence in that slot is not exactly one. -/
theorem coefficient_has_weight_one (w : I → ℕ) (p : MvPolynomial I ℝ)
    (h : ∀ x : I → ℝ, eval (fun i => (2 : ℝ) ^ w i * x i) p = 2 * eval x p)
    (d : I →₀ ℕ) (hd : p.coeff d ≠ 0) : weightedDegree w d = 1 := by
  have he : scaleVariables w p = C 2 * p := by
    let _ : Infinite ℝ := Infinite.of_injective (fun n : ℕ => (n : ℝ)) (by intro m n h; exact_mod_cast (show (m : ℝ) = (n : ℝ) from h))
    apply MvPolynomial.funext
    intro x
    have hh : eval x (scaleVariables w p) = eval (fun i => (2 : ℝ) ^ w i * x i) p := by
      have hc : (eval x).comp C = RingHom.id ℝ := by
        ext r
        simp
      simp only [scaleVariables, coe_eval₂Hom, eval₂_comp_left, hc]
      change eval₂ (RingHom.id ℝ) _ p = eval₂ (RingHom.id ℝ) _ p
      congr 1
      funext i
      simp
    simpa [hh] using h x
  have hc := congrArg (fun q : MvPolynomial I ℝ => q.coeff d) he
  rw [scale_coeff, coeff_C_mul] at hc
  apply (pow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1))
  change (2 : ℝ) ^ weightedDegree w d = 2 ^ 1
  rw [pow_one]
  exact mul_right_cancel₀ hd hc

end Weight

end FieldTheory.Cartan.Interpolation
end

section
/-! One spare carrier direction is enough to recover row linearity by testing
an alternating output on a sum of two vectors. -/

namespace FieldTheory.Cartan.Naturality

open scoped BigOperators

variable {I U V W : Type*}
variable [Fintype I] [DecidableEq I]
variable [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
variable [Module ℝ U] [Module ℝ V] [Module ℝ W]

/-- Coordinate data for the one-form h and the combined two-forms (T,R). -/
structure Input (J U V : Type*) where
  one : J → U
  two : J → J → V

abbrev Carrier (I : Type*) := Option I → ℝ

/-- Pullback along a list of vectors. The two-form slots are evaluated
bilinearly; antisymmetry is imposed on the given input. -/
def pullback (d : Input (Option I) U V) (x : I → Carrier I) : Input I U V :=
  ⟨fun i => ∑ j, x i j • d.one j,
    fun i j => ∑ a, ∑ b, (x i a * x j b) • d.two a b⟩

/-- In projection naturality the same coordinate rule must evaluate every
pulled-back list against the ambient multilinear response. -/
def Matches (F : Input I U V → W) (d : Input (Option I) U V)
    (eval : MultilinearMap ℝ (fun _ : I => Carrier I) W) : Prop :=
  ∀ x, F (pullback d x) = eval x

private def axis (a : Option I) : Carrier I := Pi.single a 1

private def originalAxes : I → Carrier I := fun i => axis (some i)

/-- On elementary axes the abstract pullback really does pick out one
coefficient (h) or the corresponding pair of coefficients (T,R). -/
theorem pullback_axes (d : Input (Option I) U V) (x : I → Option I) :
    pullback d (fun i => axis (x i)) =
      ⟨fun i => d.one (x i), fun i j => d.two (x i) (x j)⟩ := by
  simp [pullback, axis, Pi.single_apply, mul_ite, ite_smul]

/-- Replacing one row leaves all entries disjoint from that slot unchanged.
The incident entries receive the same linear combination, and alternation
annuls the entry with the selected slot in both positions. -/
theorem pullback_mixed_row (d : Input (Option I) U V)
    (hdiag : ∀ q, d.two q q = 0)
    (hcross : ∀ q, d.two (some q) none = -d.two none (some q))
    (i : I) (c e : ℝ) :
    pullback d (Function.update originalAxes i (c • axis (some i) + e • axis none)) =
      ⟨fun j => if j = i then c • d.one (some i) + e • d.one none else d.one (some j),
        fun j k => if j = i then
          if k = i then 0 else c • d.two (some i) (some k) + e • d.two none (some k)
        else if k = i then c • d.two (some j) (some i) + e • d.two (some j) none
        else d.two (some j) (some k)⟩ := by
  unfold pullback

  congr 1
  · funext j
    by_cases hj : j = i <;>
      simp [Function.update, hj, axis, originalAxes, Pi.single_apply,
        ite_smul, add_smul, Finset.sum_add_distrib]
  · funext j k
    by_cases hj : j = i <;> by_cases hk : k = i <;>
      simp [Function.update, hj, hk, axis, originalAxes, Pi.single_apply,
        ite_smul, add_smul, Finset.sum_add_distrib, add_mul, mul_add,
        mul_ite, ite_mul, hdiag, hcross, mul_comm c e]

/-- Fix all entries disjoint from i, and freely replace the one-form value
and the list of two-form values incident to i. -/
def replaceRow (fixed : Input I U V) (i : I) (r : U × (I → V)) : Input I U V :=
  ⟨fun j => if j = i then r.1 else fixed.one j,
    fun j k => if j = i then if k = i then 0 else r.2 k
      else if k = i then -r.2 j else fixed.two j k⟩

private def extendRows (fixed : Input I U V) (i : I) (r s : U × (I → V)) :
    Input (Option I) U V :=
  ⟨fun q => match q with
    | none => s.1
    | some j => (replaceRow fixed i r).one j,
    fun p q => match p, q with
    | none, none => 0
    | none, some j => s.2 j
    | some j, none => -s.2 j
    | some j, some k => (replaceRow fixed i r).two j k⟩

private theorem replace_from_extension (fixed : Input I U V)
    (hdiag : ∀ i, fixed.two i i = 0) (i : I) (r s : U × (I → V)) (c e : ℝ) :
    pullback (extendRows fixed i r s)
      (Function.update originalAxes i (c • axis (some i) + e • axis none)) =
      replaceRow fixed i (c • r + e • s) := by
  have hd (q : Option I) : (extendRows fixed i r s).two q q = 0 := by
    cases q with
    | none => rfl
    | some q =>
      by_cases h : q = i <;> simp [extendRows, replaceRow, hdiag, h]
  have hc (q : I) :
      (extendRows fixed i r s).two (some q) none = -(extendRows fixed i r s).two none (some q) := rfl
  rw [pullback_mixed_row _ hd hc]
  unfold replaceRow
  congr 1
  · funext j
    by_cases hj : j = i <;> simp [extendRows, replaceRow, hj]
  · funext j k
    by_cases hj : j = i <;> by_cases hk : k = i <;>
      simp [extendRows, replaceRow, hj, hk, smul_neg, add_comm]

/-- An evaluation rule commuting with all carrier pullbacks must be linear
in each complete row of input data, with the other rows' disjoint entries
held fixed. No separate differentiability or polynomial assumption is used. -/
theorem row_linearity (F : Input I U V → W)
    (natural : ∀ d : Input (Option I) U V,
      (∀ q, d.two q q = 0) →
      (∀ q p, d.two q p = -d.two p q) →
      ∃ eval : MultilinearMap ℝ (fun _ : I => Carrier I) W, Matches F d eval)
    (fixed : Input I U V) (hdiag : ∀ q, fixed.two q q = 0)
    (hskew : ∀ q p, fixed.two q p = -fixed.two p q)
    (i : I) (r s : U × (I → V)) (c e : ℝ) :
    F (replaceRow fixed i (c • r + e • s)) =
      c • F (replaceRow fixed i r) + e • F (replaceRow fixed i s) := by
  let d := extendRows fixed i r s
  have hd (q : Option I) : d.two q q = 0 := by
    cases q with
    | none => rfl
    | some q =>
      by_cases h : q = i <;> simp [d, extendRows, replaceRow, hdiag, h]
  have hs (q p : Option I) : d.two q p = -d.two p q := by
    cases q <;> cases p <;> simp [d, extendRows]
    rename_i q p
    by_cases hq : q = i <;> by_cases hp : p = i <;>
      simp [replaceRow, hq, hp]
    exact hskew q p
  obtain ⟨eval, he⟩ := natural d hd hs
  have h := replace_from_extension fixed hdiag i r s c e
  have hr := replace_from_extension fixed hdiag i r s 1 0
  have hs' := replace_from_extension fixed hdiag i r s 0 1
  rw [← h, ← show pullback d (Function.update originalAxes i (axis (some i))) =
      replaceRow fixed i r by simpa [d] using hr,
    ← show pullback d (Function.update originalAxes i (axis none)) =
      replaceRow fixed i s by simpa [d] using hs']
  unfold Matches at he
  change F (pullback d _) = _
  simp only [he, eval.map_update_add, eval.map_update_smul]

end FieldTheory.Cartan.Naturality
end

section
/-! Independent entries of one alternating carrier array. -/

namespace FieldTheory.Cartan.Coordinates

open FieldTheory.Cartan.Naturality FieldTheory.Cartan.Interpolation

variable {I U V : Type*} [LinearOrder I] [DecidableEq U] [DecidableEq V]

abbrev Entry (I U V : Type*) [LT I] := (I × U) ⊕ ({p : I × I // p.1 < p.2} × V)

def firstSlot (c : Entry I U V) : I :=
  match c with
  | .inl p => p.1
  | .inr p => p.1.val.1

def decode (x : Entry I U V → ℝ) : Input I (U → ℝ) (V → ℝ) :=
  ⟨fun i u => x (.inl (i,u)), fun i j v =>
    if h : i < j then x (.inr (⟨(i, j), h⟩, v))
    else if h : j < i then -x (.inr (⟨(j, i), h⟩, v)) else 0⟩

omit [DecidableEq U] [DecidableEq V] in
theorem decode_diag (x : Entry I U V → ℝ) (i : I) : (decode x).two i i = 0 := by
  funext v
  simp [decode]

omit [DecidableEq U] [DecidableEq V] in
theorem decode_skew (x : Entry I U V → ℝ) (i j : I) :
    (decode x).two i j = -(decode x).two j i := by
  funext v
  rcases lt_trichotomy i j with h | h | h
  · simp [decode, h, not_lt_of_ge h.le]
  · subst j
    simp [decode]
  · simp [decode, h, not_lt_of_ge h.le]

private def readRow (d : Input I (U → ℝ) (V → ℝ)) (i : I) : (U → ℝ) × (I → V → ℝ) :=
  (d.one i, d.two i)

private theorem update_line (x : Entry I U V → ℝ) (a b : Entry I U V) (t : ℝ) :
    Function.update x a t b =
      (1 - t) * Function.update x a 0 b + t * Function.update x a 1 b := by
  by_cases h : b = a
  · simp [Function.update, h]
  · simp [Function.update, h]
    ring

private theorem update_eq_else (x : Entry I U V → ℝ) (a b : Entry I U V) (t : ℝ)
    (h : firstSlot b ≠ firstSlot a) :
    Function.update x a t b = x b :=
  Function.update_of_ne (fun he => h (congrArg firstSlot he)) _ _

private theorem decode_update_two (x : Entry I U V → ℝ) (a : Entry I U V) (t : ℝ) (j k : I) :
    (decode (Function.update x a t)).two j k =
      (1 - t) • (decode (Function.update x a 0)).two j k +
        t • (decode (Function.update x a 1)).two j k := by
  funext v
  simp only [decode, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · exact update_line x a _ t
  · rw [update_line x a _ t]
    ring
  · ring

private theorem replace_update (x : Entry I U V → ℝ) (a : Entry I U V) (t : ℝ) :
    decode (Function.update x a t) =
      replaceRow (decode x) (firstSlot a)
        ((1 - t) • readRow (decode (Function.update x a 0)) (firstSlot a) +
           t • readRow (decode (Function.update x a 1)) (firstSlot a)) := by
  unfold decode replaceRow
  congr 1
  · funext j u
    by_cases h : j = firstSlot a
    · subst j
      rw [ite_eq_left rfl]
      exact update_line x a _ t
    · rw [ite_eq_right h]
      exact update_eq_else x a (.inl (j,u)) t h
  · funext j k
    by_cases hj : j = firstSlot a
    · subst j
      rw [ite_eq_left rfl]
      by_cases hk : k = firstSlot a
      · subst k
        funext v
        simp
      · rw [ite_eq_right hk]
        exact decode_update_two x a t (firstSlot a) k
    · rw [ite_eq_right hj]
      by_cases hk : k = firstSlot a
      · subst k
        rw [ite_eq_left rfl]
        change (decode (Function.update x a t)).two j (firstSlot a) = _
        rw [decode_skew (Function.update x a t) j (firstSlot a)]
        exact congrArg Neg.neg (decode_update_two x a t (firstSlot a) j)
      · rw [ite_eq_right hk]
        change (decode (Function.update x a t)).two j k = (decode x).two j k
        funext v
        simp only [decode]
        split_ifs
        · rename_i h
          exact update_eq_else x a (.inr (⟨(j,k), h⟩,v)) t hj
        · rename_i _ h
          congr 1
          exact update_eq_else x a (.inr (⟨(k,j), h⟩,v)) t hk
        · rfl

omit [DecidableEq U] [DecidableEq V] in
private theorem replace_read (fixed d : Input I (U → ℝ) (V → ℝ))
    (hdiag : ∀ i, d.two i i = 0) (hskew : ∀ i j, d.two i j = -d.two j i)
    (i : I) (h₁ : ∀ j, j ≠ i → d.one j = fixed.one j)
    (h₂ : ∀ j k, j ≠ i → k ≠ i → d.two j k = fixed.two j k) :
    replaceRow fixed i (readRow d i) = d := by
  cases d with
  | mk one two =>
    unfold replaceRow
    congr 1
    · funext j
      by_cases hj : j = i
      · subst j
        simp [readRow]
      · exact (ite_eq_right hj).trans (h₁ j hj).symm
    · funext j k
      by_cases hj : j = i
      · subst j
        by_cases hk : k = i
        · subst k
          simpa using (hdiag i).symm
        · simp [readRow, hk]
      · by_cases hk : k = i
        · subst k
          simpa [readRow, hj] using (hskew j i).symm
        · exact (ite_eq_right hj).trans ((ite_eq_right hk).trans (h₂ j k hj hk).symm)

/-- Every scalar coordinate of a natural response on arbitrarily many labelled 1- and
2-form components is separately affine in the independent scalar inputs. -/
theorem natural_separately_affine [Fintype I] (F : Input I (U → ℝ) (V → ℝ) → ℝ)
    (natural : ∀ d : Input (Option I) (U → ℝ) (V → ℝ),
      (∀ q, d.two q q = 0) →
      (∀ q p, d.two q p = -d.two p q) →
      ∃ eval : MultilinearMap ℝ (fun _ : I => Carrier I) ℝ, Matches F d eval) :
    SeparatelyAffine (fun x => F (decode x)) := by
  intro x a t
  dsimp only
  rw [replace_update x a t, row_linearity F natural _ (decode_diag x) (decode_skew x)]
  have he (c : ℝ) : replaceRow (decode x) (firstSlot a)
      (readRow (decode (Function.update x a c)) (firstSlot a)) =
      decode (Function.update x a c) := by
    apply replace_read _ _ (decode_diag _) (decode_skew _)
    · intro j hj
      funext u
      exact update_eq_else x a (.inl (j,u)) c hj
    · intro j k hj hk
      funext v
      simp only [decode]
      split_ifs
      · rename_i h
        exact update_eq_else x a (.inr (⟨(j,k), h⟩,v)) c hj
      · rename_i _ h
        congr 1
        exact update_eq_else x a (.inr (⟨(k,j), h⟩,v)) c hk
      · rfl
  rw [he 0, he 1]
  rfl

/-- Entry incidence in one carrier slot. Two-form entries use two distinct slots. -/
def incidence (i : I) (a : Entry I U V) : ℕ :=
  match a with
  | .inl p => if i = p.1 then 1 else 0
  | .inr p => if i = p.1.val.1 ∨ i = p.1.val.2 then 1 else 0

omit [DecidableEq U] [DecidableEq V] in
private theorem decode_scale (x : Entry I U V → ℝ) (i : I) :
    decode (fun a => (2 : ℝ) ^ incidence i a * x a) =
      replaceRow (decode x) i ((2 : ℝ) • readRow (decode x) i) := by
  unfold decode replaceRow
  congr 1
  · funext j u
    by_cases hj : j = i
    · subst j
      simp [incidence, readRow]
    · simp [incidence, hj, Ne.symm hj]
  · funext j k
    by_cases hj : j = i
    · subst j
      by_cases hk : k = i
      · subst k
        funext v
        simp
      · rw [ite_eq_left rfl, ite_eq_right hk]
        funext v
        simp only [readRow, Prod.smul_mk, Pi.smul_apply]
        change (decode (fun a => (2 : ℝ) ^ incidence i a * x a)).two i k v = (2 : ℝ) * (decode x).two i k v
        simp only [decode]
        split_ifs <;> simp [incidence, mul_neg]
    · by_cases hk : k = i
      · subst k
        rw [ite_eq_right hj, ite_eq_left rfl]
        funext v
        simp only [readRow, Prod.smul_mk, Pi.smul_apply]
        change (decode (fun a => (2 : ℝ) ^ incidence i a * x a)).two j i v = -((2 : ℝ) * (decode x).two i j v)
        rw [decode_skew]
        simp only [decode]
        split_ifs <;> simp [incidence, mul_neg]
      · rw [ite_eq_right hj, ite_eq_right hk]
        funext v
        change (decode (fun a => (2 : ℝ) ^ incidence i a * x a)).two j k v = (decode x).two j k v
        simp only [decode]
        split_ifs <;> simp [incidence, Ne.symm hj, Ne.symm hk]

/-- Natural scalar responses on finite families of one- and alternating two-forms are
polynomial on independent entries, and every nonzero monomial uses
each carrier slot once. This is the disjoint-incidence reduction prior to
identifying alternating monomials with wedges. -/
theorem natural_polynomial [Fintype I] [Fintype U] [Fintype V] (F : Input I (U → ℝ) (V → ℝ) → ℝ)
    (natural : ∀ d : Input (Option I) (U → ℝ) (V → ℝ),
      (∀ q, d.two q q = 0) →
      (∀ q p, d.two q p = -d.two p q) →
      ∃ eval : MultilinearMap ℝ (fun _ : I => Carrier I) ℝ, Matches F d eval) :
    ∃ p : MvPolynomial (Entry I U V) ℝ, (∀ x, MvPolynomial.eval x p = F (decode x)) ∧
      ∀ d, p.coeff d ≠ 0 → ∀ i, weightedDegree (incidence i) d = 1 := by
  classical
  obtain ⟨p, he⟩ := polynomial_of_separately_affine _ (natural_separately_affine F natural)
  refine ⟨p, he, fun d hd i => coefficient_has_weight_one _ _ ?_ d hd⟩
  intro x
  rw [he, he, decode_scale]
  have hr := row_linearity F natural (decode x) (decode_diag x) (decode_skew x) i
    (readRow (decode x) i) 0 2 0
  simp only [zero_smul, add_zero, smul_eq_mul] at hr
  rw [hr, replace_read _ _ (decode_diag x) (decode_skew x) i
    (fun _ _ => rfl) (fun _ _ _ _ => rfl)]
  simp

end FieldTheory.Cartan.Coordinates
end

section
/-! The polynomial and alternating stages applied to the same response. -/

namespace FieldTheory.Cartan.WedgeExpansion

open FieldTheory.Cartan.Naturality FieldTheory.Cartan.Coordinates FieldTheory.Cartan.Interpolation

open scoped BigOperators

variable {I U V : Type*} [LinearOrder I]

/-- Independent coefficient readout; complementary entries are determined by
alternation and do not need separate coordinate functions. -/
def encode (d : Input I (U → ℝ) (V → ℝ)) : Entry I U V → ℝ
  | .inl (i,u) => d.one i u
  | .inr (p,v) => d.two p.val.1 p.val.2 v

theorem decode_encode (d : Input I (U → ℝ) (V → ℝ))
    (hdiag : ∀ i, d.two i i = 0) (hskew : ∀ i j, d.two i j = -d.two j i) :
    decode (encode d) = d := by
  cases d with
  | mk one two =>
    unfold decode
    congr 1
    funext i j v
    rcases lt_trichotomy i j with h | h | h
    · simp [h, encode]
    · subst j
      have hz := congrFun (hdiag i) v
      simpa using hz.symm
    · simp [not_lt_of_ge h.le, h, encode]
      exact (congrFun (hskew i j) v).symm

variable [Fintype I]

variable [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

omit [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] in
/-- The number of carrier arguments equals the sum of the degree of each
input factor: one for a coframe entry, two for a curvature or torsion entry. -/

theorem total_carrier_degree (m : Entry I U V →₀ ℕ)
    (hm : ∀ i, weightedDegree (incidence i) m = 1) :
    ∑ a ∈ m.support, (match a with
      | .inl _ => m a
      | .inr _ => 2 * m a) = Fintype.card I := by
  classical
  have hcard (a : Entry I U V) : (∑ i : I, incidence i a) =
      match a with | .inl _ => 1 | .inr _ => 2 := by
    cases a with
    | inl p =>
      rcases p with ⟨i, u⟩
      simp [incidence]
    | inr p =>
      rcases p with ⟨⟨⟨i, j⟩, h⟩, v⟩
      have hne : i ≠ j := h.ne
      have split (k : I) :
          (if k = i ∨ k = j then 1 else 0 : ℕ) =
            (if k = i then 1 else 0) + (if k = j then 1 else 0) := by
        by_cases hi : k = i <;> by_cases hj : k = j <;> simp_all
      simp [incidence, split, Finset.sum_add_distrib]
  calc
    _ = ∑ a ∈ m.support, ∑ i : I, incidence i a * m a := by
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← Finset.sum_mul, hcard a]
      cases a <;> simp
    _ = ∑ i : I, weightedDegree (incidence i) m := Finset.sum_comm
    _ = _ := by simp [hm]

end FieldTheory.Cartan.WedgeExpansion
end

section
/-! In the four-dimensional carrier there is at most one two-form factor.
For fixed coframe this leaves a genuinely affine response, not a formal
expansion whose two-form linearity is still assumed. -/

namespace FieldTheory.Cartan.ResponseCollapse

open FieldTheory.Cartan.Naturality FieldTheory.Cartan.Coordinates FieldTheory.Cartan.Interpolation
  FieldTheory.Cartan.WedgeExpansion
open scoped BigOperators

variable {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

abbrev Entry3 (U W : Type*) := Entry (Fin 3) U W
abbrev Right (W : Type*) := {p : Fin 3 × Fin 3 // p.1 < p.2} × W

omit [Fintype U] [Fintype W] in
private theorem only_one_right (m : Entry3 U W →₀ ℕ)
    (hd : ∀ i, weightedDegree (incidence i) m = 1) (a : Right W)
    (ha : Sum.inr a ∈ m.support) :
    m (Sum.inr a) = 1 ∧ ∀ b : Right W, b ≠ a → m (Sum.inr b) = 0 := by
  classical
  let weight (e : Entry3 U W) : ℕ := match e with
    | .inl _ => m e
    | .inr _ => 2 * m e
  have htotal : ∑ e ∈ m.support, weight e = 3 := by
    rw [← Fintype.card_fin 3]
    refine Eq.trans ?_ (total_carrier_degree m hd)
    apply Finset.sum_congr rfl
    intro e _
    cases e <;> rfl
  have ha' : m (Sum.inr a) ≠ 0 := Finsupp.mem_support_iff.mp ha
  have hbound := Finset.single_le_sum (f := weight)
    (fun b _ => Nat.zero_le (weight b)) ha
  change 2 * m (Sum.inr a) ≤ _ at hbound
  rw [htotal] at hbound
  have hone : m (Sum.inr a) = 1 := by omega
  refine ⟨hone, fun b hb => ?_⟩
  by_contra hnon
  have hbs : Sum.inr b ∈ m.support := Finsupp.mem_support_iff.mpr hnon
  have hab (h : (Sum.inr a : Entry3 U W) = Sum.inr b) : False :=
    hb (Sum.inr.inj h).symm
  have hle := Finset.sum_le_sum_of_subset (f := weight)
    (show {Sum.inr a, Sum.inr b} ⊆ m.support by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact ha
      · exact hbs)
  rw [htotal, Finset.sum_pair (fun h => hab h), show weight (Sum.inr a) = 2 by simp [weight, hone]] at hle
  change 2 + 2 * m (Sum.inr b) ≤ 3 at hle
  omega

def readings (x : Fin 3 × U → ℝ) (y : Right W → ℝ) : Entry3 U W → ℝ
  | .inl u => x u
  | .inr w => y w

omit [Fintype U] in
private theorem monomial_affine (m : Entry3 U W →₀ ℕ)
    (hd : ∀ i, weightedDegree (incidence i) m = 1)
    (x : Fin 3 × U → ℝ) (y z : Right W → ℝ) (r s : ℝ) :
    m.prod (fun e j => readings x (r • y + s • z) e ^ j) =
      r * m.prod (fun e j => readings x y e ^ j) +
      s * m.prod (fun e j => readings x z e ^ j) +
      (1 - r - s) * m.prod (fun e j => readings x (0 : Right W → ℝ) e ^ j) := by
  classical
  by_cases hex : ∃ a : Right W, Sum.inr a ∈ m.support
  · obtain ⟨a, ha⟩ := hex
    obtain ⟨hone, only⟩ := only_one_right m hd a ha
    let left := ∏ e ∈ m.support.erase (.inr a), readings x (0 : Right W → ℝ) e ^ m e
    have hprod (v : Right W → ℝ) :
        m.prod (fun e j => readings x v e ^ j) = left * v a := by
      unfold Finsupp.prod
      rw [← Finset.prod_erase_mul _ _ ha]
      simp only [readings, hone, pow_one]
      congr 1
      apply Finset.prod_congr rfl
      intro e he
      cases e with
      | inl u => rfl
      | inr b =>
        have hb : b ≠ a := fun h => (Finset.mem_erase.mp he).1 (congrArg Sum.inr h)
        simp [only b hb]
    simp only [hprod, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    ring
  · let left := m.prod (fun e j => readings x (0 : Right W → ℝ) e ^ j)
    have hprod (v : Right W → ℝ) :
        m.prod (fun e j => readings x v e ^ j) = left := by
      unfold Finsupp.prod
      apply Finset.prod_congr rfl
      intro e he
      cases e with
      | inl u => rfl
      | inr b => exact (hex ⟨b, he⟩).elim
    simp only [hprod]
    ring

/-- The finite carrier restriction of the naturality condition. -/
def Natural (F : Input (Fin 3) (U → ℝ) (W → ℝ) → ℝ) : Prop :=
  ∀ d : Input (Option (Fin 3)) (U → ℝ) (W → ℝ),
    (∀ q, d.two q q = 0) →
    (∀ q p, d.two q p = -d.two p q) →
    ∃ eval : MultilinearMap ℝ (fun _ : Fin 3 => Carrier (Fin 3)) ℝ, Matches F d eval

/-- Carrier naturality alone makes each scalar component affine in the
combined torsion and curvature entries with the one-form input fixed. -/
theorem affine_two_form (F : Input (Fin 3) (U → ℝ) (W → ℝ) → ℝ)
    (natural : Natural F)
    (x : Fin 3 × U → ℝ) (y z : Right W → ℝ) (r s : ℝ) :
    F (decode (readings x (r • y + s • z))) =
      r * F (decode (readings x y)) + s * F (decode (readings x z)) +
      (1 - r - s) * F (decode (readings x (0 : Right W → ℝ))) := by
  obtain ⟨p, hp, hd⟩ := natural_polynomial F natural
  simp only [← hp]
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [MvPolynomial.eval_sum, MvPolynomial.eval_monomial, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  rw [monomial_affine m (hd m (MvPolynomial.mem_support_iff.mp hm)) x y z r s]
  ring

omit [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W] in
/-- The same naturality implies oddness under negating the coframe alone:
all three carrier arguments change sign, while the two-form pullback is even. -/
theorem odd_coframe (F : Input (Fin 3) (U → ℝ) (W → ℝ) → ℝ)
    (natural : Natural F)
    (x : Fin 3 × U → ℝ) (y : Right W → ℝ) :
    F (decode (readings (-x) y)) = -F (decode (readings x y)) := by
  let d₀ := decode (readings x y)
  let d : Input (Option (Fin 3)) (U → ℝ) (W → ℝ) :=
    ⟨fun i => i.elim 0 d₀.one, fun i j => i.elim 0 (fun k => j.elim 0 (d₀.two k))⟩
  have hd (i : Option (Fin 3)) : d.two i i = 0 := by
    cases i with
    | none => rfl
    | some i => exact decode_diag _ i
  have hs (i j : Option (Fin 3)) : d.two i j = -d.two j i := by
    cases i <;> cases j
    · simp [d]
    · simp [d]
    · simp [d]
    · exact decode_skew _ _ _
  obtain ⟨A, hA⟩ := natural d hd hs
  let e : Fin 3 → Carrier (Fin 3) := fun i => Pi.single (some i) 1
  have base : pullback d e = d₀ := pullback_axes d fun i => some i
  have neg : pullback d (fun i => (-1 : ℝ) • e i) = decode (readings (-x) y) := by
    have he i j : e i j = if j = some i then 1 else 0 := Pi.single_apply _ _ _
    unfold pullback
    congr 1
    · funext i u
      simp [he, d, d₀, decode, readings, ite_smul]
      simp [ite_apply]
    · funext i j
      simp [he, d, d₀, ite_smul, mul_ite]
      rfl
  rw [← neg, ← show F d₀ = F (decode (readings x y)) by rfl, ← base, hA, hA,
    A.map_smul_univ]
  norm_num [Fin.prod_univ_succ]

section Split

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

private def join (t : Right A → ℝ) (k : Right B → ℝ) : Right (A ⊕ B) → ℝ
  | (p, .inl a) => t (p, a)
  | (p, .inr b) => k (p, b)

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
private theorem join_smul_add (t t' : Right A → ℝ) (k k' : Right B → ℝ) (r s : ℝ) :
    join (r • t + s • t') (r • k + s • k') =
      r • join t k + s • join t' k' := by
  funext w
  rcases w with ⟨p, a | b⟩ <;> rfl

def evalPair (F : Input (Fin 3) (U → ℝ) (A ⊕ B → ℝ) → ℝ)
    (x : Fin 3 × U → ℝ) (t : Right A → ℝ) (r : Right B → ℝ) : ℝ :=
  F (decode (readings x (join t r)))

/-- Internal central sign on the bivector output kills the entire curvature
and constant channels. On the vector output it kills the torsion channel;
calibration then changes the surviving curvature evaluation to its linear
increment from the calibrated background. -/
theorem separate_calibrated_channels
    (V E : Input (Fin 3) (U → ℝ) (A ⊕ B → ℝ) → ℝ)
    (nV : Natural V) (nE : Natural E)
    (x : Fin 3 × U → ℝ) (r₀ : Right B → ℝ)
    (parV : ∀ t r, evalPair V (-x) (-t) r = evalPair V x t r)
    (parE : ∀ t r, evalPair E (-x) (-t) r = -evalPair E x t r)
    (cal : evalPair E x 0 r₀ = 0) :
    (∀ t r, evalPair V x t r = evalPair V x t 0) ∧
      (∀ t k, evalPair E x t (r₀ + k) = evalPair E x 0 k - evalPair E x 0 0) := by
  have affine (F : Input (Fin 3) (U → ℝ) (A ⊕ B → ℝ) → ℝ) (nF : Natural F)
      (t t' : Right A → ℝ) (k k' : Right B → ℝ) (r s : ℝ) :
      evalPair F x (r • t + s • t') (r • k + s • k') =
        r * evalPair F x t k + s * evalPair F x t' k' +
          (1 - r - s) * evalPair F x 0 0 := by
    have hzero : join (0 : Right A → ℝ) (0 : Right B → ℝ) = 0 := by
      funext w
      rcases w with ⟨p, a | b⟩ <;> rfl
    unfold evalPair
    rw [join_smul_add, hzero]
    exact affine_two_form F nF x (join t k) (join t' k') r s
  have split (F : Input (Fin 3) (U → ℝ) (A ⊕ B → ℝ) → ℝ) (nF : Natural F)
      (t : Right A → ℝ) (r : Right B → ℝ) :
      evalPair F x t r = evalPair F x t 0 + evalPair F x 0 r - evalPair F x 0 0 := by
    simpa [sub_eq_add_neg] using affine F nF t 0 0 r 1 1
  have invV (t : Right A → ℝ) (r : Right B → ℝ) :
      evalPair V x (-t) r = -evalPair V x t r := by
    have h := parV t r
    unfold evalPair at h
    rw [odd_coframe V nV] at h
    linarith [show -evalPair V x (-t) r = evalPair V x t r from h]
  have invE (t : Right A → ℝ) (r : Right B → ℝ) :
      evalPair E x (-t) r = evalPair E x t r := by
    have h := parE t r
    unfold evalPair at h
    rw [odd_coframe E nE] at h
    exact (neg_inj.mp h)
  constructor
  · intro t r
    have hz (r : Right B → ℝ) : evalPair V x 0 r = 0 := by
      have h := invV 0 r
      rw [neg_zero] at h
      linarith
    rw [split V nV t r, hz r, hz 0]
    ring
  · intro t k
    have hneg := affine E nE t (0 : Right A → ℝ) 0 0 (-1) 0
    simp only [zero_smul, add_zero, neg_one_smul, zero_mul, neg_zero] at hneg
    have ht : evalPair E x t 0 = evalPair E x 0 0 := by linarith [invE t 0]
    rw [split E nE t (r₀ + k), ht]
    have hshift := affine E nE (0 : Right A → ℝ) 0 r₀ k 1 1
    simp only [one_smul, add_zero, one_mul] at hshift
    linarith

end Split

end FieldTheory.Cartan.ResponseCollapse
end

section
/-! Extract the mixed coefficient from raw response evaluations using
sparse coframe and two-form slots. No derivative of the response is used. -/

namespace FieldTheory.Cartan.CoefficientExtraction

open FieldTheory.Cartan.Naturality FieldTheory.Cartan.Coordinates FieldTheory.Cartan.ResponseCollapse
open scoped BigOperators

variable {U V : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]

abbrev Data := Input (Fin 3) U V

def NaturalAlt (F : Data (U := U) (V := V) → ℝ) : Prop :=
  ∀ d : Input (Option (Fin 3)) U V, (∀ i, d.two i i = 0) →
    (∀ i j, d.two i j = -d.two j i) →
    ∃ A : (Carrier (Fin 3)) [⋀^(Fin 3)]→ₗ[ℝ] ℝ, ∀ x, F (pullback d x) = A x

def sparse (h : U) (v : V) : Data (U := U) (V := V) :=
  ⟨fun i => if i = 0 then h else 0,
    fun i j => if i = 1 ∧ j = 2 then v else if i = 2 ∧ j = 1 then -v else 0⟩

def coefficient (F : Data (U := U) (V := V) → ℝ) (h : U) (v : V) : ℝ :=
  F (sparse h v)

omit [Module ℝ U] [Module ℝ V] in
private theorem sparse_diag (h : U) (v : V) (i : Fin 3) : (sparse h v).two i i = 0 := by
  fin_cases i <;> simp [sparse]

omit [Module ℝ U] [Module ℝ V] in
private theorem sparse_skew (h : U) (v : V) (i j : Fin 3) :
    (sparse h v).two i j = -(sparse h v).two j i := by
  fin_cases i <;> fin_cases j <;> simp [sparse]

private theorem row (F : Data (U := U) (V := V) → ℝ) (nF : NaturalAlt F)
    (d : Data) (hd : ∀ i, d.two i i = 0) (hs : ∀ i j, d.two i j = -d.two j i)
    (i : Fin 3) (a b : U × (Fin 3 → V)) (r s : ℝ) :
    F (replaceRow d i (r • a + s • b)) =
      r * F (replaceRow d i a) + s * F (replaceRow d i b) := by
  apply row_linearity F ?_ d hd hs i a b r s
  intro e d₀ sk
  obtain ⟨A, hp⟩ := nF e d₀ sk
  exact ⟨A.toMultilinearMap, hp⟩

omit [Module ℝ U] [Module ℝ V] in
private theorem sparse_replace_h (h h' : U) (v : V) :
    replaceRow (sparse h v) 0 (h', 0) = sparse h' v := by
  unfold replaceRow sparse
  congr 1
  · funext i
    fin_cases i <;> simp
  · funext i j
    fin_cases i <;> fin_cases j <;> simp

private def outgoing (v : V) (j : Fin 3) : V := if j = 2 then v else 0

omit [Module ℝ U] [Module ℝ V] in
private theorem sparse_replace_two (h : U) (v v' : V) :
    replaceRow (sparse h v) 1 (0, outgoing v') = sparse h v' := by
  unfold replaceRow sparse
  congr 1
  · funext i
    fin_cases i <;> simp
  · funext i j
    fin_cases i <;> fin_cases j <;> simp [outgoing]

/-- Testing once on three independent carrier slots extracts a bilinear
coefficient, already with the normalization of wedge evaluation. -/
def coefficientBilinear (F : Data (U := U) (V := V) → ℝ) (nF : NaturalAlt F) :
    U →ₗ[ℝ] V →ₗ[ℝ] ℝ where
  toFun h :=
    { toFun := coefficient F h
      map_add' := by
        intro a b
        have h := row F nF (sparse h a) (sparse_diag h a) (sparse_skew h a) 1
          (0, outgoing a) (0, outgoing b) 1 1
        simp only [one_smul, one_mul, Prod.mk_add_mk, zero_add] at h
        have hout : outgoing a + outgoing b = outgoing (a + b) := by
          funext j
          by_cases hj : j = 2 <;> simp [outgoing, hj]
        rw [hout, sparse_replace_two, sparse_replace_two, sparse_replace_two] at h
        exact h
      map_smul' := by
        intro r a
        have h := row F nF (sparse h a) (sparse_diag h a) (sparse_skew h a) 1
          (0, outgoing a) (0, outgoing a) r 0
        simp only [zero_smul, add_zero, zero_mul, Prod.smul_mk, smul_zero] at h
        have hout : r • outgoing a = outgoing (r • a) := by
          funext j
          by_cases hj : j = 2 <;> simp [outgoing, hj]
        rw [hout, sparse_replace_two, sparse_replace_two] at h
        exact h }
  map_add' := by
    intro a b
    ext v
    have h := row F nF (sparse a v) (sparse_diag a v) (sparse_skew a v) 0
      (a, 0) (b, 0) 1 1
    simp only [one_smul, one_mul, Prod.mk_add_mk, add_zero] at h
    rw [sparse_replace_h, sparse_replace_h, sparse_replace_h] at h
    exact h
  map_smul' := by
    intro r a
    ext v
    have h := row F nF (sparse a v) (sparse_diag a v) (sparse_skew a v) 0
      (a, 0) (a, 0) r 0
    simp only [zero_smul, add_zero, zero_mul, Prod.smul_mk, smul_zero] at h
    rw [sparse_replace_h, sparse_replace_h] at h
    exact h

section Reconstruct

def centered (F : Data (U := U) (V := V) → ℝ)
    (h : Fin 3 → U) (v : Fin 3 → Fin 3 → V) : ℝ := F ⟨h, v⟩ - F ⟨h, 0⟩

private theorem zero_without_row (F : Data (U := U) (V := V) → ℝ) (nF : NaturalAlt F)
    (d : Data (U := U) (V := V)) (hd : ∀ i, d.two i i = 0)
    (hs : ∀ i j, d.two i j = -d.two j i) (i : Fin 3) :
    F (replaceRow d i 0) = 0 := by
  simpa using row F nF d hd hs i 0 0 0 0

private theorem sparse_from_centered
    (F : Data (U := U) (V := V) → ℝ) (nF : NaturalAlt F)
    (h : Fin 3 → U) (v : V) :
    centered F h (sparse (0 : U) v).two = coefficient F (h 0) v := by
  let z := (sparse (0 : U) v).two
  let d : Data (U := U) (V := V) := ⟨h, z⟩
  have hd (i : Fin 3) : d.two i i = 0 := sparse_diag (0 : U) v i
  have hs (i j : Fin 3) : d.two i j = - d.two j i := sparse_skew (0 : U) v i j
  let h' : Fin 3 → U := fun i => if i = 1 then 0 else h i
  have d1 : replaceRow d 1 (h 1, 0) = ⟨h, 0⟩ := by
    unfold replaceRow d
    congr 1
    · funext i
      by_cases hi : i = 1 <;> simp [hi]
    · funext i j
      fin_cases i <;> fin_cases j <;> simp [z, sparse]
  have d2 : replaceRow d 1 (0, outgoing v) = ⟨h', z⟩ := by
    unfold replaceRow d
    congr 1
    funext i j
    fin_cases i <;> fin_cases j <;> simp [z, sparse, outgoing]
  have hr1 := row F nF d hd hs 1 (h 1, 0) (0, outgoing v) 1 1
  simp only [one_smul, one_mul, Prod.mk_add_mk, add_zero, zero_add] at hr1
  have d12 : replaceRow d 1 (h 1, outgoing v) = d := by
    unfold replaceRow d
    congr 1
    · funext i
      by_cases hi : i = 1 <;> simp [hi]
    · funext i j
      fin_cases i <;> fin_cases j <;> simp [z, sparse, outgoing]
  rw [d12, d1, d2] at hr1
  let d' : Data (U := U) (V := V) := ⟨h', z⟩
  have hd' (i : Fin 3) : d'.two i i = 0 := sparse_diag (0 : U) v i
  have hs' (i j : Fin 3) : d'.two i j = - d'.two j i := sparse_skew (0 : U) v i j
  let inc : Fin 3 → V := fun i => if i = 1 then -v else 0
  have e1 : replaceRow d' 2 (h' 2, 0) = ⟨h', 0⟩ := by
    unfold replaceRow d'
    congr 1
    · funext i
      by_cases hi : i = 2 <;> simp [hi]
    · funext i j
      fin_cases i <;> fin_cases j <;> simp [z, sparse]
  have e2 : replaceRow d' 2 (0, inc) = sparse (h 0) v := by
    unfold replaceRow d' sparse
    congr 1
    · funext i
      fin_cases i <;> simp [h']
    · funext i j
      fin_cases i <;> fin_cases j <;> simp [inc, z, sparse]
  have e12 : replaceRow d' 2 (h' 2, inc) = d' := by
    unfold replaceRow d'
    congr 1
    · funext i
      by_cases hi : i = 2 <;> simp [hi]
    · funext i j
      fin_cases i <;> fin_cases j <;> simp [inc, z, sparse]
  have hr2 := row F nF d' hd' hs' 2 (h' 2, 0) (0, inc) 1 1
  simp only [one_smul, one_mul, Prod.mk_add_mk, add_zero, zero_add] at hr2
  rw [e12, e1, e2] at hr2
  have hz : F (⟨h', 0⟩ : Data (U := U) (V := V)) = 0 := by
    let e : Data (U := U) (V := V) := ⟨h', 0⟩
    have ee : replaceRow e 1 0 = e := by
      unfold replaceRow e
      congr 1
      · funext i
        by_cases hi : i = 1 <;> simp [h', hi]
      · funext i j
        simp
    change F e = 0
    rw [← ee]
    exact zero_without_row F nF e (fun _ => rfl) (fun _ _ => by simp [e]) 1
  unfold centered coefficient
  change F d - _ = _
  linarith

def permute (d : Data (U := U) (V := V)) (σ : Equiv.Perm (Fin 3)) : Data (U := U) (V := V) :=
  ⟨fun i => d.one (σ i), fun i j => d.two (σ i) (σ j)⟩

private theorem carrier_relabel (F : Data (U := U) (V := V) → ℝ) (nF : NaturalAlt F)
    (d : Data (U := U) (V := V)) (hd : ∀ i, d.two i i = 0)
    (hs : ∀ i j, d.two i j = -d.two j i) (σ : Equiv.Perm (Fin 3)) :
    F (permute d σ) = Equiv.Perm.sign σ • F d := by
  let ambient : Input (Option (Fin 3)) U V :=
    ⟨fun i => i.elim 0 d.one, fun i j => i.elim 0 (fun p => j.elim 0 (d.two p))⟩
  have d₀ (i : Option (Fin 3)) : ambient.two i i = 0 := by
    cases i with
    | none => rfl
    | some i => exact hd i
  have ds (i j : Option (Fin 3)) : ambient.two i j = -ambient.two j i := by
    cases i <;> cases j
    · simp [ambient]
    · simp [ambient]
    · simp [ambient]
    · exact hs _ _
  obtain ⟨A, hm⟩ := nF ambient d₀ ds
  let e : Fin 3 → Carrier (Fin 3) := fun i => Pi.single (some i) 1
  have ep : pullback ambient (e ∘ σ) = permute d σ := pullback_axes ambient (some ∘ σ)
  have e₀ : pullback ambient e = d := pullback_axes ambient some
  rw [← ep, ← e₀, hm, hm, A.map_perm]

private def cycle : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

private theorem cycle_sign : Equiv.Perm.sign cycle = 1 := by
  simp [cycle]

private def edge (σ : Equiv.Perm (Fin 3)) (v : V) : Fin 3 → Fin 3 → V :=
  fun i j => (sparse (0 : U) v).two (σ.symm i) (σ.symm j)

private theorem center_edge (F : Data (U := U) (V := V) → ℝ)
    (nF : NaturalAlt F) (h : Fin 3 → U)
    (σ : Equiv.Perm (Fin 3)) (hσ : Equiv.Perm.sign σ = 1) (v : V) :
    centered F h (edge (U := U) σ v) = coefficient F (h (σ 0)) v := by
  let d : Data (U := U) (V := V) := ⟨h, edge (U := U) σ v⟩
  have hn (i : Fin 3) : d.two i i = 0 := sparse_diag (0 : U) v _
  have hs (i j : Fin 3) : d.two i j = -d.two j i := sparse_skew (0 : U) v _ _
  have h₁ := carrier_relabel F nF d hn hs σ
  have h₀ := carrier_relabel F nF (⟨h, 0⟩ : Data (U := U) (V := V))
    (fun _ => rfl) (fun _ _ => by simp) σ
  simp only [hσ, one_smul] at h₁ h₀
  have pe : permute d σ = ⟨fun i => h (σ i), (sparse (0 : U) v).two⟩ := by
    simp [permute, d, edge]
  rw [pe] at h₁
  change F ⟨fun i => h (σ i), 0⟩ = F ⟨h, 0⟩ at h₀
  have hex := sparse_from_centered F nF (fun i => h (σ i)) v
  unfold centered at hex ⊢
  change F d - _ = _
  rw [← h₁, ← h₀]
  exact hex

end Reconstruct

section CoordinateReconstruction

variable {G J : Type*} [Fintype G] [DecidableEq G] [Fintype J] [DecidableEq J]

private theorem center_add
    (F : Data (U := G → ℝ) (V := J → ℝ) → ℝ) (nF : NaturalAlt F)
    (h : Fin 3 → G → ℝ) (v w : Fin 3 → Fin 3 → J → ℝ)
    (dv : ∀ i, v i i = 0) (dw : ∀ i, w i i = 0)
    (sv : ∀ i j, v i j = -v j i) (sw : ∀ i j, w i j = -w j i) :
    centered F h (v + w) = centered F h v + centered F h w := by
  let x : Fin 3 × G → ℝ := fun p => h p.1 p.2
  let read (f : Fin 3 → Fin 3 → J → ℝ) : Right J → ℝ :=
    fun p => f p.1.val.1 p.1.val.2 p.2
  have nf : Natural F := by
    intro d hd hs
    obtain ⟨A, hp⟩ := nF d hd hs
    exact ⟨A.toMultilinearMap, hp⟩
  have get (f : Fin 3 → Fin 3 → J → ℝ)
      (df : ∀ i, f i i = 0) (sf : ∀ i j, f i j = -f j i) :
      decode (readings x (read f)) = (⟨h, f⟩ : Data (U := G → ℝ) (V := J → ℝ)) := by
    change decode (FieldTheory.Cartan.WedgeExpansion.encode
      (⟨h, f⟩ : Data (U := G → ℝ) (V := J → ℝ))) = _
    exact FieldTheory.Cartan.WedgeExpansion.decode_encode _ df sf
  have ha := affine_two_form F nf x (read v) (read w) 1 1
  simp only [one_smul, one_mul] at ha
  change F (decode (readings x (read (v + w)))) =
    F (decode (readings x (read v))) + F (decode (readings x (read w))) +
      (1 - 1 - 1) * F (decode (readings x (read 0))) at ha
  rw [get v dv sv, get w dw sw, get 0 (fun _ => rfl) (fun _ _ => by simp)] at ha
  rw [get (v + w) (fun i => by simp [dv, dw]) (fun i j => by
    simp only [Pi.add_apply]
    rw [sv i j, sw i j, neg_add])] at ha
  unfold centered
  linarith

/-- The three cyclic terms exhaust every centered response. The same
bilinear coefficient occurs on all three: the cyclic relabelings are even. -/
theorem centered_eq_cyclic
    (F : Data (U := G → ℝ) (V := J → ℝ) → ℝ) (nF : NaturalAlt F)
    (h : Fin 3 → G → ℝ) (v : Fin 3 → Fin 3 → J → ℝ)
    (hd : ∀ i, v i i = 0) (hs : ∀ i j, v i j = -v j i) :
    centered F h v = coefficient F (h 0) (v 1 2) +
      coefficient F (h 1) (v 2 0) + coefficient F (h 2) (v 0 1) := by
  let part (σ : Equiv.Perm (Fin 3)) := edge (U := G → ℝ) σ (v (σ 1) (σ 2))
  have pd (σ : Equiv.Perm (Fin 3)) (i : Fin 3) : part σ i i = 0 :=
    sparse_diag (0 : G → ℝ) _ _
  have ps (σ : Equiv.Perm (Fin 3)) (i j : Fin 3) :
      part σ i j = -part σ j i := sparse_skew (0 : G → ℝ) _ _ _
  have c₀ : cycle 0 = 1 := by decide
  have c₁ : cycle 1 = 2 := by decide
  have c₂ : cycle 2 = 0 := by decide
  have he : v = part 1 + part cycle + part (cycle * cycle) := by
    funext i j
    have a₀ : cycle.symm 0 = 2 := by decide
    have a₁ : cycle.symm 1 = 0 := by decide
    have a₂ : cycle.symm 2 = 1 := by decide
    have b₀ : (cycle * cycle).symm 0 = 1 := by decide
    have b₁ : (cycle * cycle).symm 1 = 2 := by decide
    have b₂ : (cycle * cycle).symm 2 = 0 := by decide
    have id (i : Fin 3) : (1 : Equiv.Perm (Fin 3)).symm i = i := rfl
    fin_cases i <;> fin_cases j <;>
      simp [part, edge, sparse, a₀, a₁, a₂, b₀, b₁, b₂, id, c₀, c₁, c₂, hd, hs 1 0, hs 0 2, hs 2 1]
  conv_lhs => rw [he]
  rw [center_add F nF _ _ _ (fun i => by simp [pd]) (pd _) (fun i j => by
    simp only [Pi.add_apply]
    rw [ps (1 : Equiv.Perm (Fin 3)) i j, ps cycle i j, neg_add]) (ps _),
    center_add F nF _ _ _ (pd _) (pd _) (ps _) (ps _)]
  simp only [part]
  rw [center_edge F nF h 1 (by simp), center_edge F nF h cycle cycle_sign,
    center_edge F nF h (cycle * cycle) (by rw [map_mul, cycle_sign, one_mul])]
  rfl

end CoordinateReconstruction

section InternalMaps

variable {U' V' : Type*} [AddCommGroup U'] [Module ℝ U'] [AddCommGroup V'] [Module ℝ V']

def mapData {I : Type*} (P : U →ₗ[ℝ] U') (Q : V →ₗ[ℝ] V') (d : Input I U V) :
    Input I U' V' := ⟨P ∘ d.one, fun i j => Q (d.two i j)⟩

theorem pullback_map (P : U →ₗ[ℝ] U') (Q : V →ₗ[ℝ] V')
    (d : Input (Option (Fin 3)) U V) (x : Fin 3 → Carrier (Fin 3)) :
    pullback (mapData P Q d) x = mapData P Q (pullback d x) := by
  unfold pullback mapData
  congr 1
  · funext i
    simp [map_sum]
  · simp [map_sum]

theorem naturalAlt_map (P : U →ₗ[ℝ] U') (Q : V →ₗ[ℝ] V') (F : Data (U := U') (V := V') → ℝ)
    (nF : NaturalAlt F) : NaturalAlt (F ∘ mapData P Q) := by
  intro d hd hs
  obtain ⟨A, hA⟩ := nF (mapData P Q d)
    (fun i => by unfold mapData; simp [hd]) (fun i j => by
      unfold mapData
      exact (congrArg Q (hs i j)).trans (map_neg Q _))
  exact ⟨A, fun x => (congrArg F (pullback_map P Q d x)).symm.trans (hA x)⟩

/-- Internal equivariance restricts to exactly the extracted coefficient,
since internal index maps preserve the sparse placement of the carrier slots. -/
theorem coefficient_map (P : U →ₗ[ℝ] U') (Q : V →ₗ[ℝ] V')
    (F : Data (U := U') (V := V') → ℝ) (h : U) (v : V) :
    coefficient (F ∘ mapData P Q) h v = coefficient F (P h) (Q v) := by
  unfold coefficient
  change F (mapData P Q (sparse h v)) = F (sparse (P h) (Q v))
  congr 1
  unfold mapData sparse
  congr 1
  · funext i
    by_cases hi : i = 0 <;> simp [hi]
  · funext i j
    fin_cases i <;> fin_cases j <;> simp

end InternalMaps

end FieldTheory.Cartan.CoefficientExtraction
end
