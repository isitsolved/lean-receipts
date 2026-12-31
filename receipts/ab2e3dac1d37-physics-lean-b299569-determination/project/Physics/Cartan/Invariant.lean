import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

section
/-! The rank-four coefficient test after the Lorentz action has been
continued to coordinate quarter-turns in a complex orthonormal frame. -/

namespace FieldTheory.Cartan.Invariant

abbrev Index := Fin 4
abbrev Tensor := Index → Index → Index → Index → ℂ

def turn (a b i : Index) : Index := if i = a then b else if i = b then a else i

def turnSign (b i : Index) : ℂ := if i = b then -1 else 1

/-- A quarter-turn sends eₐ to eᵦ and eᵦ to −eₐ. -/
def QuarterInvariant (T : Tensor) : Prop :=
  ∀ a b, a ≠ b → ∀ i j k l,
    T i j k l =
      turnSign b i * turnSign b j * turnSign b k * turnSign b l *
        T (turn a b i) (turn a b j) (turn a b k) (turn a b l)

def SkewFirst (T : Tensor) : Prop := ∀ i j k l, T i j k l = -T j i k l

private theorem turn_eq_iff (a b i j : Index) (hab : a ≠ b) :
    turn a b i = turn a b j ↔ i = j := by
  have inv (x : Index) : turn a b (turn a b x) = x := by
    unfold turn
    split_ifs with h₁ h₂ h₃ h₄ <;> simp_all
  refine ⟨fun h => ?_, congrArg _⟩
  simpa [inv] using congrArg (turn a b) h

private theorem normalized_pivots {T : Tensor} (h : QuarterInvariant T)
    (skew : SkewFirst T) (hM : T 0 1 0 1 = 0) (hV : T 0 1 2 3 = 0)
    (k l : Index) : T 0 1 k l = 0 := by
  have vanish (a b k l : Index) (hab : a ≠ b)
      (hneg : (turnSign b 0 * turnSign b 1 * turnSign b k * turnSign b l) *
        (turnSign b (turn a b 0) * turnSign b (turn a b 1) *
          turnSign b (turn a b k) * turnSign b (turn a b l)) = -1)
      (hi : turn a b (turn a b (0 : Index)) = 0)
      (hj : turn a b (turn a b (1 : Index)) = 1)
      (hk : turn a b (turn a b k) = k) (hl : turn a b (turn a b l) = l) :
      T 0 1 k l = 0 := by
    have he := h a b hab 0 1 k l
    nth_rw 1 [h a b hab (turn a b 0) (turn a b 1) (turn a b k) (turn a b l)] at he
    rw [hi, hj, hk, hl, ← mul_assoc, hneg, neg_one_mul] at he
    linear_combination he / 2
  have hm' : T 0 1 1 0 = 0 := by
    have he := h 0 1 (by decide) 0 1 0 1
    norm_num [turn, turnSign] at he
    rw [hM] at he
    rw [skew 0 1 1 0, ← he]; simp
  have hv' : T 0 1 3 2 = 0 := by
    have he := h 2 3 (by decide) 0 1 2 3
    norm_num [turn, turnSign] at he
    rw [hV] at he
    have hzero : -(T 0 1 3 2) = 0 := he.symm
    simpa using hzero
  fin_cases k <;> fin_cases l
  all_goals first
    | exact hM
    | exact hV
    | exact hm'
    | exact hv'
    | first
      | (apply vanish 0 1 <;> norm_num [turn, turnSign]; done)
      | (apply vanish 0 2 <;> norm_num [turn, turnSign])

/-- No further coefficient can vary after the crossed-pair value and the
oriented-volume value are fixed. The proof normalizes only the first pair. -/
theorem zero_of_pivots {T : Tensor} (h : QuarterInvariant T) (skew : SkewFirst T)
    (hM : T 0 1 0 1 = 0) (hV : T 0 1 2 3 = 0) : T = 0 := by
  have on0 (j k l : Index) (hj : j ≠ 0) : T 0 j k l = 0 := by
    by_cases hja : j = 1
    · subst j
      exact normalized_pivots h skew hM hV k l
    · have ht := h 1 j (Ne.symm hja) 0 j k l
      have h10 : (0 : Index) ≠ 1 := by decide
      simp [turn, h10, Ne.symm hj, hja] at ht
      rw [ht, normalized_pivots h skew hM hV]
      simp
  funext i j k l
  change T i j k l = 0
  by_cases hij : i = j
  · subst j
    linear_combination skew i i k l / 2
  by_cases hi : i = 0
  · subst i
    exact on0 j k l (Ne.symm hij)
  have ht := h 0 i (Ne.symm hi) i j k l
  have hji : turn 0 i j ≠ 0 := by
    simpa [turn, hi] using
      (mt ((turn_eq_iff 0 i j i (Ne.symm hi)).mp) (Ne.symm hij))
  have hi' : turn 0 i i = 0 := by simp [turn, hi]
  rw [ht, hi', on0 _ _ _ hji]
  simp

/-- The space of invariant skew coefficients injects into two coordinates,
independently of how the invariant tensors were obtained. -/
theorem ext_of_pivots {S T : Tensor}
    (hs : QuarterInvariant S) (ht : QuarterInvariant T)
    (ss : SkewFirst S) (st : SkewFirst T)
    (hM : S 0 1 0 1 = T 0 1 0 1) (hV : S 0 1 2 3 = T 0 1 2 3) :
    S = T := by
  have hz : (fun i j k l => S i j k l - T i j k l) = (0 : Tensor) :=
    zero_of_pivots (T := fun i j k l => S i j k l - T i j k l) (by
      intro a b hab i j k l
      dsimp only
      rw [hs a b hab i j k l, ht a b hab i j k l, mul_sub])
      (by
        intro i j k l
        dsimp only
        rw [ss i j k l, st i j k l]
        abel)
      (sub_eq_zero.mpr hM) (sub_eq_zero.mpr hV)
  funext i j k l
  exact sub_eq_zero.mp (congrFun (congrFun (congrFun (congrFun hz i) j) k) l)

section Basis

private def kronecker (i j : Index) : ℤ := if i = j then 1 else 0

private def metricWedgeZ (i j k l : Index) : ℤ :=
  kronecker i k * kronecker j l - kronecker i l * kronecker j k

private def inversion (i j : Index) : ℕ := if j < i then 1 else 0

private def epsilonZ (i j k l : Index) : ℤ :=
  if i = j ∨ i = k ∨ i = l ∨ j = k ∨ j = l ∨ k = l then 0
  else (-1) ^ (inversion i j + inversion i k + inversion i l +
    inversion j k + inversion j l + inversion k l)

private def turnSignZ (b i : Index) : ℤ := if i = b then -1 else 1

private def InvariantZ (Z : Index → Index → Index → Index → ℤ) :=
  ∀ a b, a ≠ b → ∀ i j k l,
    Z i j k l = turnSignZ b i * turnSignZ b j * turnSignZ b k * turnSignZ b l *
      Z (turn a b i) (turn a b j) (turn a b k) (turn a b l)

set_option maxRecDepth 4096 in
private theorem metricWedgeZ_inv : InvariantZ metricWedgeZ := by
  unfold InvariantZ
  decide

set_option maxRecDepth 4096 in
private theorem epsilonZ_inv : InvariantZ epsilonZ := by
  unfold InvariantZ
  decide

/-- Crossed Kronecker contractions in the complex orthonormal frame. -/
def metricWedge : Tensor := fun i j k l => (metricWedgeZ i j k l : ℂ)

/-- The volume tensor in the positively oriented orthonormal frame. -/
def epsilon : Tensor := fun i j k l => (epsilonZ i j k l : ℂ)

private theorem cast_inv {Z : Index → Index → Index → Index → ℤ}
    (hz : InvariantZ Z) : QuarterInvariant (fun i j k l => (Z i j k l : ℂ)) := by
  intro a b hab i j k l
  have hc := congrArg (fun z : ℤ => (z : ℂ)) (hz a b hab i j k l)
  have he (x : Index) : (turnSignZ b x : ℂ) = turnSign b x := by
    unfold turnSignZ turnSign
    split_ifs <;> norm_num
  simpa only [Int.cast_mul, he] using hc

private theorem metricWedge_skewZ : ∀ i j k l, metricWedgeZ i j k l = -metricWedgeZ j i k l := by decide

private theorem epsilon_skewZ : ∀ i j k l, epsilonZ i j k l = -epsilonZ j i k l := by decide

/-- Metric wedge and volume span exactly the invariant skew coefficients.
The coefficients are read directly from their two normalized coordinates. -/
theorem invariant_tensor {T : Tensor} (h : QuarterInvariant T) (skew : SkewFirst T) :
    T = fun i j k l =>
      T 0 1 0 1 * metricWedge i j k l + T 0 1 2 3 * epsilon i j k l := by
  refine ext_of_pivots h ?_ skew ?_ ?_ ?_
  · have hM := cast_inv metricWedgeZ_inv
    have hV := cast_inv epsilonZ_inv
    intro a b hab i j k l
    change _ * metricWedge i j k l + _ * epsilon i j k l = _
    rw [show metricWedge i j k l = _ from hM a b hab i j k l,
        show epsilon i j k l = _ from hV a b hab i j k l]
    simp only [metricWedge, epsilon]

    ring
  · intro i j k l
    change _ * metricWedge i j k l + _ * epsilon i j k l = _
    have hm : metricWedge i j k l = -metricWedge j i k l := by
      simpa only [metricWedge, Int.cast_neg] using congrArg (fun z : ℤ => (z : ℂ)) (metricWedge_skewZ i j k l)
    have hv : epsilon i j k l = -epsilon j i k l := by
      simpa only [epsilon, Int.cast_neg] using congrArg (fun z : ℤ => (z : ℂ)) (epsilon_skewZ i j k l)
    rw [hm, hv]
    ring
  · norm_num [metricWedge, epsilon, metricWedgeZ, epsilonZ, kronecker, inversion]
  · norm_num [metricWedge, epsilon, metricWedgeZ, epsilonZ, kronecker, inversion]

end Basis

end FieldTheory.Cartan.Invariant
end

section
/-! Laurent-polynomial continuation of an identity in a boost parameter. -/

namespace FieldTheory.Cartan.Continue

open Polynomial

noncomputable def posUnit (n : ℕ) : ℂˣ :=
  Units.mk0 ((n : ℂ) + 1) (by exact_mod_cast Nat.succ_ne_zero n)

/-- Positive integer boosts already suffice. Multiplying by a Laurent
monomial clears the denominators, and a nonzero polynomial has finitely
many roots. -/
theorem laurent_eq_zero (p : LaurentPolynomial ℂ)
    (hp : ∀ n : ℕ, LaurentPolynomial.eval₂ (RingHom.id ℂ) (posUnit n) p = 0) :
    p = 0 := by
  obtain ⟨d, q, hq⟩ := LaurentPolynomial.exists_T_pow p
  have hq0 (n : ℕ) : q.IsRoot ((n : ℂ) + 1) := by
    have he := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℂ) (posUnit n)) hq
    rw [LaurentPolynomial.eval₂_toLaurent, map_mul, hp n, zero_mul] at he
    exact he
  have hqz : q = 0 :=
    eq_zero_of_infinite_isRoot q
      ((Set.infinite_range_of_injective (f := fun n : ℕ => (n : ℂ) + 1)
        (by intro m n h; exact_mod_cast add_right_cancel h)).mono <| by
          rintro _ ⟨n, rfl⟩
          exact hq0 n)
  rw [hqz, map_zero, eq_comm] at hq
  exact (mul_eq_zero.mp hq).resolve_right (LaurentPolynomial.isUnit_T _).ne_zero

/-- A Laurent identity holding for all positive integer boosts holds
at the complex parameter giving the quarter-turn. -/
theorem continue_to_quarter_turn (p : LaurentPolynomial ℂ)
    (hp : ∀ n : ℕ, LaurentPolynomial.eval₂ (RingHom.id ℂ) (posUnit n) p = 0) :
    LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 Complex.I Complex.I_ne_zero) p = 0 := by
  rw [laurent_eq_zero p hp, map_zero]

section Coefficient

open FieldTheory.Cartan.Invariant
open scoped BigOperators

noncomputable def evaluate (z : ℂˣ) :
    LaurentPolynomial ℂ →+* ℂ := LaurentPolynomial.eval₂ (RingHom.id ℂ) z

def transform {R : Type*} [CommSemiring R]
    (M : Index → Index → R) (S : Index → Index → Index → Index → R)
    (i j k l : Index) : R :=
  ∑ p, ∑ q, ∑ r, ∑ s, M p i * M q j * M r k * M s l * S p q r s

/-- Evaluating the Laurent transform is exactly the ordinary tensor action. -/
private theorem evaluate_transform (z : ℂˣ)
    (M : Index → Index → LaurentPolynomial ℂ) (S : Tensor) (i j k l : Index) :
    evaluate z (transform M (fun p q r s => LaurentPolynomial.C (S p q r s)) i j k l) =
      transform (fun p q => evaluate z (M p q)) S i j k l := by
  simp only [transform, map_sum, map_mul, evaluate, LaurentPolynomial.eval₂_C, RingHom.id_apply]

private noncomputable def diagonal : LaurentPolynomial ℂ :=
  LaurentPolynomial.C (1 / 2 : ℂ) * (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1))

private noncomputable def offDiagonal : LaurentPolynomial ℂ :=
  LaurentPolynomial.C (1 / 2 : ℂ) * (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1))

/-- Boost matrix entries in a complex orthonormal basis. The coordinate
indexed by a is the original real time direction multiplied by i. -/
noncomputable def boost (a b p q : Index) : LaurentPolynomial ℂ :=
  if q = a then
    if p = a then diagonal else if p = b then LaurentPolynomial.C Complex.I * offDiagonal else 0
  else if q = b then
    if p = b then diagonal else if p = a then LaurentPolynomial.C (-Complex.I) * offDiagonal else 0
  else if p = q then 1 else 0

private noncomputable def iUnit : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero

private theorem diagonal_I : evaluate iUnit diagonal = 0 := by
  have hi : Complex.I⁻¹ = -Complex.I := by
    apply inv_eq_of_mul_eq_one_right
    rw [mul_neg, Complex.I_mul_I, neg_neg]
  simp [diagonal, evaluate, LaurentPolynomial.eval₂_C, iUnit, hi]

private theorem offDiagonal_I : evaluate iUnit offDiagonal = Complex.I := by
  have hi : Complex.I⁻¹ = -Complex.I := by
    apply inv_eq_of_mul_eq_one_right
    rw [mul_neg, Complex.I_mul_I, neg_neg]
  simp [offDiagonal, evaluate, LaurentPolynomial.eval₂_C, iUnit, hi, sub_neg_eq_add, ← two_mul]

private theorem boost_I (a b p q : Index) (hab : a ≠ b) :
    evaluate iUnit (boost a b p q) =
      if p = turn b a q then turnSign a q else 0 := by
  have c (x : ℂ) : evaluate iUnit (LaurentPolynomial.C x) = x := by
    simp [evaluate, LaurentPolynomial.eval₂_C]
  by_cases hqa : q = a
  · subst q
    simp only [boost, turn, turnSign]
    split_ifs <;> simp_all [diagonal_I, offDiagonal_I, Complex.I_mul_I]
  by_cases hqb : q = b
  · subst q
    simp only [boost, turn, turnSign]
    split_ifs <;> simp_all [diagonal_I, offDiagonal_I, Complex.I_mul_I]
  · by_cases hpq : p = q <;> simp [boost, turn, turnSign, hqa, hqb, hpq]

private theorem quarter_transform (a b : Index) (S : Tensor) (i j k l : Index) :
    transform (fun p q => if p = turn b a q then turnSign a q else 0) S i j k l =
      turnSign a i * turnSign a j * turnSign a k * turnSign a l *
        S (turn b a i) (turn b a j) (turn b a k) (turn b a l) := by
  simp [transform, ite_mul, mul_ite]

/-- Every complex tensor invariant under the integer positive boosts in a
time-space plane is invariant under its coordinate quarter-turn. -/
theorem boost_implies_quarter (a b : Index) (hab : a ≠ b) (S : Tensor)
    (h : ∀ n i j k l,
      transform (fun p q => evaluate (posUnit n) (boost a b p q)) S i j k l =
        S i j k l) (i j k l : Index) :
    S i j k l =
      turnSign a i * turnSign a j * turnSign a k * turnSign a l *
        S (turn b a i) (turn b a j) (turn b a k) (turn b a l) := by
  let p := transform (boost a b) (fun p q r s => LaurentPolynomial.C (S p q r s)) i j k l -
    LaurentPolynomial.C (S i j k l)
  have hz (n : ℕ) : evaluate (posUnit n) p = 0 := by
    simp only [p, map_sub, evaluate_transform]
    have hc : evaluate (posUnit n) (LaurentPolynomial.C (S i j k l)) = S i j k l := by
      simp [evaluate, LaurentPolynomial.eval₂_C]
    rw [hc, h n, sub_self]
  have he : evaluate iUnit p = 0 := continue_to_quarter_turn p hz
  have hc : evaluate iUnit (LaurentPolynomial.C (S i j k l)) = S i j k l := by
    simp [evaluate, LaurentPolynomial.eval₂_C]
  simp only [p, map_sub, evaluate_transform, hc, boost_I a b _ _ hab, quarter_transform] at he
  exact (sub_eq_zero.mp he).symm

private theorem turn_back (a b i : Index) (hab : a ≠ b) :
    turn b a (turn a b i) = i := by
  have hba := Ne.symm hab
  unfold turn
  split_ifs <;> simp_all

private theorem turn_sign_back (a b i : Index) (hab : a ≠ b) :
    turnSign a (turn a b i) = turnSign b i := by
  unfold turnSign turn
  split_ifs <;> simp_all

private theorem turn_sign_mul_self (a i : Index) : turnSign a i * turnSign a i = 1 := by
  by_cases h : i = a <;> simp [turnSign, h]

private theorem reverse_quarter (a b : Index) (hab : a ≠ b) (S : Tensor)
    (h : ∀ i j k l, S i j k l =
      turnSign a i * turnSign a j * turnSign a k * turnSign a l *
        S (turn b a i) (turn b a j) (turn b a k) (turn b a l))
    (i j k l : Index) :
    S i j k l =
      turnSign b i * turnSign b j * turnSign b k * turnSign b l *
        S (turn a b i) (turn a b j) (turn a b k) (turn a b l) := by
  rw [h (turn a b i) (turn a b j) (turn a b k) (turn a b l)]
  simp only [turn_back a b _ hab, turn_sign_back a b _ hab]
  let u := turnSign b i * turnSign b j * turnSign b k * turnSign b l
  change S i j k l = u * (u * S i j k l)
  have hu : u * u = 1 := by
    dsimp [u]
    calc
      _ = (turnSign b i * turnSign b i) * (turnSign b j * turnSign b j) *
        (turnSign b k * turnSign b k) * (turnSign b l * turnSign b l) := by ring
      _ = 1 := by simp [turn_sign_mul_self]
  rw [← mul_assoc, hu, one_mul]

/-- Invariance only under positive integer boosts and the spatial quarter-turns
is enough to force the invariant rank-four normal form in the complex frame. -/
theorem invariant_from_boosts_and_spatial (S : Tensor) (skew : SkewFirst S)
    (boosts : ∀ b, b ≠ 0 → ∀ n i j k l,
      transform (fun p q => evaluate (posUnit n) (boost 0 b p q)) S i j k l =
        S i j k l)
    (spatial : ∀ a b, a ≠ b → a ≠ 0 → b ≠ 0 → ∀ i j k l, S i j k l =
      turnSign b i * turnSign b j * turnSign b k * turnSign b l *
        S (turn a b i) (turn a b j) (turn a b k) (turn a b l)) :
    S = fun i j k l =>
      S 0 1 0 1 * metricWedge i j k l + S 0 1 2 3 * epsilon i j k l := by
  refine invariant_tensor ?_ skew
  intro a b hab i j k l
  by_cases ha : a = 0
  · subst a
    exact reverse_quarter 0 b hab S (boost_implies_quarter 0 b hab S (boosts b (Ne.symm hab))) i j k l
  by_cases hb : b = 0
  · subst b
    exact boost_implies_quarter 0 a (Ne.symm ha) S (boosts a ha) i j k l
  · exact spatial a b hab ha hb i j k l

end Coefficient

end FieldTheory.Cartan.Continue
end

section
/-! The central sign is not a real connected Lorentz transformation.
It follows at the polynomial level from one boost and one spatial rotation. -/

namespace FieldTheory.Cartan.CentralSign

open FieldTheory.Cartan.Continue FieldTheory.Cartan.Invariant

noncomputable def minusUnit : ℂˣ := Units.mk0 (-1) (by norm_num)

end FieldTheory.Cartan.CentralSign
end
