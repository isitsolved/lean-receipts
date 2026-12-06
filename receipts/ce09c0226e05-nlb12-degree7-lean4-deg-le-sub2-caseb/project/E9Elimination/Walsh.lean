import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-!
# Walsh–Hadamard Transform and Divisibility on `𝔽₂ᵐ`

This module develops the discrete Walsh–Hadamard transform on `Vec m := Fin m → ZMod 2`,
including orthogonality, inversion, Parseval's identity, affine and linear equivariance,
and self-contained finite-difference congruences modulo 4, 8, and 16.
-/

open Finset BigOperators

namespace E9Elimination

/-- The `m`-dimensional vector space `𝔽₂ᵐ`. -/
abbrev Vec (m : ℕ) := Fin m → ZMod 2

/-- Standard character sign `(-1)^b ∈ {+1, -1}` for `b ∈ 𝔽₂`. -/
def sgn (b : ZMod 2) : ℤ := if b = 0 then 1 else -1

/-- Unnormalized Walsh–Hadamard transform of an integer-valued function on `𝔽₂ᵐ`. -/
def walsh {m : ℕ} (F : Vec m → ℤ) (ω : Vec m) : ℤ :=
  ∑ x : Vec m, F x * sgn (dotProduct ω x)

/-- Walsh–Hadamard transform of a Boolean function `f : 𝔽₂ᵐ → 𝔽₂`. -/
def W {m : ℕ} (f : Vec m → ZMod 2) (ω : Vec m) : ℤ :=
  walsh (fun x => sgn (f x)) ω

/-- Hamming weight of a Boolean function. -/
def wt {m : ℕ} (f : Vec m → ZMod 2) : ℕ :=
  (Finset.univ.filter (fun x => f x = 1)).card

/-- Hamming distance between two Boolean functions. -/
def distH {m : ℕ} (f g : Vec m → ZMod 2) : ℕ :=
  (Finset.univ.filter (fun x => f x ≠ g x)).card

/-- A Boolean function is balanced iff `W f 0 = 0`. -/
def IsBalanced {m : ℕ} (f : Vec m → ZMod 2) : Prop :=
  W f 0 = 0

/-- A Boolean function on `𝔽₂^{2m}` is bent iff `|W f ω| = 2^m` everywhere. -/
def IsBent {m : ℕ} (f : Vec (2 * m) → ZMod 2) : Prop :=
  ∀ ω : Vec (2 * m), |W f ω| = (2 : ℤ) ^ m

/-! ### Basic properties of `ZMod 2`, `sgn`, and `Vec m` -/

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

lemma sgn_zero : sgn 0 = 1 := rfl
lemma sgn_one : sgn 1 = -1 := rfl

lemma sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  fin_cases a <;> fin_cases b <;> decide

lemma sgn_sq (a : ZMod 2) : (sgn a) ^ 2 = 1 := by
  fin_cases a <;> decide

lemma sgn_mul_self (a : ZMod 2) : sgn a * sgn a = 1 := by
  fin_cases a <;> decide

lemma abs_sgn (a : ZMod 2) : |sgn a| = 1 := by
  fin_cases a <;> decide

lemma sgn_eq_one_sub_two_val (a : ZMod 2) : sgn a = 1 - 2 * (a.val : ℤ) := by
  fin_cases a <;> decide

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

lemma vec_add_self {m : ℕ} (x : Vec m) : x + x = 0 := by
  ext i; exact zmod2_add_self (x i)

lemma card_vec (m : ℕ) : Fintype.card (Vec m) = 2 ^ m := by
  simp [Vec]

lemma dotProduct_comm_vec {m : ℕ} (x y : Vec m) : dotProduct x y = dotProduct y x :=
  dotProduct_comm x y

/-- Helper: summing over `ZMod 2` is adding values at `0` and `1`. -/
lemma sum_zmod2 {α : Type*} [AddCommMonoid α] (g : ZMod 2 → α) :
    (∑ c : ZMod 2, g c) = g 0 + g 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]

/-! ### Orthogonality, Inversion, and Parseval -/

/-- Character orthogonality on `𝔽₂ᵐ`. -/
lemma sum_sgn_dotProduct {m : ℕ} (x : Vec m) :
    (∑ ω : Vec m, sgn (dotProduct ω x)) = if x = 0 then (2 : ℤ) ^ m else 0 := by
  by_cases hx : x = 0
  · subst hx
    simp [sgn_zero]
  · simp only [hx, ↓reduceIte]
    have hex : ∃ i : Fin m, x i ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext h)
    rcases hex with ⟨i, hi⟩
    have hi1 : x i = 1 := by
      rcases zmod2_cases (x i) with hxi | hxi
      · exact absurd hxi hi
      · exact hxi
    let e : Vec m ≃ Vec m := Equiv.addRight (Pi.single i (1 : ZMod 2))
    have hneg : ∀ ω : Vec m, sgn (dotProduct (e ω) x) = -sgn (dotProduct ω x) := by
      intro ω
      have hdot : dotProduct (e ω) x = dotProduct ω x + 1 := by
        simp [e, add_dotProduct, single_dotProduct, hi1]
      rw [hdot, sgn_add, sgn_one]; ring
    have hsum : (∑ ω : Vec m, sgn (dotProduct ω x)) = ∑ ω : Vec m, sgn (dotProduct (e ω) x) :=
      (Equiv.sum_comp e (fun ω => sgn (dotProduct ω x))).symm
    have hsum2 : (∑ ω : Vec m, sgn (dotProduct (e ω) x)) = -(∑ ω : Vec m, sgn (dotProduct ω x)) := by
      simp_rw [hneg, Finset.sum_neg_distrib]
    linarith

lemma sum_sgn_dotProduct_right {m : ℕ} (ω : Vec m) :
    (∑ x : Vec m, sgn (dotProduct ω x)) = if ω = 0 then (2 : ℤ) ^ m else 0 := by
  simp_rw [dotProduct_comm_vec ω]
  exact sum_sgn_dotProduct ω

/-- Symmetry of the Walsh–Hadamard transform: `⟨F, walsh G⟩ = ⟨walsh F, G⟩`. -/
lemma walsh_inner {m : ℕ} (F G : Vec m → ℤ) :
    (∑ ω : Vec m, F ω * walsh G ω) = ∑ x : Vec m, walsh F x * G x := by
  simp only [walsh, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun ω _ => ?_
  rw [dotProduct_comm_vec ω x]
  ring

/-- Walsh–Hadamard inversion: `walsh (walsh F) x = 2^m * F x`. -/
lemma walsh_walsh {m : ℕ} (F : Vec m → ℤ) (x : Vec m) :
    walsh (walsh F) x = (2 : ℤ) ^ m * F x := by
  simp only [walsh, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h1 : ∀ y : Vec m,
      (∑ ω : Vec m, F y * sgn (dotProduct ω y) * sgn (dotProduct x ω)) =
      F y * ∑ ω : Vec m, sgn (dotProduct ω (y + x)) := by
    intro y
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [mul_assoc, ← sgn_add, dotProduct_comm_vec x ω, ← dotProduct_add]
  simp_rw [h1, sum_sgn_dotProduct]
  have h2 : ∀ y : Vec m, (y + x = 0) ↔ (y = x) := by
    intro y
    constructor
    · intro h
      calc y = y + (x + x) := by rw [vec_add_self, add_zero]
        _ = (y + x) + x := by rw [add_assoc]
        _ = x := by rw [h, zero_add]
    · intro h; rw [h, vec_add_self]
  simp_rw [h2]
  simp [mul_comm]

/-- Plancherel's identity for the Walsh–Hadamard transform. -/
lemma sum_walsh_mul {m : ℕ} (F G : Vec m → ℤ) :
    (∑ ω : Vec m, walsh F ω * walsh G ω) = (2 : ℤ) ^ m * ∑ x : Vec m, F x * G x := by
  rw [walsh_inner]
  simp_rw [walsh_walsh, mul_assoc, ← Finset.mul_sum]

/-- Parseval's identity for integer-valued functions on `𝔽₂ᵐ`. -/
lemma parseval {m : ℕ} (F : Vec m → ℤ) :
    (∑ ω : Vec m, (walsh F ω) ^ 2) = (2 : ℤ) ^ m * ∑ x : Vec m, (F x) ^ 2 := by
  simp_rw [sq]
  exact sum_walsh_mul F F

/-- Parseval's identity for Boolean functions on `𝔽₂ᵐ`. -/
lemma parseval_W {m : ℕ} (f : Vec m → ZMod 2) :
    (∑ ω : Vec m, (W f ω) ^ 2) = (2 : ℤ) ^ (2 * m) := by
  simp only [W]
  rw [parseval]
  have hsq : (∑ x : Vec m, (sgn (f x)) ^ 2) = (2 : ℤ) ^ m := by
    simp [sgn_sq]
  rw [hsq, ← pow_add, two_mul]

/-- Sum of all Walsh coefficients equals `2^m * (-1)^{f(0)}`. -/
lemma sum_W {m : ℕ} (f : Vec m → ZMod 2) :
    (∑ ω : Vec m, W f ω) = (2 : ℤ) ^ m * sgn (f 0) := by
  have h := walsh_walsh (fun x => sgn (f x)) 0
  simpa [walsh, W, sgn_zero] using h

/-- `W f 0 = 2^m - 2 * wt f`. -/
lemma W_zero_eq {m : ℕ} (f : Vec m → ZMod 2) :
    W f 0 = (2 : ℤ) ^ m - 2 * (wt f : ℤ) := by
  simp only [W, walsh, zero_dotProduct, sgn_zero, mul_one]
  simp_rw [sgn_eq_one_sub_two_val]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_vec]
  simp only [nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  rw [← Finset.mul_sum]
  congr 2
  have hval : ∀ x : Vec m, ((f x).val : ℤ) = if f x = 1 then 1 else 0 := by
    intro x; rcases zmod2_cases (f x) with hfx | hfx <;> rw [hfx] <;> decide
  simp_rw [hval, Finset.sum_boole, wt]

/-- Express Hamming distance via `sgn` inner product: `∑ x, sgn (f x) * sgn (g x) = 2^m - 2 * distH f g`. -/
lemma sum_sgn_mul_sgn_eq_distH {m : ℕ} (f g : Vec m → ZMod 2) :
    (∑ x : Vec m, sgn (f x) * sgn (g x)) = (2 : ℤ) ^ m - 2 * (distH f g : ℤ) := by
  have h1 : ∀ x : Vec m, sgn (f x) * sgn (g x) = 1 - 2 * (if f x ≠ g x then (1 : ℤ) else 0) := by
    intro x; rcases zmod2_cases (f x) with hfx | hfx <;> rcases zmod2_cases (g x) with hgx | hgx <;>
      simp [hfx, hgx, sgn]
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_vec,
    ← Finset.mul_sum, Finset.sum_boole]
  simp [distH]

/-! ### Translation, Complement, Point Flip, and Linear Equivariance -/

lemma W_translate {m : ℕ} (f : Vec m → ZMod 2) (u ω : Vec m) :
    W (fun x => f (x + u)) ω = sgn (dotProduct ω u) * W f ω := by
  simp only [W, walsh, Finset.mul_sum]
  let e : Vec m ≃ Vec m := Equiv.addRight u
  rw [← Equiv.sum_comp e (fun y => sgn (dotProduct ω u) * (sgn (f y) * sgn (dotProduct ω y)))]
  refine Finset.sum_congr rfl fun x _ => ?_
  change sgn (f (x + u)) * sgn (dotProduct ω x) =
    sgn (dotProduct ω u) * (sgn (f (x + u)) * sgn (dotProduct ω (x + u)))
  rw [dotProduct_add, sgn_add]
  have hsq : sgn (dotProduct ω u) * sgn (dotProduct ω u) = 1 := sgn_mul_self _
  linear_combination -(sgn (f (x + u)) * sgn (dotProduct ω x)) * hsq

lemma W_add_const {m : ℕ} (f : Vec m → ZMod 2) (c : ZMod 2) (ω : Vec m) :
    W (fun x => f x + c) ω = sgn c * W f ω := by
  simp only [W, walsh, sgn_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

lemma W_flip_point {m : ℕ} (f : Vec m → ZMod 2) (u ω : Vec m) :
    W (fun x => f x + if x = u then 1 else 0) ω =
      W f ω - 2 * sgn (f u) * sgn (dotProduct ω u) := by
  have hterm : ∀ x : Vec m,
      sgn (f x + if x = u then 1 else 0) * sgn (dotProduct ω x) -
        sgn (f x) * sgn (dotProduct ω x) =
      if x = u then -2 * sgn (f u) * sgn (dotProduct ω u) else 0 := by
    intro x
    by_cases hxu : x = u
    · subst hxu; simp [sgn_add, sgn_one]; ring
    · simp [hxu]
  have hdiff :
      W (fun x => f x + if x = u then 1 else 0) ω - W f ω =
        -2 * sgn (f u) * sgn (dotProduct ω u) := by
    calc W (fun x => f x + if x = u then 1 else 0) ω - W f ω
        = ∑ x : Vec m, (sgn (f x + if x = u then 1 else 0) * sgn (dotProduct ω x) -
            sgn (f x) * sgn (dotProduct ω x)) := by
          simp only [W, walsh, Finset.sum_sub_distrib]
      _ = ∑ x : Vec m, (if x = u then -2 * sgn (f u) * sgn (dotProduct ω u) else 0) :=
          Finset.sum_congr rfl fun x _ => hterm x
      _ = -2 * sgn (f u) * sgn (dotProduct ω u) := by simp
  linarith

/-- The transpose (adjoint with respect to `dotProduct`) of a linear map on `𝔽₂ᵐ`. -/
def linearTranspose {m : ℕ} (T : Vec m →ₗ[ZMod 2] Vec m) : Vec m →ₗ[ZMod 2] Vec m where
  toFun y i := dotProduct y (T (Pi.single i 1))
  map_add' y₁ y₂ := by ext i; simp [add_dotProduct]
  map_smul' c y := by ext i; simp [smul_dotProduct]

lemma dotProduct_linearTranspose {m : ℕ} (T : Vec m →ₗ[ZMod 2] Vec m) (y x : Vec m) :
    dotProduct (linearTranspose T y) x = dotProduct y (T x) := by
  have hx : x = ∑ i : Fin m, x i • Pi.single i (1 : ZMod 2) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hx, map_sum]
  simp only [dotProduct, linearTranspose, LinearMap.coe_mk, AddHom.coe_mk,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_smul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- The transpose of a `LinearEquiv` on `𝔽₂ᵐ` is itself a `LinearEquiv`. -/
noncomputable def linearEquivTranspose {m : ℕ} (e : Vec m ≃ₗ[ZMod 2] Vec m) :
    Vec m ≃ₗ[ZMod 2] Vec m :=
  LinearEquiv.ofBijective (linearTranspose e.toLinearMap) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, rfl⟩
    rw [injective_iff_map_eq_zero]
    intro y hy
    ext i
    have hdot : dotProduct y (Pi.single i 1) = 0 := by
      have h1 : dotProduct (linearTranspose e.toLinearMap y) (e.symm (Pi.single i 1)) = 0 := by
        rw [hy, zero_dotProduct]
      rw [dotProduct_linearTranspose] at h1
      simpa using h1
    simpa [dotProduct_single] using hdot

lemma W_comp_linearEquiv {m : ℕ} (f : Vec m → ZMod 2) (e : Vec m ≃ₗ[ZMod 2] Vec m) (ω : Vec m) :
    W (fun x => f (e x)) ω = W f ((linearEquivTranspose e).symm ω) := by
  simp only [W, walsh]
  rw [← Equiv.sum_comp e.toEquiv (fun y => sgn (f y) * sgn (dotProduct ((linearEquivTranspose e).symm ω) y))]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 2
  have h := dotProduct_linearTranspose e.toLinearMap ((linearEquivTranspose e).symm ω) x
  have happly : linearTranspose e.toLinearMap ((linearEquivTranspose e).symm ω) = ω :=
    (linearEquivTranspose e).apply_symm_apply ω
  rw [happly] at h
  exact h

lemma walsh_comp_linearEquiv {m : ℕ} (F : Vec m → ℤ) (e : Vec m ≃ₗ[ZMod 2] Vec m) (ω : Vec m) :
    walsh (fun x => F (e x)) ω = walsh F ((linearEquivTranspose e).symm ω) := by
  simp only [walsh]
  rw [← Equiv.sum_comp e.toEquiv (fun y => F y * sgn (dotProduct ((linearEquivTranspose e).symm ω) y))]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 2
  have h := dotProduct_linearTranspose e.toLinearMap ((linearEquivTranspose e).symm ω) x
  have happly : linearTranspose e.toLinearMap ((linearEquivTranspose e).symm ω) = ω :=
    (linearEquivTranspose e).apply_symm_apply ω
  rw [happly] at h
  exact h

/-! ### Self-Contained Mod-4, Mod-8, and Mod-16 Divisibility via Finite Differences -/

/-- Exact mod-4 congruence: for `m ≥ 2`, `W f ω ≡ 2 * wt f [ZMOD 4]`. -/
lemma W_mod_four {m : ℕ} (hm : 2 ≤ m) (f : Vec m → ZMod 2) (ω : Vec m) :
    (4 : ℤ) ∣ (W f ω - 2 * (wt f : ℤ)) := by
  have h1 : ∀ x : Vec m,
      sgn (f x) * sgn (dotProduct ω x) =
      1 - 2 * ((f x).val : ℤ) - 2 * ((dotProduct ω x).val : ℤ) +
        4 * ((f x).val : ℤ) * ((dotProduct ω x).val : ℤ) := by
    intro x
    rw [sgn_eq_one_sub_two_val, sgn_eq_one_sub_two_val]
    ring
  have hwt : (∑ x : Vec m, ((f x).val : ℤ)) = (wt f : ℤ) := by
    have hv : ∀ x : Vec m, ((f x).val : ℤ) = if f x = 1 then 1 else 0 := by
      intro x; rcases zmod2_cases (f x) with hfx | hfx <;> rw [hfx] <;> decide
    simp_rw [hv, Finset.sum_boole, wt]
  have hW : W f ω =
      (2 : ℤ) ^ m - 2 * (wt f : ℤ) - 2 * (∑ x : Vec m, ((dotProduct ω x).val : ℤ)) +
        4 * (∑ x : Vec m, ((f x).val : ℤ) * ((dotProduct ω x).val : ℤ)) := by
    simp only [W, walsh]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, card_vec, ← Finset.mul_sum]
    rw [hwt]
    simp only [nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    have h4 : (∑ x : Vec m, 4 * ((f x).val : ℤ) * ((dotProduct ω x).val : ℤ)) =
        4 * ∑ x : Vec m, ((f x).val : ℤ) * ((dotProduct ω x).val : ℤ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
    rw [h4]
  have hdot_sum : 2 * (∑ x : Vec m, ((dotProduct ω x).val : ℤ)) =
      (2 : ℤ) ^ m - if ω = 0 then (2 : ℤ) ^ m else 0 := by
    have hs := sum_sgn_dotProduct_right ω
    simp_rw [sgn_eq_one_sub_two_val, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, card_vec, ← Finset.mul_sum] at hs
    simp only [nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat] at hs
    linarith
  have hdvd2m : (4 : ℤ) ∣ (2 : ℤ) ^ m := by
    have : (2 : ℤ) ^ m = 4 * (2 : ℤ) ^ (m - 2) := by
      calc (2 : ℤ) ^ m = (2 : ℤ) ^ (2 + (m - 2)) := by rw [Nat.add_sub_of_le hm]
        _ = 4 * (2 : ℤ) ^ (m - 2) := by rw [pow_add]; norm_num
    exact ⟨(2 : ℤ) ^ (m - 2), this⟩
  have hrew : W f ω - 2 * (wt f : ℤ) =
      (if ω = 0 then (2 : ℤ) ^ m else 0) - 4 * (wt f : ℤ) +
        4 * (∑ x : Vec m, ((f x).val : ℤ) * ((dotProduct ω x).val : ℤ)) := by
    linarith
  rw [hrew]
  refine dvd_add (dvd_sub ?_ (dvd_mul_right 4 _)) (dvd_mul_right 4 _)
  split_ifs
  · exact hdvd2m
  · exact dvd_zero 4

lemma four_dvd_W_of_even_wt {m : ℕ} (hm : 2 ≤ m) (f : Vec m → ZMod 2)
    (heven : Even (wt f)) (ω : Vec m) : (4 : ℤ) ∣ W f ω := by
  rcases heven with ⟨k, hk⟩
  have h := W_mod_four hm f ω
  have h2 : (4 : ℤ) ∣ 2 * (wt f : ℤ) := ⟨k, by omega⟩
  have := dvd_add h h2
  simpa using this

lemma four_dvd_W_of_balanced {m : ℕ} (hm : 2 ≤ m) (f : Vec m → ZMod 2)
    (hbal : IsBalanced f) (ω : Vec m) : (4 : ℤ) ∣ W f ω := by
  apply four_dvd_W_of_even_wt hm f _ ω
  have h0 := W_zero_eq f
  rw [hbal] at h0
  have h2m : (2 : ℤ) ^ m = 2 * (2 : ℤ) ^ (m - 1) := by
    calc (2 : ℤ) ^ m = (2 : ℤ) ^ (1 + (m - 1)) := by rw [Nat.add_sub_of_le (by omega)]
      _ = 2 * (2 : ℤ) ^ (m - 1) := by rw [pow_add]; norm_num
  have h2m2 : (2 : ℤ) ^ (m - 1) = 2 * (2 : ℤ) ^ (m - 2) := by
    calc (2 : ℤ) ^ (m - 1) = (2 : ℤ) ^ (1 + (m - 2)) := by
          congr 1; omega
      _ = 2 * (2 : ℤ) ^ (m - 2) := by rw [pow_add]; norm_num
  refine ⟨2 ^ (m - 2), ?_⟩
  have hcast : (wt f : ℤ) = (2 : ℤ) ^ (m - 2) + (2 : ℤ) ^ (m - 2) := by linarith
  exact_mod_cast hcast

/-- Helper: any sum of `±1` over a finite set of even cardinality is even. -/
lemma even_sum_pm_one {α : Type*} (S : Finset α) (hS : Even S.card)
    (g : α → ℤ) (hg : ∀ x ∈ S, g x = 1 ∨ g x = -1) : (2 : ℤ) ∣ ∑ x ∈ S, g x := by
  have hmod : ∀ x ∈ S, (2 : ℤ) ∣ (g x - 1) := by
    intro x hx
    rcases hg x hx with h | h <;> rw [h] <;> decide
  have hsub : (2 : ℤ) ∣ ∑ x ∈ S, (g x - 1) := Finset.dvd_sum hmod
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hsub
  rcases hS with ⟨k, hk⟩
  have hcard : (2 : ℤ) ∣ (S.card : ℤ) := ⟨k, by omega⟩
  have := dvd_add hsub hcard
  simpa using this

/-- The kernel of `k` linear functionals on `𝔽₂ᵐ` has cardinality `≥ 2^{m-k}`, hence even when `k < m`. -/
lemma even_card_ker_linearMap {m k : ℕ} (hk : k < m)
    (L : Vec m →ₗ[ZMod 2] Vec k) :
    Even (Finset.univ.filter (fun x : Vec m => L x = 0)).card := by
  classical
  have hcard : (Finset.univ.filter (fun x : Vec m => L x = 0)).card =
      Fintype.card (LinearMap.ker L) := by
    rw [Fintype.card_subtype]
    simp only [LinearMap.mem_ker]
  rw [hcard]
  have hdim_ker : 1 ≤ Module.finrank (ZMod 2) (LinearMap.ker L) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    have hV : Module.finrank (ZMod 2) (Vec m) = m := by simp [Vec]
    have hW : Module.finrank (ZMod 2) (LinearMap.range L) ≤ k := by
      calc Module.finrank (ZMod 2) (LinearMap.range L)
          ≤ Module.finrank (ZMod 2) (Vec k) := Submodule.finrank_le _
        _ = k := by simp [Vec]
    omega
  have hker_card : Fintype.card (LinearMap.ker L) =
      2 ^ Module.finrank (ZMod 2) (LinearMap.ker L) := by
    have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker L)
    simpa using h
  rw [hker_card]
  have hpow : 2 ^ Module.finrank (ZMod 2) (LinearMap.ker L) =
      2 * 2 ^ (Module.finrank (ZMod 2) (LinearMap.ker L) - 1) := by
    calc 2 ^ Module.finrank (ZMod 2) (LinearMap.ker L)
        = 2 ^ (1 + (Module.finrank (ZMod 2) (LinearMap.ker L) - 1)) := by
          rw [Nat.add_sub_of_le hdim_ker]
      _ = 2 * 2 ^ (Module.finrank (ZMod 2) (LinearMap.ker L) - 1) := by rw [pow_add]; ring
  exact ⟨2 ^ (Module.finrank (ZMod 2) (LinearMap.ker L) - 1), by omega⟩

/-- Second finite differences of `W f` are always divisible by 8 for `m ≥ 3`. -/
lemma W_second_diff_mod_eight {m : ℕ} (hm : 3 ≤ m) (f : Vec m → ZMod 2) (a u v : Vec m) :
    (8 : ℤ) ∣ (W f a + W f (a + u) + W f (a + v) + W f (a + u + v)) := by
  have hexp :
      W f a + W f (a + u) + W f (a + v) + W f (a + u + v) =
      ∑ x : Vec m, sgn (f x) * sgn (dotProduct a x) *
        ((1 + sgn (dotProduct u x)) * (1 + sgn (dotProduct v x))) := by
    simp only [W, walsh, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [add_dotProduct, sgn_add]
    ring
  rw [hexp]
  let L : Vec m →ₗ[ZMod 2] Vec 2 :=
    { toFun := fun x i => if i = 0 then dotProduct u x else dotProduct v x
      map_add' := fun x y => by ext i; fin_cases i <;> simp [dotProduct_add]
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [dotProduct_smul] }
  let K := Finset.univ.filter (fun x : Vec m => L x = 0)
  have hterm : ∀ x : Vec m,
      sgn (f x) * sgn (dotProduct a x) *
        ((1 + sgn (dotProduct u x)) * (1 + sgn (dotProduct v x))) =
      if x ∈ K then 4 * (sgn (f x) * sgn (dotProduct a x)) else 0 := by
    intro x
    have hK : x ∈ K ↔ dotProduct u x = 0 ∧ dotProduct v x = 0 := by
      simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, Pi.zero_apply, L,
        LinearMap.coe_mk, AddHom.coe_mk]
      constructor
      · intro h; exact ⟨by simpa using h 0, by simpa using h 1⟩
      · rintro ⟨h0, h1⟩ i; fin_cases i <;> simpa
    by_cases hx : x ∈ K
    · rw [if_pos hx]
      rcases hK.mp hx with ⟨hu, hv⟩
      rw [hu, hv, sgn_zero]; ring
    · rw [if_neg hx]
      have hnot : ¬ (dotProduct u x = 0 ∧ dotProduct v x = 0) := fun h => hx (hK.mpr h)
      rcases zmod2_cases (dotProduct u x) with hu | hu <;>
      rcases zmod2_cases (dotProduct v x) with hv | hv
      · exact absurd ⟨hu, hv⟩ hnot
      · simp [hu, hv, sgn_one]
      · simp [hu, hv, sgn_one]
      · simp [hu, hv, sgn_one]
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter,
    Finset.univ_inter, ← Finset.mul_sum]
  have hev : Even K.card := even_card_ker_linearMap (by omega) L
  have hdvd2 : (2 : ℤ) ∣ ∑ x ∈ K, sgn (f x) * sgn (dotProduct a x) := by
    apply even_sum_pm_one K hev
    intro x _
    rcases zmod2_cases (f x) with hfx | hfx <;> rcases zmod2_cases (dotProduct a x) with hax | hax <;>
      simp [hfx, hax, sgn]
  rcases hdvd2 with ⟨t, ht⟩
  exact ⟨t, by linarith⟩

/-- Third finite differences of `W f` are always divisible by 16 for `m ≥ 4`. -/
lemma W_third_diff_mod_sixteen {m : ℕ} (hm : 4 ≤ m) (f : Vec m → ZMod 2) (a u₁ u₂ u₃ : Vec m) :
    (16 : ℤ) ∣ ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
      W f (a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) := by
  have hexp :
      (∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
        W f (a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃)) =
      ∑ x : Vec m, sgn (f x) * sgn (dotProduct a x) *
        ((1 + sgn (dotProduct u₁ x)) * (1 + sgn (dotProduct u₂ x)) * (1 + sgn (dotProduct u₃ x))) := by
    simp_rw [sum_zmod2, zero_smul, one_smul, add_zero, W, walsh, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [add_dotProduct, sgn_add]
    ring
  rw [hexp]
  let L : Vec m →ₗ[ZMod 2] Vec 3 :=
    { toFun := fun x i =>
        if i = 0 then dotProduct u₁ x
        else if i = 1 then dotProduct u₂ x
        else dotProduct u₃ x
      map_add' := fun x y => by ext i; fin_cases i <;> simp [dotProduct_add]
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [dotProduct_smul] }
  let K := Finset.univ.filter (fun x : Vec m => L x = 0)
  have hterm : ∀ x : Vec m,
      sgn (f x) * sgn (dotProduct a x) *
        ((1 + sgn (dotProduct u₁ x)) * (1 + sgn (dotProduct u₂ x)) * (1 + sgn (dotProduct u₃ x))) =
      if x ∈ K then 8 * (sgn (f x) * sgn (dotProduct a x)) else 0 := by
    intro x
    have hK : x ∈ K ↔ dotProduct u₁ x = 0 ∧ dotProduct u₂ x = 0 ∧ dotProduct u₃ x = 0 := by
      simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, Pi.zero_apply, L,
        LinearMap.coe_mk, AddHom.coe_mk]
      constructor
      · intro h; exact ⟨by simpa using h 0, by simpa using h 1, by simpa using h 2⟩
      · rintro ⟨h0, h1, h2⟩ i; fin_cases i <;> simpa
    by_cases hx : x ∈ K
    · rw [if_pos hx]
      rcases hK.mp hx with ⟨h1, h2, h3⟩
      rw [h1, h2, h3, sgn_zero]; ring
    · rw [if_neg hx]
      have hnot : ¬ (dotProduct u₁ x = 0 ∧ dotProduct u₂ x = 0 ∧ dotProduct u₃ x = 0) :=
        fun h => hx (hK.mpr h)
      rcases zmod2_cases (dotProduct u₁ x) with h1 | h1 <;>
      rcases zmod2_cases (dotProduct u₂ x) with h2 | h2 <;>
      rcases zmod2_cases (dotProduct u₃ x) with h3 | h3
      · exact absurd ⟨h1, h2, h3⟩ hnot
      all_goals simp [h1, h2, h3, sgn_one, sgn_zero]
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter,
    Finset.univ_inter, ← Finset.mul_sum]
  have hev : Even K.card := even_card_ker_linearMap (by omega) L
  have hdvd2 : (2 : ℤ) ∣ ∑ x ∈ K, sgn (f x) * sgn (dotProduct a x) := by
    apply even_sum_pm_one K hev
    intro x _
    rcases zmod2_cases (f x) with hfx | hfx <;> rcases zmod2_cases (dotProduct a x) with hax | hax <;>
      simp [hfx, hax, sgn]
  rcases hdvd2 with ⟨t, ht⟩
  exact ⟨t, by linarith⟩

/-- A Boolean function on `𝔽₂ᵐ` whose second finite differences all vanish is affine. -/
lemma affine_of_second_diff_zero {m : ℕ} (g : Vec m → ZMod 2)
    (h : ∀ a u v : Vec m, g a + g (a + u) + g (a + v) + g (a + u + v) = 0) :
    ∃ (u : Vec m) (c : ZMod 2), ∀ a : Vec m, g a = dotProduct a u + c := by
  let c : ZMod 2 := g 0
  let l : Vec m → ZMod 2 := fun a => g a + c
  have hl0 : l 0 = 0 := by simp [l, c, zmod2_add_self]
  have hladd : ∀ u v : Vec m, l (u + v) = l u + l v := by
    intro u v
    have h0 := h 0 u v
    simp only [zero_add] at h0
    simp only [l, c]
    rcases zmod2_cases (g 0) with ha | ha <;>
    rcases zmod2_cases (g u) with hb | hb <;>
    rcases zmod2_cases (g v) with hc | hc <;>
    rcases zmod2_cases (g (u + v)) with hd | hd <;>
    (rw [ha, hb, hc, hd] at h0 ⊢; revert h0; decide)
  let u : Vec m := fun i => l (Pi.single i 1)
  refine ⟨u, c, fun a => ?_⟩
  have hlin : l a = dotProduct a u := by
    have ha : a = ∑ i : Fin m, a i • Pi.single i (1 : ZMod 2) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have hsum : ∀ s : Finset (Fin m),
        l (∑ i ∈ s, a i • Pi.single i (1 : ZMod 2)) = ∑ i ∈ s, a i * u i := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [hl0]
      | insert i s hi ih =>
        rw [Finset.sum_insert hi, hladd, ih, Finset.sum_insert hi]
        congr 1
        rcases zmod2_cases (a i) with hai | hai
        · simp [hai, hl0]
        · simp [hai, u]
    conv_lhs => rw [ha]
    rw [hsum, dotProduct]
  have hg : g a = l a + c := by
    simp only [l, c, add_assoc, zmod2_add_self, add_zero]
  rw [hg, hlin]

end E9Elimination
