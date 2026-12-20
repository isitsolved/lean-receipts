import E19.Budget
import E19.Arrange
import E19.Projections
import E19.Endpoints

/-!
# The radius condition and the large first-row case
-/
noncomputable section
namespace E19.Boundary
open Matrix Frames Factors Spectral
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker
variable {n : Type} [Fintype n]

open Pencil
def radius (X : Mat n) : ℝ := Real.sqrt (X*X).trace.re / 2

theorem joint_hermitian (A B : Mat n) : (joint A B).IsHermitian := by
  rw [joint_cols]
  exact (Matrix.posSemidef_self_mul_conjTranspose _).isHermitian

theorem radius_spec {X : Mat n} (h : X.IsHermitian) :
    0 ≤ radius X ∧ 4 * radius X ^ 2 = (X*X).trace.re := by
  have hn := (Complex.le_def.mp (Matrix.posSemidef_conjTranspose_mul_self X).trace_nonneg).1
  rw [h.eq] at hn
  unfold radius
  constructor
  · positivity
  rw [div_pow, Real.sq_sqrt hn]
  ring

theorem zero_radius {X : Mat n} (h : X.IsHermitian) (hz : (X*X).trace.re = 0) : X = 0 := by
  have hn := Complex.le_def.mp (Matrix.posSemidef_conjTranspose_mul_self X).trace_nonneg
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  apply Complex.ext
  · rwa [h.eq]
  · exact hn.2.symm

theorem square_conjugate [DecidableEq n] {X U : Mat n} (hu : U ∈ unitaryGroup n ℂ) :
    ((U*X*Uᴴ)*(U*X*Uᴴ)).trace = (X*X).trace := by
  have he : (U*X*Uᴴ)*(U*X*Uᴴ) = U*(X*X)*Uᴴ := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, left hu, Matrix.one_mul]
  rw [he, trace_mul_cycle, left hu, Matrix.one_mul]

variable {A B : Mat Three} {a c : ℝ}

theorem exact_budget (h : Arranged A B a) (hc : 0 < c)
    (he : 4*c^2 = (joint A B * joint A B).trace.re) :
    Budget (slice A B 1) (slice A B 2) (a^2) (weight (B 1)) (weight (B 2)) c := by
  let V := cols (flat A) (flat B)
  have hm : Vᴴ*V = (slice A B 1)ᴴ * slice A B 1 + (slice A B 2)ᴴ * slice A B 2 +
      single 1 1 ((a^2 : ℝ) : ℂ) := by
    simpa only [slice, V, h.zero, h.first, initial_gram] using gram_rows A B
  have ht : trace (joint A B * joint A B) = trace ((Vᴴ*V)*(Vᴴ*V)) := by
    rw [joint_cols]
    change trace (V*Vᴴ*(V*Vᴴ)) = _
    rw [Matrix.mul_assoc V, trace_mul_comm V]
    simp only [Matrix.mul_assoc]
  refine ⟨sq_nonneg _,hc,last_weight _ _,last_weight _ _,?_⟩
  rw [he, ht, hm, Gram.second_moment, Matrix.add_apply, Complex.add_re]
  simp only [slice, last_weight]

theorem standard (h : Arranged A B a) (hc : 0 < c)
    (hl : Separable (finalBlock A B a c)) :
    Separable (c • (1 : Joint Three Three) + joint A B) := by
  have hi (i : Three) (hi : i ≠ 0) : Separable (initialBlock B a c i) :=
    Pair.on_levels i hi hc a (B i) (h.support i hi)
  have hr (i : Three) : Separable (remainder A i) :=
    separable_product (atom_pos i) (outer_pos _)
  rw [h.assemble]
  exact ((((hi 1 (by decide)).add (hi 2 (by decide))).add hl).add (hr 1)).add (hr 2)

theorem large_or_zero (h : Arranged A B a) (hc : 0 < c)
    (he : 4*c^2 = (joint A B * joint A B).trace.re) (hcase : c ≤ a^2 ∨ a = 0) :
    Separable (c • (1 : Joint Three Three) + joint A B) := by
  have b := exact_budget h hc he
  apply standard h hc
  unfold finalBlock
  apply contraction_nonneg _ _ b.available b.swap.available
  rcases hcase with hcase|rfl
  · exact b.large hcase
  · simpa using b.one_charge

end E19.Boundary

/-!
## Assembly at the exact radius for special orientations
-/
namespace E19.Boundary
open Matrix Frames Factors Spectral
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker
variable {n : Type} [Fintype n] [DecidableEq n]

open Pencil
variable {A B : Mat Three} {a c : ℝ}

theorem allocate (h : Arranged A B a) {P Q R S : Mat Three}
    (htop : P + Q = c • 1 + a^2 • atom 0 0)
    (h₁ : Separable (block (0 : Three) 1 P (outer (a • basisVec 0) (B 1))
      (R + outer (B 1) (B 1))))
    (h₂ : Separable (block (0 : Three) 2 Q (outer (a • basisVec 0) (B 2))
      (S + outer (B 2) (B 2))))
    (h₃ : Separable (block (1 : Three) 2 (c • 1-R) (slice A B 1 * (slice A B 2)ᴴ)
      (c • 1-S))) :
    Separable (c • (1 : Joint Three Three) + joint A B) := by
  have hr (i : Three) : Separable (remainder A i) :=
    separable_product (atom_pos i) (outer_pos _)
  convert (((h₁.add h₂).add h₃).add (hr 1)).add (hr 2) using 1
  apply part_ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [block, remainder, slice, cols_mul, h.zero, h.first, outer_square, outer_basis, htop]
  all_goals abel

theorem perpendicular (h : Arranged A B a) (hc : 0 < c)
    (he : 4*c^2 = (joint A B * joint A B).trace.re)
    (h₁ : B 1 0 = 0) (h₂ : B 2 0 = 0) :
    Separable (c • (1 : Joint Three Three) + joint A B) := by
  by_cases ha : c ≤ a^2
  · exact large_or_zero h hc he (.inl ha)
  let q := (c+a^2)/2
  have hq : 0 < q := by unfold q; positivity
  have hq' : a^2 ≤ q := by unfold q; linarith
  have h₃ := (exact_budget h hc he).charged h₁ h₂
  have hleft := charged_first 1 (by decide) hq hc hq' (B 1) (h.support 1 (by decide)) (.inl h₁)
  have hright := charged_first 2 (by decide) hq hc hq' (B 2) (h.support 2 (by decide)) (.inl h₂)
  unfold initial at hleft hright
  refine allocate h ?_ hleft hright h₃
  rw [Pair.one_three]
  unfold q
  module

private theorem full_top (h : Arranged A B a) (hc : 0 < c) (ha : a^2 ≤ c)
    (i : Three) (hi : i ≠ 0) :
    Separable (block (0 : Three) i (c • 1) (outer (a • basisVec 0) (B i))
      ((a^2*weight (B i)/c) • atom 0 0 + outer (B i) (B i))) := by
  have hs := charged_first i hi hc hc ha (B i) (h.support i hi) (.inr rfl)
  unfold initial at hs
  apply block_top _ _ hs
  rw [← smul_add]
  apply smul_le_smul_of_nonneg_left _ hc.le
  rw [Pair.one_three]
  fin_cases i
  · exact (hi rfl).elim
  · exact le_add_of_nonneg_right (atom_pos _).nonneg
  · rw [add_right_comm (atom (0 : Three) 0) (atom 1 1)]
    exact le_add_of_nonneg_right (atom_pos _).nonneg

theorem aligned (h : Arranged A B a) (hc : 0 < c)
    (he : 4*c^2 = (joint A B * joint A B).trace.re)
    (hp : B 1 1 = 0 ∨ B 2 2 = 0) :
    Separable (c • (1 : Joint Three Three) + joint A B) := by
  by_cases ha : c ≤ a^2
  · exact large_or_zero h hc he (.inl ha)
  have hb := exact_budget h hc he
  have hf := full_top h hc (le_of_not_ge ha)
  have hg (i : Three) (hi : i ≠ 0) (hz : B i i = 0) :=
    parallel i a (B i) fun k hk => by
      by_cases e : k = i
      · exact e.symm ▸ hz
      · exact h.support i hi k hk e
  rcases hp with h₁|h₂
  · refine allocate (R := 0) (P := a^2 • atom 0 0) h (add_comm _ _) ?_ (hf 2 (by decide)) ?_
    · rw [zero_add]
      exact hg 1 (by decide) h₁
    · rw [sub_zero, ← reverse, conjTranspose_mul, conjTranspose_conjTranspose]
      exact hb.swap.single_charge 2 1
  · refine allocate (S := 0) (Q := a^2 • atom 0 0) h rfl (hf 1 (by decide)) ?_ ?_
    · rw [zero_add]
      exact hg 2 (by decide) h₂
    · rw [sub_zero]
      exact hb.single_charge 1 2

end E19.Boundary

/-!
## Passing from geometric hypotheses to the exact-radius construction

We carry the first-row conditions through the local changes of basis.
A singular second coefficient matrix forces one of the two lower
diagonal entries to vanish when the first entry is nonzero.
-/
namespace E19.Boundary
open Matrix Frames Factors Spectral
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker
variable {n : Type} [Fintype n] [DecidableEq n]

open Pencil

def PerpRows (B : Mat Three) : Prop := ∀ i, i ≠ 0 → star (B 0) ⬝ᵥ B i = 0

theorem row_dot (B : Mat n) {V : Mat n} (hv : V ∈ unitaryGroup n ℂ) (i j : n) :
    star ((B*V) i) ⬝ᵥ (B*V) j = star (B i) ⬝ᵥ B j := by
  have he : (B*V)*(B*V)ᴴ = B*Bᴴ := by
    simp only [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V Vᴴ,
      right hv, Matrix.one_mul]
  rw [dotProduct_comm, dotProduct_comm (star (B i))]
  exact congrArg (fun M : Mat n => M j i) he

theorem row_weight {B V : Mat Three} {a : ℝ} (hv : V ∈ unitaryGroup Three ℂ)
    (hb : (B*V) 0 = a • basisVec 0) : weight (B 0) = a^2 := by
  have h := row_dot B hv 0 0
  rw [hb, dot_weight, dot_weight] at h
  rw [← Complex.ofReal_injective h]
  simp [weight, Fin.sum_univ_succ, basisVec, Complex.real_smul, pow_two]

theorem perp_after {B V : Mat Three} {a : ℝ} (hv : V ∈ unitaryGroup Three ℂ)
    (hb : (B*V) 0 = a • basisVec 0) (L R : Mat Two)
    (h : PerpRows B) (ha : a ≠ 0) :
    ∀ i, i ≠ 0 → (pad L * (B*V) * pad R) i 0 = 0 := by
  have hz (i : Three) (hi : i ≠ 0) : (B*V) i 0 = 0 := by
    have he := (row_dot B hv 0 i).trans (h i hi)
    rw [hb] at he
    simp [basisVec, dotProduct, Fin.sum_univ_succ, Complex.real_smul, ha] at he
    exact he
  intro i hi
  cases i using Fin.cases
  · exact (hi rfl).elim
  rename_i k
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp only [pad_zero_zero, pad_succ_zero, mul_one, mul_zero, Finset.sum_const_zero, add_zero]
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp [hz _ (Fin.succ_ne_zero _)]

theorem prepare {A : Mat Three} (ha : A 0 = 0) (B : Mat Three) :
    ∃ (U V : Mat Three) (a : ℝ), U ∈ unitaryGroup Three ℂ ∧ V ∈ unitaryGroup Three ℂ ∧
      Arranged (U*A*V) (U*B*V) a ∧ weight (B 0) = a^2 ∧
      (PerpRows B → a ≠ 0 → ∀ i, i ≠ 0 → (U*B*V) i 0 = 0) := by
  obtain ⟨V,a,hv,_,hb⟩ := align_row B 0
  obtain ⟨L,R,d,hl,hr,_,he⟩ := svd (corner (B*V))
  refine ⟨pad L,V*pad R,a,pad_unitary hl,mul_mem hv (pad_unitary hr),?_,row_weight hv hb,?_⟩
  · rw [← Matrix.mul_assoc _ V, Matrix.mul_assoc (pad L) A V,
      ← Matrix.mul_assoc (pad L*B) V, Matrix.mul_assoc (pad L) B V]
    refine ⟨row_zero ((pad_row L (A*V)).trans (row_zero ha _)) _,
      pad_first ((pad_row L (B*V)).trans hb) _, ?_⟩
    intro i hi j hj hne
    cases i using Fin.cases
    · exact (hi rfl).elim
    cases j using Fin.cases
    · exact (hj rfl).elim
    rename_i i j
    have hij : i ≠ j := fun e => hne (congrArg Fin.succ e.symm)
    change corner (pad L * (B*V) * pad R) i j = 0
    rw [corner_mul, he, diagonal_apply_ne _ hij]
  · simpa only [Matrix.mul_assoc] using perp_after hv hb L R

theorem drops {A B : Mat Three} {a : ℝ} (h : Arranged A B a)
    (hb : B.det = 0) (ha : a ≠ 0) : B 1 1 = 0 ∨ B 2 2 = 0 := by
  rw [Matrix.det_fin_three] at hb
  simp only [h.first, Pi.smul_apply, basisVec, Complex.real_smul,
    h.support 1 (by decide) 2 (by decide) (by decide),
    h.support 2 (by decide) 1 (by decide) (by decide)] at hb
  simpa [ha] using hb

end E19.Boundary

/-!
## Oriented separability at the exact two-spike PPT radius

These are conclusions about the displayed orientation. In particular
`two_singular` does not assume that the two columns are orthogonal,
unit, or linearly independent.
-/
namespace E19.Boundary
open Matrix Frames Factors Spectral
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker
variable {n : Type} [Fintype n] [DecidableEq n]

open Pencil

variable {A B : Mat Three} {c : ℝ}

/-- A zero row in the first factor, and one of the three geometric
conditions for the second factor. -/
theorem at_radius (ha : A 0 = 0) (hc : 0 ≤ c)
    (he : 4*c^2 = (joint A B * joint A B).trace.re)
    (hcase : PerpRows B ∨ B.det = 0 ∨ c ≤ weight (B 0)) :
    Separable (c • (1 : Joint Three Three) + joint A B) := by
  rcases hc.eq_or_lt with rfl|hc
  · have hz := zero_radius (joint_hermitian A B) (by rw [← he]; norm_num)
    rw [hz,zero_smul, add_zero]
    exact Separable.zero
  obtain ⟨U,V,a,hu,hv,h,hw,ho⟩ := prepare ha B
  have he' : 4*c^2 =
      (joint (U*A*V) (U*B*V) * joint (U*A*V) (U*B*V)).trace.re := by
    rw [joint_action, square_conjugate (local_unitary hu hv), he]
  apply undo hu hv
  rw [← joint_action]
  by_cases hz : a = 0
  · exact large_or_zero h hc he' (.inr hz)
  rcases hcase with hp|hs|hl
  · exact perpendicular h hc he' (ho hp hz 1 (by decide)) (ho hp hz 2 (by decide))
  · have hd : (U*B*V).det = 0 := by rw [det_mul, det_mul, hs, mul_zero, zero_mul]
    exact aligned h hc he' (drops h hd hz)
  · rw [hw] at hl
    exact large_or_zero h hc he' (.inl hl)

/-- One may first choose a local basis on either subsystem. -/
theorem in_basis (A B : Mat Three) {U V : Mat Three}
    (hu : U ∈ unitaryGroup Three ℂ) (hv : V ∈ unitaryGroup Three ℂ)
    (ha : (U*A*V) 0 = 0)
    (hcase : PerpRows (U*B*V) ∨ (U*B*V).det = 0 ∨
      radius (joint A B) ≤ weight ((U*B*V) 0)) :
    Separable (radius (joint A B) • (1 : Joint Three Three) + joint A B) := by
  obtain ⟨hc,he⟩ := radius_spec (joint_hermitian A B)
  apply undo hu hv
  rw [← joint_action]
  apply at_radius ha hc _ hcase
  rw [joint_action, square_conjugate (local_unitary hu hv), he]

theorem perpendicular_rows (ha : A 0 = 0) (hb : PerpRows B) :
    Separable (radius (joint A B) • (1 : Joint Three Three) + joint A B) := by
  obtain ⟨hc,he⟩ := radius_spec (joint_hermitian A B)
  exact at_radius ha hc he (.inl hb)

/-- Schmidt rank at most two for each column, in any starting bases. -/
theorem two_singular (ha : A.det = 0) (hb : B.det = 0) :
    Separable (radius (joint A B) • (1 : Joint Three Three) + joint A B) := by
  obtain ⟨x,hx,hz⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr ha
  obtain ⟨U,hu,he⟩ := null_frame A x 0 hx hz
  exact in_basis A B hu (one_mem _) (by simpa using he)
    (.inr (.inl (by rw [Matrix.mul_one, det_mul, hb, mul_zero])))

end E19.Boundary

/-!
## Perpendicularity of a single row in adapted coordinates

The pair involving the heavier row takes all the isotropic coefficient
on the common coordinate. For the lighter row one can use just the
contribution from the first row of B. The filtered last pair only needs
perpendicularity of this lighter row.
-/
namespace E19.Boundary
open Matrix Frames Factors Spectral Pencil
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker
variable {A B : Mat Three} {a c : ℝ}

def SmallerPerp (B : Mat Three) : Prop :=
  (weight (B 2) ≤ weight (B 1) ∧ B 2 0 = 0) ∨
  (weight (B 1) ≤ weight (B 2) ∧ B 1 0 = 0)

theorem smaller (h : Arranged A B a) (hc : 0 ≤ c)
    (he : 4*c^2 = (joint A B * joint A B).trace.re)
    (hs : SmallerPerp B) :
    Separable (c • (1 : Joint Three Three) + joint A B) := by
  rcases hc.eq_or_lt with rfl|hc
  · have hz := zero_radius (joint_hermitian A B) (by rw [← he]; norm_num)
    rw [hz,zero_smul,add_zero]
    exact Separable.zero
  by_cases hl : c ≤ a^2 ∨ a = 0
  · exact large_or_zero h hc he hl
  push Not at hl
  have hpa := sq_pos_of_ne_zero hl.2
  have hb := exact_budget h hc he
  have heavy (i : Three) (hi : i ≠ 0) :=
    charged_first i hi hc hc hl.1.le (B i) (h.support i hi) (.inr rfl)
  have light (i : Three) (hi : i ≠ 0) (hz : B i 0 = 0) :=
    charged_first i hi hpa hc le_rfl (B i) (h.support i hi) (.inl hz)
  unfold initial at heavy light
  rcases hs with ⟨hd,hz⟩|⟨hd,hz⟩
  · refine allocate h ?_ (heavy 1 (by decide)) (light 2 (by decide) hz)
      (hb.charged_sorted hd hz 1 2)
    rw [Pair.one_three]
    module
  · refine allocate h ?_ (light 1 (by decide) hz) (heavy 2 (by decide)) ?_
    · rw [Pair.one_three]
      module
    · rw [← reverse, conjTranspose_mul, conjTranspose_conjTranspose]
      exact hb.swap.charged_sorted hd hz 2 1

theorem smaller_in_basis (A B : Mat Three) {U V : Mat Three} {a : ℝ}
    (hu : U ∈ unitaryGroup Three ℂ) (hv : V ∈ unitaryGroup Three ℂ)
    (h : Arranged (U*A*V) (U*B*V) a) (hs : SmallerPerp (U*B*V)) :
    Separable (radius (joint A B) • (1 : Joint Three Three) + joint A B) := by
  obtain ⟨hc,he⟩ := radius_spec (joint_hermitian A B)
  apply undo hu hv
  rw [← joint_action]
  apply smaller h hc _ hs
  rw [joint_action, square_conjugate (local_unitary hu hv), he]

end E19.Boundary

/-!
## Recovering a two-spike spectral representation from a factorization

In a two-column factorization the trace and the trace of the square
determine the two eigenvalues. We turn that statement into orthonormal
witnesses on the joint space.
-/
namespace E19.Boundary
open Matrix Frames Factors Spectral
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker
variable {n : Type} [Fintype n] [DecidableEq n]

open Pencil

private theorem normalized {x y : Sites → ℂ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx : star x ⬝ᵥ x = (s : ℂ)) (hy : star y ⬝ᵥ y = (t : ℂ))
    (hz : star x ⬝ᵥ y = 0) :
    ∃ u v : Sites → ℂ, OrthoPair u v ∧ outer x x + outer y y = spikes u v s t := by
  have norm {z : Sites → ℂ} {r : ℝ} (hr : 0 < r) (h : star z ⬝ᵥ z = (r : ℂ)) :
      star ((Real.sqrt r)⁻¹ • z) ⬝ᵥ ((Real.sqrt r)⁻¹ • z) = 1 := by
    rw [star_smul, star_trivial, smul_dotProduct, dotProduct_smul, h, smul_smul,
      ← pow_two, inv_pow, Real.sq_sqrt hr.le, Complex.real_smul, Complex.ofReal_inv]
    exact inv_mul_cancel₀ (by exact_mod_cast hr.ne')
  have recover (z : Sites → ℂ) {r : ℝ} (hr : 0 < r) :
      r • outer ((Real.sqrt r)⁻¹ • z) ((Real.sqrt r)⁻¹ • z) = outer z z := by
    rw [outer_square, inv_pow, Real.sq_sqrt hr.le, smul_inv_smul₀ hr.ne']
  refine ⟨_,_,⟨norm hs hx,norm ht hy,?_⟩,?_⟩
  · rw [star_smul, star_trivial, smul_dotProduct, dotProduct_smul, hz, smul_zero, smul_zero]
  · rw [spikes, recover x hs, recover y ht]

private theorem directions (X : Matrix Sites Two ℂ) (r w : ℝ) (hr : 0 < r) (hw : 0 < w)
    (h : Xᴴ*X = diagonal ![(r : ℂ), (w : ℂ)]) :
    ∃ x y : Sites → ℂ, OrthoPair x y ∧ X*Xᴴ = spikes x y r w := by
  have hx : star (X.col 0) ⬝ᵥ X.col 0 = (r : ℂ) := by
    change (Xᴴ*X) 0 0 = _
    rw [h, diagonal_apply_eq]
    rfl
  have hy : star (X.col 1) ⬝ᵥ X.col 1 = (w : ℂ) := by
    change (Xᴴ*X) 1 1 = _
    rw [h, diagonal_apply_eq]
    rfl
  have hz : star (X.col 0) ⬝ᵥ X.col 1 = 0 := by
    change (Xᴴ*X) 0 1 = _
    rw [h, diagonal_apply_ne _ (by decide)]
  obtain ⟨x,y,ho,he⟩ := normalized hr hw hx hy hz
  refine ⟨x,y,ho,?_⟩
  rw [← he]
  ext i j
  simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem recover {A B : Mat Three} {s t : ℝ} (ht : 0 < t) (hst : t ≤ s)
    (h : Moments (joint A B) s t) :
    ∃ x y : Sites → ℂ, OrthoPair x y ∧ joint A B = spikes x y s t := by
  rw [joint_cols, moments_gram] at h
  let X := cols (flat A) (flat B)
  let M := Xᴴ*X
  have hh : M.IsHermitian := (Matrix.posSemidef_conjTranspose_mul_self X).isHermitian
  obtain ⟨V,hv,he⟩ := diagonalize hh
  let r := hh.eigenvalues 0
  let w := hh.eigenvalues 1
  have e₁ : r+w = s+t := by
    have hm : M.trace.re = s+t := h.1
    simpa only [real_trace hh, Fin.sum_univ_two] using hm
  have e₂ : r^2+w^2 = s^2+t^2 := by
    have hm : (M*M).trace.re = s^2+t^2 := h.2
    simpa only [square_trace hh, Fin.sum_univ_two] using hm
  have hg : (X*V)ᴴ * (X*V) = diagonal ![(r : ℂ), (w : ℂ)] := by
    rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Vᴴ]
    change Vᴴ*M*V = _
    rw [he]
    congr 1
    funext i
    fin_cases i <;> rfl
  have hm : joint A B = X*V*(X*V)ᴴ := by
    rw [joint_cols]
    change X*Xᴴ = _
    simp only [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V Vᴴ, right hv,
      Matrix.one_mul]
  have e : (r-s)*(r-t) = 0 := by
    linarith only [e₂, congrArg (fun u : ℝ => u^2) e₁, congrArg (fun u : ℝ => u*r) e₁]
  rcases mul_eq_zero.mp e with er|er
  · rw [sub_eq_zero.mp er, show w = t by linarith only [er,e₁]] at hg
    rw [hm]
    exact directions _ _ _ (ht.trans_le hst) ht hg
  · rw [sub_eq_zero.mp er, show w = s by linarith only [er,e₁]] at hg
    obtain ⟨x,y,hxy,hj⟩ := directions _ _ _ ht (ht.trans_le hst) hg
    exact ⟨y,x,hxy.symm,by rw [hm,hj,spikes,spikes,add_comm]⟩

end E19.Boundary

/-!
## An exact obstruction to the scalar allocation

The numerical witness is a separable operator. It obstructs the specified
last-pair budget after substituting the PPT radius, not separability.
-/
namespace E19.Boundary.Example
open Matrix Frames Factors Pencil
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker

def U (a g : ℝ) : Mat Three := !![0,0,0; -a,0,0; 0,0,g]
def V (a b : ℝ) : Mat Three := !![a,0,0; 0,a,0; 0,0,b]
def X (a b g : ℝ) := joint (U a g) (V a b)
def T (a b g : ℝ) := slice (U a g) (V a b) 1 * (slice (U a g) (V a b) 2)ᴴ

theorem rows (a b g : ℝ) : U a g 0 = 0 ∧ PerpRows (V a b) := by
  constructor
  · funext i
    fin_cases i <;> rfl
  · intro i hi
    fin_cases i
    · exact (hi rfl).elim
    · simp [V, dotProduct, Fin.sum_univ_succ]
    · simp [V, dotProduct, Fin.sum_univ_succ]

theorem weights (a b : ℝ) : weight (V a b 0) = a^2 ∧ weight (V a b 1) = a^2 ∧
    weight (V a b 2) = b^2 := by
  simp [V, weight, Fin.sum_univ_succ, pow_two]

theorem coupling (a b g : ℝ) (h : g^2 = a^2-b^2) :
    (T a b g)ᴴ*T a b g = (a^2)^2 • atom 2 2 := by
  have he : T a b g = !![0,0,-(a:ℂ)*g; 0,0,(a:ℂ)*b; 0,0,0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [T, slice, cols_mul, U, V]
  rw [he]
  have hg : (g : ℂ)^2 = (a : ℂ)^2 - (b : ℂ)^2 := by exact_mod_cast h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, atom, Complex.real_smul]
  linear_combination (a : ℂ)^2 * hg

theorem moments (a b g : ℝ) (h : g^2 = a^2-b^2) :
    Moments (X a b g) (2*a^2+a*b) (2*a^2-a*b) := by
  unfold X
  rw [joint_cols, moments_gram]
  let W := cols (flat (U a g)) (flat (V a b))
  have he : Wᴴ*W = !![((a^2+g^2 : ℝ):ℂ), ((b*g : ℝ) : ℂ); ((b*g : ℝ) : ℂ), ((2*a^2+b^2 : ℝ) : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [W, cols, Matrix.mul_apply, flat,
      Fintype.sum_prod_type, U, V, Fin.sum_univ_succ] <;> ring
  change Moments (Wᴴ*W) (2*a^2+a*b) (2*a^2-a*b)
  rw [he, Moments]
  simp [Matrix.trace, Fin.sum_univ_two, pow_two]
  constructor
  · linarith only [h]
  · linear_combination (2*a^2 + g^2 + (a^2-b^2) + 2*b^2) * h

theorem deficit {p d c : ℝ} (hc : 0 < c) (he : c^2 = 2*p^2+p*d/2) :
    (c-p*p/c)*(c-p*d/c)-p^2 = -(p^2*d^2)/(4*c^2) := by
  field_simp
  linear_combination (4*c^2-2*p*d) * he

/-- The old product allocation misses the required squared norm by 1/2500.
The new allocation proves separability for this very same orientation. -/
theorem exact :
    let a := Real.sqrt (7/10)
    let b := Real.sqrt (2/35)
    let g := Real.sqrt (9/14)
    let Z := X a b g
    let k := (1-weight (V a b 0)*weight (V a b 1)) *
      (1-weight (V a b 0)*weight (V a b 2))
    (∃ x y : Sites → ℂ, OrthoPair x y ∧ Z = spikes x y (8/5) (6/5)) ∧
      radius Z = 1 ∧ Separable ((1 : Joint Three Three)+Z) ∧
      k = 49/100-1/2500 ∧
      (T a b g)ᴴ * T a b g = (49/100 : ℝ) • atom 2 2 ∧
      ¬ (T a b g)ᴴ * T a b g ≤ k • (1 : Mat Three) := by
  let a := Real.sqrt (7/10)
  let b := Real.sqrt (2/35)
  let g := Real.sqrt (9/14)
  have ha : a^2 = 7/10 := Real.sq_sqrt (by norm_num)
  have hb : b^2 = 2/35 := Real.sq_sqrt (by norm_num)
  have hg : g^2 = a^2-b^2 := by
    rw [ha,hb]
    unfold g
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hab : a*b = 1/5 := by
    apply (sq_eq_sq₀ (by unfold a b; positivity) (by norm_num : (0:ℝ) ≤ 1/5)).mp
    rw [mul_pow,ha,hb]
    norm_num
  have hm := moments a b g hg
  rw [ha,hab,show (2*(7/10)+1/5 : ℝ) = 8/5 by norm_num,
    show (2*(7/10)-1/5 : ℝ) = 6/5 by norm_num] at hm
  have hr : radius (X a b g) = 1 := by
    unfold radius
    rw [hm.2, show (8/5 : ℝ)^2 + (6/5)^2 = 2^2 by norm_num,
      Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have hsep : Separable ((1 : Joint Three Three) + X a b g) := by
    have hz := perpendicular_rows (rows a b g).1 (rows a b g).2
    change Separable (radius (X a b g) • _ + X a b g) at hz
    rwa [hr, one_smul] at hz
  have hT := coupling a b g hg
  rw [ha, show ((7 : ℝ)/10)^2 = 49/100 by norm_num] at hT
  refine ⟨recover (by norm_num) (by norm_num) hm, hr, hsep, ?_, hT, ?_⟩
  · rw [(weights a b).1, (weights a b).2.1, (weights a b).2.2, ha, hb]
    norm_num
  · intro hle
    rw [hT,(weights a b).1, (weights a b).2.1, (weights a b).2.2, ha, hb] at hle
    have hz := Spectral.diag_le hle 2
    norm_num [atom, Complex.real_smul] at hz

end E19.Boundary.Example

/-!
## A singular leading eigenvector

In the adapted basis the last two slices have Gram sum at most the
full two-column Gram matrix. Hence the norm of their product is at most
half of the larger eigenvalue. If the first column is already a leading
eigenvector, the two identity costs together fit within the square of the
smaller eigenvalue divided by four. No restriction on the other vector
or the angle of its lower rows is necessary.
-/
namespace E19.Boundary
open Matrix Frames Factors Spectral Pencil
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker

variable {A B : Mat Three} {a s t c : ℝ}

theorem small_product (h : Arranged A B a) (hm : Moments (joint A B) s t)
    (hst : t ≤ s) (hc : 0 < c) (he : 4*c^2 = s^2+t^2)
    (hl : 4*a^2*(weight (flat B)-a^2) ≤ t^2) :
    Separable (c • (1 : Joint Three Three) + joint A B) := by
  have hb := exact_budget h hc (he.trans hm.2.symm)
  let F := cols (flat A) (flat B)
  let M := (slice A B 1)ᴴ * slice A B 1 + (slice A B 2)ᴴ * slice A B 2
  have hf : Moments (Fᴴ*F) s t := (moments_gram _ _ _).mp (by
    unfold F
    rw [← joint_cols]
    exact hm)
  have hmax := from_moments (Matrix.posSemidef_conjTranspose_mul_self F).isHermitian hst hf.1 hf.2
  have hg : Fᴴ*F = M + (slice A B 0)ᴴ * slice A B 0 := gram_rows A B
  have hle : M ≤ s • 1 := by
    rw [hg] at hmax
    exact (le_add_of_nonneg_right
      (Matrix.posSemidef_conjTranspose_mul_self (slice A B 0)).nonneg).trans hmax
  have hw : weight (flat B) = weight (B 1)+weight (B 2)+a^2 := by
    rw [← last_weight (flat A) (flat B)]
    change ((Fᴴ*F) 1 1).re = _
    rw [hg, Matrix.add_apply, Complex.add_re, hb.sum]
    simp [slice, h.zero, h.first, initial_gram, pow_two]
  rw [hw, add_sub_cancel_right] at hl
  apply standard h hc
  unfold finalBlock
  apply contraction_nonneg _ _ hb.available hb.swap.available
  apply (cross hle).trans
  apply smul_le_smul_of_nonneg_right _ Matrix.PosSemidef.one.nonneg
  have h₁ : (s/2)^2 ≤ c^2-a^2*(weight (B 1)+weight (B 2)) := by
    linarith only [he,hl]
  apply h₁.trans
  have h₂ : 0 ≤ (a^2*weight (B 1)/c)*(a^2*weight (B 2)/c) := by
    have := weight_nonneg (B 1)
    have := weight_nonneg (B 2)
    positivity
  rw [show (c-a^2*weight (B 1)/c)*(c-a^2*weight (B 2)/c) =
      c^2-a^2*(weight (B 1)+weight (B 2)) +
        (a^2*weight (B 1)/c)*(a^2*weight (B 2)/c) by field_simp; ring]
  exact le_add_of_nonneg_right h₂

theorem local_weight {U V : Mat Three} (hu : U ∈ unitaryGroup Three ℂ)
    (hv : V ∈ unitaryGroup Three ℂ) (B : Mat Three) :
    weight (flat (U*B*V)) = weight (flat B) := by
  apply Complex.ofReal_injective
  rw [← dot_weight, ← dot_weight, flat_action, dot_unitary (local_unitary hu hv)]

theorem row_product (ha : A 0 = 0) (hm : Moments (joint A B) s t)
    (hst : t ≤ s) (hc : 0 < c) (he : 4*c^2 = s^2+t^2)
    (hl : 4*weight (B 0)*(weight (flat B)-weight (B 0)) ≤ t^2) :
    Separable (c • (1 : Joint Three Three) + joint A B) := by
  obtain ⟨U,V,a,hu,hv,h,hw,_⟩ := prepare ha B
  apply undo hu hv
  rw [← joint_action]
  apply small_product h _ hst hc he
  · rw [local_weight hu hv, ← hw]
    exact hl
  · rw [joint_action]
    exact hm.conjugate (local_unitary hu hv)

theorem singular_column (ha : A.det = 0) (hm : Moments (joint A B) s t)
    (hst : t ≤ s) (hc : 0 < c) (he : 4*c^2 = s^2+t^2)
    (hw : weight (flat B) = t) :
    Separable (c • (1 : Joint Three Three) + joint A B) := by
  obtain ⟨x,hx,hz⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr ha
  obtain ⟨U,hu,hx⟩ := null_frame A x 0 hx hz
  have hv : (1 : Mat Three) ∈ unitaryGroup Three ℂ := one_mem _
  apply undo hu hv
  rw [← joint_action]
  refine row_product (by simpa using hx) ?_ hst hc he ?_
  · rw [joint_action]
    exact hm.conjugate (local_unitary hu hv)
  · rw [local_weight hu hv,hw]
    nlinarith only [sq_nonneg (t-2*weight ((U*B*1) 0))]

end E19.Boundary

namespace E19.Boundary
open Matrix Frames Factors Pencil
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker
variable {x y : Sites → ℂ} {s t : ℝ}

theorem leading_at_radius (h : OrthoPair x y) (ht : 0 ≤ t) (hst : t ≤ s)
    (hx : (shape x).det = 0) :
    Separable ((Real.sqrt (s^2+t^2)/2) • (1 : Joint Three Three) + spikes x y s t) := by
  have hs := ht.trans hst
  by_cases hz : s = 0
  · have ht' := le_antisymm (hst.trans_eq hz) ht
    simp only [hz, ht', spikes_zero, zero_pow (by decide : 2 ≠ 0), add_zero,
      Real.sqrt_zero, zero_div, zero_smul]
    exact Separable.zero
  have hs' := lt_of_le_of_ne hs (Ne.symm hz)
  rw [← weighted_columns hs ht]
  refine singular_column ?_ ?_ hst (by positivity) ?_ ?_
  · rw [show shape (Real.sqrt s • x) = (Real.sqrt s : ℂ) • shape x by
      ext i j; simp [shape, Complex.real_smul], det_smul, hx, mul_zero]
  · rw [weighted_columns hs ht]
    exact h.moments s t
  · rw [div_pow, Real.sq_sqrt (by positivity)]
    ring
  · rw [flat_shape]
    apply Complex.ofReal_injective
    rw [← dot_weight, star_smul, star_trivial, smul_dotProduct, dotProduct_smul,
      h.right, smul_smul, ← pow_two, Real.sq_sqrt ht, Complex.real_smul, mul_one]

theorem leading_identity (h : OrthoPair x y) (ht : 0 ≤ t) (hst : t ≤ s)
    (hx : (shape x).det = 0) (hd : s^2+t^2 ≤ 4) :
    Separable ((1 : Joint Three Three) + spikes x y s t) := by
  have hc : Real.sqrt (s^2+t^2) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  have hr : 0 ≤ 1 - Real.sqrt (s^2+t^2)/2 := by linarith
  have hz := (separable_one (m := Three) (n := Three)).scale hr
  have ha := hz.add (leading_at_radius h ht hst hx)
  rwa [← add_assoc, ← add_smul, sub_add_cancel, one_smul] at ha

/-- This is ordinary separability. A joint unitary can change the
Schmidt rank of the leading vector. -/
theorem singular_leader (h : OrthoPair x y) (ht : 0 ≤ t) (hst : t ≤ s)
    (hx : (shape x).det = 0) (hd : s^2+t^2 ≤ 4) :
    Separable (state x y s t) := by
  have hs := ht.trans hst
  exact (leading_identity h ht hst hx hd).scale (by positivity)

end E19.Boundary
