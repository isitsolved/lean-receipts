import E19.Factors
import E19.Projections
import E19.Contraction
import Mathlib.Tactic.Module
import E19.Decomposition

/-!
# Directional estimate at the absolute PPT radius

A trace-one positive matrix P selects a Bob direction, or a mixture of
directions. Apply polarization to N = Bᴴ P B and M - N, retaining the
bottom-right entry in the Hermitian square. This yields a matrix order
bound, so no norm supremum or choice of maximizing vector is needed.
-/
noncomputable section
namespace E19.Boundary
open Matrix Frames Factors Spectral
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker
variable {n : Type} [Fintype n] [DecidableEq n]

theorem trace_product {A B : Mat n} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    0 ≤ (A*B).trace.re := by
  let Z := CFC.sqrt B
  have hh : Zᴴ = Z := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq
  have hz : Z*Z = B := CFC.sqrt_mul_sqrt_self B hb.nonneg
  have h := (ha.mul_mul_conjTranspose_same Z).trace_nonneg
  rw [hh, trace_mul_cycle, hz, trace_mul_comm] at h
  exact (Complex.le_def.mp h).1

theorem by_density {X Y : Mat n} (hx : X.IsHermitian) (hy : Y.IsHermitian)
    (h : ∀ P : Mat n, P.PosSemidef → P.trace = 1 → (P*X).trace.re ≤ (P*Y).trace.re) :
    X ≤ Y := by
  have hm := hy.sub hx
  obtain ⟨V,hv,he⟩ := diagonalize hm
  let D := diagonal fun i => (hm.eigenvalues i : ℂ)
  have hd : D.PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    apply Complex.zero_le_real.mpr
    let P := V * atom i i * Vᴴ
    have hp : P.PosSemidef := (atom_pos _).mul_mul_conjTranspose_same _
    have htr : P.trace = 1 := by
      unfold P
      rw [trace_mul_cycle, left hv, Matrix.one_mul, atom, trace_single_eq_same]
    have hn : 0 ≤ (P * (Y-X)).trace.re := by
      rw [Matrix.mul_sub, trace_sub, Complex.sub_re]
      exact sub_nonneg.mpr (h P hp htr)
    unfold P at hn
    rw [Matrix.mul_assoc (V * _), trace_mul_comm, ← Matrix.mul_assoc, he, trace_mul_comm,
      atom, trace_single_mul, diagonal_apply_eq, one_smul, Complex.ofReal_re] at hn
    exact hn
  have hs := hd.mul_mul_conjTranspose_same V
  unfold D at hs
  rw [← he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, right hv, Matrix.one_mul, Matrix.mul_assoc,
    right hv, Matrix.mul_one] at hs
  exact sub_nonneg.mp hs.nonneg

private theorem spread (M N : Mat Two) (hm : M.IsHermitian) (hn : N.IsHermitian) :
    4 * ((M-N)*N).trace.re ≤ (M*M).trace.re - ((M 1 1).re - 2*(N 1 1).re)^2 := by
  have h := Gram.entry ((M-N)-N) 1 1
  rw [(hm.sub hn |>.sub hn).eq, Matrix.sub_apply, Matrix.sub_apply,
    Complex.sub_re, Complex.sub_re] at h
  have hp := Gram.polarization (M-N) N
  rw [sub_add_cancel] at hp
  linarith only [h,hp]

private theorem coupling (A B : Matrix n Two ℂ) (P : Mat n)
    (hp : P.PosSemidef) (ht : P.trace = 1) :
    (P*((A*Bᴴ)ᴴ*(A*Bᴴ))).trace.re ≤
      (((Aᴴ*A+Bᴴ*B)-(Bᴴ*P*B))*(Bᴴ*P*B)).trace.re := by
  have hle : P ≤ 1 := by simpa [ht] using trace_bound hp
  have h₁ := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hle)).conjTranspose_mul_mul_same B
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one] at h₁
  have h₂ := hp.conjTranspose_mul_mul_same B
  have hn := trace_product h₁ h₂
  have he : trace (P * ((A*Bᴴ)ᴴ * (A*Bᴴ))) = trace ((Aᴴ*A)*(Bᴴ*P*B)) := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm P]
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm B]
    simp only [Matrix.mul_assoc]
  rw [he, add_sub_assoc, Matrix.add_mul, trace_add, Complex.add_re]
  exact le_add_of_nonneg_right hn

omit [DecidableEq n] in
theorem column_cost (B : Matrix n Two ℂ) (P : Mat n) :
    trace (P * (B * atom (1 : Two) 1 * Bᴴ)) = (Bᴴ*P*B) 1 1 := by
  rw [← Matrix.mul_assoc, trace_mul_cycle]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc P, ← Matrix.mul_assoc Bᴴ, trace_mul_comm, atom, trace_single_mul,
    one_smul]

theorem directional (A B : Matrix n Two ℂ) {p c L : ℝ}
    (hl : ((Aᴴ*A+Bᴴ*B) 1 1).re = L)
    (he : 4*c^2 = p^2+2*p*L+((Aᴴ*A+Bᴴ*B)*(Aᴴ*A+Bᴴ*B)).trace.re) :
    (A*Bᴴ)ᴴ*(A*Bᴴ) ≤ (c^2-p*L) • 1 + p • (B * atom (1 : Two) 1 * Bᴴ) := by
  apply by_density (Matrix.posSemidef_conjTranspose_mul_self _).isHermitian
  · unfold Matrix.IsHermitian
    simp [Matrix.mul_assoc]
  intro P hp ht
  have hm := (Matrix.posSemidef_conjTranspose_mul_self A).add
    (Matrix.posSemidef_conjTranspose_mul_self B)
  have hn := hp.conjTranspose_mul_mul_same B
  have h := spread _ _ hm.isHermitian hn.isHermitian
  rw [hl] at h
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, trace_add,
    trace_smul, trace_smul, ht, column_cost]
  simp only [Complex.add_re, Complex.real_smul, mul_one, Complex.ofReal_re,
    Complex.re_ofReal_mul]
  linarith only [h, coupling A B P hp ht, he, sq_nonneg (p-L+2*((Bᴴ*P*B) 1 1).re)]

end E19.Boundary

/-!
## Two-block contractions with a common positive matrix

Conjugating the contraction lemma by a local square root permits a
shared positive matrix in both diagonal blocks.
-/
namespace E19.Boundary
open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker
variable {n : Type} [Fintype n] [DecidableEq n]

variable {m : Type} [Fintype m] [DecidableEq m]

theorem contraction_nonneg (i j : m) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {T : Mat n} (h : Tᴴ*T ≤ (a*b) • 1) :
    Separable (block i j (a • 1) T (b • 1)) := by
  by_cases hp : 0 < a*b
  · exact Phase.contraction i j (pos_of_mul_pos_left hp hb) (pos_of_mul_pos_right hp ha) h
  have he := le_antisymm (le_of_not_gt hp) (mul_nonneg ha hb)
  rw [he, zero_smul] at h
  have hz : T = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp
    (le_antisymm h (Matrix.posSemidef_conjTranspose_mul_self T).nonneg)
  subst T
  simpa [block] using
    (separable_product (atom_pos i) ((Matrix.PosSemidef.one (n := n) (R := ℂ)).smul ha)).add
      (separable_product (atom_pos j) ((Matrix.PosSemidef.one (n := n) (R := ℂ)).smul hb))

omit [DecidableEq n] in
theorem congr_order {X Y : Mat n} (h : X ≤ Y) (R : Mat n) :
    Rᴴ*X*R ≤ Rᴴ*Y*R := by
  have hs := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)).conjTranspose_mul_mul_same R
  rw [Matrix.mul_sub, Matrix.sub_mul] at hs
  exact sub_nonneg.mp hs.nonneg

omit [DecidableEq n] in
theorem congr_order' {X Y : Mat n} (h : X ≤ Y) (R : Mat n) :
    R*X*Rᴴ ≤ R*Y*Rᴴ := by
  have hs := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)).mul_mul_conjTranspose_same R
  rw [Matrix.mul_sub, Matrix.sub_mul] at hs
  exact sub_nonneg.mp hs.nonneg

private theorem root_inv {H : Mat n} {d : ℝ} (hd : 0 < d) (hh : d • (1 : Mat n) ≤ H) :
    ∃ Z R : Mat n, Zᴴ = Z ∧ Rᴴ = R ∧ Z*Z = H ∧ Z*R = 1 ∧ R*Z = 1 := by
  have hp : H.PosDef := by
    have h := ((Matrix.PosDef.one (n := n) (R := ℂ)).smul hd).add_posSemidef
      (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hh))
    rwa [add_sub_cancel] at h
  let Z := CFC.sqrt H
  have he : Z*Z = H := CFC.sqrt_mul_sqrt_self H hp.posSemidef.nonneg
  have hz : Zᴴ = Z := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).isHermitian.eq
  have hu : IsUnit Z.det := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_mul_self_iff.mp (he.symm ▸ hp.isUnit))
  exact ⟨Z,Z⁻¹,hz,by rw [Matrix.conjTranspose_nonsing_inv,hz],he,
    Matrix.mul_nonsing_inv _ hu,Matrix.nonsing_inv_mul _ hu⟩

private theorem filtered_estimate {H T R : Mat n} {d a : ℝ} (hd : 0 < d)
    (hh : d • (1 : Mat n) ≤ H) (ht : Tᴴ*T ≤ a • H)
    (hr : Rᴴ*H*R = 1) : (R*T*R)ᴴ * (R*T*R) ≤ (a/d) • 1 := by
  have h₁ := congr_order hh R
  rw [hr, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] at h₁
  have h₂ := congr_order h₁ T
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] at h₂
  have h₃ := congr_order (h₂.trans ht) R
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hr] at h₃
  have he : d • ((R*T*R)ᴴ * (R*T*R)) ≤ a • (1 : Mat n) := by
    simpa only [conjTranspose_mul, Matrix.mul_assoc] using h₃
  have h := smul_le_smul_of_nonneg_left he (inv_nonneg.mpr hd.le)
  rwa [inv_smul_smul₀ hd.ne', smul_smul, inv_mul_eq_div] at h

theorem filtered {m : Type} [Fintype m] [DecidableEq m] (i j : m)
    {H T : Mat n} {d a : ℝ} (hd : 0 < d) (ha : 0 ≤ a)
    (hh : d • (1 : Mat n) ≤ H) (ht : Tᴴ*T ≤ a • H) :
    Separable (block i j ((a/d) • H) T H) := by
  obtain ⟨Z,R,hz,hr,he,hzr,hrz⟩ := root_inv hd hh
  have hinv : Rᴴ*H*R = 1 := by
    rw [hr, ← he, ← Matrix.mul_assoc, hrz, Matrix.one_mul, hzr]
  have hs := contraction_nonneg (T := R*T*R) (0 : Two) 1 (div_nonneg ha hd.le) (zero_le_one' ℝ)
    (by rw [mul_one]; exact filtered_estimate hd hh ht hinv)
  have hm := block_map i j Z hs
  rw [hz, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, he, one_smul,
    Matrix.mul_one, he, ← Matrix.mul_assoc Z, ← Matrix.mul_assoc Z, hzr,
    Matrix.one_mul, Matrix.mul_assoc T, hrz, Matrix.mul_one] at hm
  exact hm

end E19.Boundary

/-!
## Identity budget at the Hilbert–Schmidt radius

This section treats a particular orientation. Its hypotheses concern
the actual two lower slices, not arbitrary input spectral data.
-/
namespace E19.Boundary
open Matrix Frames Factors Spectral
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker
variable {n : Type} [Fintype n]

structure Budget (A B : Matrix n Two ℂ) (p b d c : ℝ) : Prop where
  hp : 0 ≤ p
  hc : 0 < c
  ha : ((Aᴴ*A) 1 1).re = b
  hb : ((Bᴴ*B) 1 1).re = d
  square : 4*c^2 = p^2+2*p*(b+d) + ((Aᴴ*A+Bᴴ*B)*(Aᴴ*A+Bᴴ*B)).trace.re

namespace Budget
variable {A B : Matrix n Two ℂ} {p b d c : ℝ}

theorem swap (h : Budget A B p b d c) : Budget B A p d b c := by
  refine ⟨h.hp,h.hc,h.hb,h.ha,?_⟩
  rw [add_comm d b, add_comm (Bᴴ*B), h.square]

theorem left_nonneg (h : Budget A B p b d c) : 0 ≤ b :=
  h.ha ▸ (Complex.le_def.mp ((Matrix.posSemidef_conjTranspose_mul_self A).diag_nonneg
    (i := 1))).1

theorem right_nonneg (h : Budget A B p b d c) : 0 ≤ d := h.swap.left_nonneg

theorem sum (h : Budget A B p b d c) : ((Aᴴ*A+Bᴴ*B) 1 1).re = b+d := by
  rw [Matrix.add_apply, Complex.add_re, h.ha,h.hb]

theorem bound (h : Budget A B p b d c) : p*(b+d) ≤ c^2 := by
  have he := Gram.entry (Aᴴ*A+Bᴴ*B) 1 1
  have hh := ((Matrix.posSemidef_conjTranspose_mul_self A).add
    (Matrix.posSemidef_conjTranspose_mul_self B)).isHermitian
  rw [hh.eq,h.sum] at he
  linarith only [he,h.square,sq_nonneg (p-(b+d))]

theorem available (h : Budget A B p b d c) : 0 ≤ c-p*b/c := by
  apply sub_nonneg.mpr
  rw [div_le_iff₀ h.hc]
  linarith only [h.bound, mul_nonneg h.hp h.right_nonneg]

theorem smaller (h : Budget A B p b d c) (hle : d ≤ b) : 0 < c-p*d/c := by
  apply sub_pos.mpr
  rw [div_lt_iff₀ h.hc]
  linarith only [h.bound, mul_le_mul_of_nonneg_left hle h.hp, sq_pos_of_pos h.hc]

variable [DecidableEq n]

theorem large (h : Budget A B p b d c) (hpc : c ≤ p) :
    (A*Bᴴ)ᴴ * (A*Bᴴ) ≤ ((c-p*b/c)*(c-p*d/c)) • 1 := by
  have hf := Gram.frobenius A B 1
  rw [h.ha,h.hb] at hf
  have hc := h.hc
  apply (trace_bound (Matrix.posSemidef_conjTranspose_mul_self _)).trans
  apply smul_le_smul_of_nonneg_right _ Matrix.PosSemidef.one.nonneg
  have h₁ : 0 ≤ (p^2-c^2)*b*d :=
    mul_nonneg (mul_nonneg (by nlinarith) h.left_nonneg) h.right_nonneg
  have h₂ : 4*((A*Bᴴ)ᴴ*(A*Bᴴ)).trace.re ≤
      4*c^2 - 4*p*(b+d) + 4*b*d := by
    linarith only [h.square, hf, sq_nonneg (p-(b+d))]
  field_simp
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ (sq_nonneg c)]

theorem refined (h : Budget A B p b d c) :
    (A*Bᴴ)ᴴ * (A*Bᴴ) ≤ (c^2-p*(b+d)) • 1 + p • outer (B.col 1) (B.col 1) := by
  have ht := directional A B h.sum h.square
  rw [map_atom, basisVec, mulVec_single_one] at ht
  exact ht

theorem one_charge (h : Budget A B p b d c) :
    (A*Bᴴ)ᴴ * (A*Bᴴ) ≤ ((c-p*b/c)*c) • 1 := by
  have ht := trace_bound (outer_pos (B.col 1))
  have hd : (outer (B.col 1) (B.col 1)).trace.re = d := by
    rw [outer_trace]
    simpa only [Matrix.mul_apply, conjTranspose_apply, dotProduct, col_apply,
      Pi.star_apply] using h.hb
  rw [hd] at ht
  apply h.refined.trans
  apply (add_le_add_right (smul_le_smul_of_nonneg_left ht h.hp) _).trans
  rw [smul_smul, ← add_smul, sub_mul, div_mul_cancel₀ _ h.hc.ne']
  exact le_of_eq (by congr 1; ring)

end Budget
end E19.Boundary

/-!
## Reserving identity in one Bob direction

The two remaining diagonal matrices differ only in their first entry.
We filter using the one with the smaller deduction. This proves
separability by the square contraction result, even at a zero remaining
coefficient in the other block.
-/
namespace E19.Boundary
open Matrix Frames Factors Spectral
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker
variable {n : Type} [Fintype n] [DecidableEq n]

def rest (p b c : ℝ) : Mat Three := c • 1 - (p*b/c) • atom 0 0

theorem rest_psd : ((1 : Mat Three) - atom 0 0).PosSemidef := by
  rw [Pair.one_three]
  convert (atom_pos (1 : Three)).add (atom_pos 2) using 1
  abel

theorem rest_expand (p b c : ℝ) :
    rest p b c = (c-p*b/c) • 1 + (p*b/c) • ((1 : Mat Three) - atom 0 0) := by
  unfold rest
  rw [sub_smul, smul_sub]
  abel

theorem rest_lower {p b c : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ b) (hc : 0 < c) :
    (c-p*b/c) • (1 : Mat Three) ≤ rest p b c := by
  rw [rest_expand]
  exact le_add_of_nonneg_right (rest_psd.smul (show 0 ≤ p*b/c by positivity)).nonneg

omit [Fintype n] [DecidableEq n] in
theorem block_top {m : Type} [DecidableEq m] [Finite m] (i j : m) {A A' B D : Mat n}
    (hs : Separable (block i j A B D)) (h : A ≤ A') :
    Separable (block i j A' B D) := by
  have he := (separable_product (atom_pos i)
    (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h))).add hs
  convert he using 1
  simp only [block, ← add_assoc, ← kronecker_add, sub_add_cancel]

theorem perp_upper {v : Three → ℂ} (hv : v 0 = 0) :
    outer v v ≤ weight v • ((1 : Mat Three) - atom 0 0) := by
  let P := (1 : Mat Three) - atom 0 0
  have he : P * P = P := by
    simp [P, Matrix.mul_sub, Matrix.sub_mul, atom, Matrix.single_mul_single_same]
  have hp : P *ᵥ v = v := by
    simp [P, sub_mulVec, atom, Matrix.single_mulVec, hv]
  have hb := congr_order' (trace_bound (outer_pos v)) P
  have ha : Pᴴ = P := rest_psd.isHermitian.eq
  rw [map_outer, hp, outer_trace, dot_weight, Complex.ofReal_re, Matrix.mul_smul,
    Matrix.mul_one, Matrix.smul_mul, ha, he] at hb
  exact hb

namespace Budget
variable {A B : Matrix Three Two ℂ} {p b d c : ℝ}

theorem compare (h : Budget A B p b d c) (hle : d ≤ b) :
    ((c-p*b/c)/(c-p*d/c)) • rest p d c ≤ rest p b c := by
  have hp := h.hp
  have hc := h.hc
  have hd := h.right_nonneg
  have ht := h.smaller hle
  have hs : p*d/c ≤ p*b/c :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle hp) hc.le
  have hu : (c-p*b/c)/(c-p*d/c) ≤ 1 := by
    rw [div_le_iff₀ ht, one_mul]
    linarith only [hs]
  rw [rest_expand, rest_expand, smul_add, smul_smul, div_mul_cancel₀ _ ht.ne',
    smul_smul]
  apply add_le_add le_rfl
  apply smul_le_smul_of_nonneg_right _ rest_psd.nonneg
  exact (mul_le_of_le_one_left (by positivity) hu).trans hs

theorem cost (h : Budget A B p b d c) (hz : B 0 1 = 0) :
    (A*Bᴴ)ᴴ*(A*Bᴴ) ≤ (c-p*b/c) • rest p d c := by
  have hp := h.hp
  have hc := h.hc
  have hb := h.left_nonneg
  have hd := h.right_nonneg
  have hw : weight (B.col 1) = d := by
    rw [← Complex.ofReal_re (weight _), ← dot_weight]
    simpa only [Matrix.mul_apply, dotProduct, Matrix.col_apply, Pi.star_apply,
      conjTranspose_apply] using h.hb
  have he := perp_upper (v := B.col 1) hz
  rw [hw] at he
  apply h.refined.trans
  apply (add_le_add_right (smul_le_smul_of_nonneg_left he hp) _).trans
  have eq : (c-p*b/c) • rest p d c =
      (c^2-p*(b+d)) • (1 : Mat Three) + p • d • (1-atom 0 0) +
        ((p*b/c)*(p*d/c)) • atom 0 0 := by
    unfold rest
    rw [smul_sub, smul_smul, sub_mul, div_mul_cancel₀ _ hc.ne',
      smul_smul, sub_mul, mul_div_cancel₀ _ hc.ne']
    module
  rw [eq]
  exact le_add_of_nonneg_right ((atom_pos _).smul (show 0 ≤ (p*b/c)*(p*d/c) by positivity)).nonneg

theorem charged_sorted (h : Budget A B p b d c) (hle : d ≤ b) (hz : B 0 1 = 0)
    (i j : Three) :
    Separable (block i j (rest p b c) (A*Bᴴ) (rest p d c)) :=
  block_top i j (filtered i j (h.smaller hle) h.available
    (rest_lower h.hp h.right_nonneg h.hc) (h.cost hz)) (h.compare hle)

end Budget
omit [Fintype n] [DecidableEq n] in
theorem reverse {m : Type} [DecidableEq m] (i j : m) (A B D : Mat n) :
    block j i D Bᴴ A = block i j A B D := by
  simp only [block, conjTranspose_conjTranspose]
  abel

namespace Budget
variable {A B : Matrix Three Two ℂ} {p b d c : ℝ}

theorem charged (h : Budget A B p b d c) (ha : A 0 1 = 0) (hb : B 0 1 = 0) :
    Separable (block (1 : Three) 2 (rest p b c) (A*Bᴴ) (rest p d c)) := by
  rcases le_total d b with hle|hle
  · exact h.charged_sorted hle hb 1 2
  · rw [← reverse, conjTranspose_mul, conjTranspose_conjTranspose]
    exact h.swap.charged_sorted hle ha 2 1

theorem single_charge (h : Budget A B p b d c) (i j : Three) :
    Separable (block i j (rest p b c) (A*Bᴴ) (c • 1)) :=
  block_top i j (contraction_nonneg i j h.available h.hc.le h.one_charge)
    (rest_lower h.hp h.left_nonneg h.hc)

end Budget
end E19.Boundary

/-!
## Two first-level pairs with a charge on just one coordinate

When the upper block is at least p on the first coordinate and either
has constant diagonal or the lower vector is perpendicular to the first
coordinate, the entire cost on Bob's side can be paid on that coordinate.
-/
namespace E19.Boundary
open Matrix Frames Factors Spectral
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker
variable {n : Type} [Fintype n] [DecidableEq n]

private theorem small {a q c : ℝ} (hq : 0 < q) (hc : 0 < c) (ha : a^2 ≤ q)
    (v : Two → ℂ) (hv : v 0 = 0 ∨ q = c) :
    Separable (block (0 : Two) 1 (Pair.top q c) (outer (Pair.first a) v)
      ((a^2 * weight v / c) • atom 0 0 + outer v v)) := by
  apply Pair.ppt_pair
  · have hu : 0 ≤ 1-a^2/q := sub_nonneg.mpr ((div_le_one hq).mpr ha)
    have hw := weight_nonneg v
    have ht := Pair.schur hq hc (Pair.first a) v _
      ((((atom_pos 0).smul (show 0 ≤ a^2*weight v/c by positivity))).add
        ((outer_pos v).smul hu))
    rw [Pair.cost_first, add_left_comm, ← add_smul, add_sub_cancel, one_smul] at ht
    exact ht
  · have he : Pair.cost q c v = weight v/c := by
      rcases hv with h|rfl
      · simp [Pair.cost, weight, Fin.sum_univ_two, h]
      · simp [Pair.cost, weight, Fin.sum_univ_two, add_div]
    have ht := Pair.schur hq hc v (Pair.first a) _ (outer_pos v)
    rw [Pair.outer_first, he, smul_smul, div_mul_eq_mul_div, mul_comm (weight v)] at ht
    rw [outer_adj]
    exact ht

def initial (i : Three) (a q c : ℝ) (v : Three → ℂ) :=
  block (0 : Three) i (q • atom 0 0 + c • atom i i) (outer (a • basisVec 0) v)
    ((a^2 * weight v / c) • atom 0 0 + outer v v)

theorem charged_first (i : Three) (hi : i ≠ 0) {a q c : ℝ} (hq : 0 < q)
    (hc : 0 < c) (ha : a^2 ≤ q) (v : Three → ℂ) (hs : ∀ j, j ≠ 0 → j ≠ i → v j = 0)
    (hv : v 0 = 0 ∨ q = c) : Separable (initial i a q c v) := by
  obtain ⟨y,hy,hw⟩ := Pair.supported i hi v hs
  have he : y 0 = v 0 := by
    rw [← hy, incl_mul]
    simp [basisVec, Ne.symm hi]
  have h := block_map 0 i (incl 0 i) (small hq hc ha y (by rwa [he]))
  simpa only [initial, Pair.top, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, map_atom, incl_zero, incl_one, outer_basis, map_outer, Pair.first,
    mulVec_smul, hy, hw] using h

theorem parallel (i : Three) (a : ℝ) (v : Three → ℂ) (hv : ∀ k, k ≠ 0 → v k = 0) :
    Separable (block (0 : Three) i (a^2 • atom 0 0) (outer (a • basisVec 0) v)
      (outer v v)) := by
  have he : v = (v 0) • basisVec 0 := by
    funext k
    by_cases h : k = 0
    · subst k
      simp [basisVec]
    · simp [basisVec, h, hv k h]
  let z := v 0
  let w : Two → ℂ := ![a, z]
  have hs := separable_product (outer_pos w) (atom_pos (0 : Three))
  have scale (b d : ℂ) : outer (b • basisVec (0 : Three)) (d • basisVec 0) =
      (b * conj d) • atom 0 0 := by
    rw [← outer_basis]
    ext j k
    simp only [outer_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
    ring
  have pr (i j : Two) : part (outer w w ⊗ₖ atom (0 : Three) 0) i j =
      (w i * conj (w j)) • atom 0 0 := rfl
  have ht : outer w w ⊗ₖ atom (0 : Three) 0 =
      block (0 : Two) 1 (a^2 • atom 0 0) (outer (a • basisVec 0) v) (outer v v) := by
    rw [he, ← Complex.coe_smul a, scale, scale]
    apply part_ext
    intro j k
    rw [pr]
    fin_cases j <;> fin_cases k <;> simp [block, w, z, ← pow_two, ← Complex.ofReal_pow,
      Matrix.conjTranspose_smul, mul_comm]
  rw [ht] at hs
  simpa using block_map (0 : Three) i (1 : Mat Three) hs

end E19.Boundary
