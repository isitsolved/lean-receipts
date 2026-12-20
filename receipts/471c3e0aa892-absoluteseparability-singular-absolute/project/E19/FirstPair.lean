import E19.Blocks
import E19.Qubit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# First-level blocks

We exhibit positive Gram remainders on both sides of the two-qubit
partial-transpose test. This version divides only by positive diagonal
weights. A vanishing first row or a vanishing second row is harmless.
-/
noncomputable section
namespace E19.Pair
open Matrix Frames
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker

def top (q c : ℝ) : Mat Two := q • atom 0 0 + c • atom 1 1

private theorem pivot {q : ℝ} (hq : 0 < q) (i : Two) (z : ℂ) (y : Two → ℂ) :
    (block (0 : Two) 1 (q • atom i i) (z • outer (basisVec i) y)
      ((Complex.normSq z / q) • outer y y)).PosSemidef := by
  let w : Two × Two → ℂ := fun p =>
    if p.1 = 0 then basisVec i p.2 else (conj z / (q : ℂ)) * y p.2
  have he : block (0 : Two) 1 (q • atom i i) (z • outer (basisVec i) y)
      ((Complex.normSq z / q) • outer y y) = q • outer w w := by
    apply part_ext
    intro a b
    have hn : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    fin_cases a <;> fin_cases b <;> simp [block, ← outer_basis i i] <;>
      ext x t <;> simp [part, w, Complex.real_smul,
        Complex.normSq_eq_conj_mul_self] <;> field_simp
  rw [he]
  exact (outer_pos w).smul hq.le

def cost (q c : ℝ) (x : Two → ℂ) : ℝ :=
  Complex.normSq (x 0)/q + Complex.normSq (x 1)/c

theorem schur {q c : ℝ} (hq : 0 < q) (hc : 0 < c) (x y : Two → ℂ) (R : Mat Two)
    (hr : R.PosSemidef) :
    (block (0 : Two) 1 (top q c) (outer x y) (cost q c x • outer y y + R)).PosSemidef := by
  have hs := (pivot hq 0 (x 0) y).add (pivot hc 1 (x 1) y)
  have he : x 0 • outer (basisVec (0 : Two)) y + x 1 • outer (basisVec 1) y = outer x y := by
    ext a b
    fin_cases a <;> simp [basisVec]
  rw [block_add, he, ← add_smul] at hs
  have hv := hs.add ((atom_pos 1).kronecker hr)
  simpa only [block, top, cost, kronecker_add, add_assoc] using hv

theorem ppt_pair (A B D : Mat Two)
    (h : (block (0 : Two) 1 A B D).PosSemidef)
    (ht : (block (0 : Two) 1 A Bᴴ D).PosSemidef) :
    Separable (block (0 : Two) 1 A B D) := by
  refine Qubit.sufficient ⟨h, ?_⟩
  have he : pt (block (0 : Two) 1 A B D) = (block (0 : Two) 1 A Bᴴ D)ᵀ := by
    ext ⟨a,u⟩ ⟨b,v⟩
    fin_cases a <;> fin_cases b <;> simp [pt, block, atom]
  rw [he]
  exact ht.transpose

def first (a : ℝ) : Two → ℂ := a • basisVec 0

@[simp] theorem first_zero (a : ℝ) : first a 0 = a := by simp [first, basisVec, Complex.real_smul]
@[simp] theorem first_one (a : ℝ) : first a 1 = 0 := by simp [first, basisVec]

theorem cost_first (q c a : ℝ) : cost q c (first a) = a^2/q := by
  simp [cost, pow_two]

theorem outer_first (a : ℝ) : outer (first a) (first a) = a^2 • atom 0 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [atom, Complex.real_smul, pow_two]

private theorem perp (v : Two → ℂ) :
    ∃ R : Mat Two, R.PosSemidef ∧ weight v • (1 : Mat Two) = outer v v + R := by
  let w : Two → ℂ := ![conj (v 1), -conj (v 0)]
  refine ⟨outer w w, outer_pos _, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [w, weight, Fin.sum_univ_two, Complex.real_smul,
      Complex.normSq_eq_conj_mul_self] <;> ring

private theorem scalar {c p : ℝ} (hc : 0 < c) (hp : 0 ≤ p) :
    1+p/c-p/((c+p)/2) = (1+(p/c)^2)/(1+p/c) := by
  field_simp
  ring

private theorem original {c : ℝ} (hc : 0 < c) (a : ℝ) (v : Two → ℂ) :
    (block (0 : Two) 1 (top ((c+a^2)/2) c) (outer (first a) v)
      ((a^2/c * weight v) • 1 + outer v v)).PosSemidef := by
  let q := (c+a^2)/2
  let u := a^2/c
  obtain ⟨R, hR, he⟩ := perp v
  have hu : 0 ≤ u := by unfold u; positivity
  have hk : 0 ≤ 1+u-a^2/q := by
    unfold u q
    rw [scalar hc (sq_nonneg a)]
    positivity
  have h := schur (show 0 < q by unfold q; positivity) hc (first a) v _
    (((outer_pos v).smul hk).add (hR.smul hu))
  rw [cost_first] at h
  have hd : (u * weight v) • (1 : Mat Two) + outer v v =
      (a^2/q) • outer v v + ((1+u-a^2/q) • outer v v + u • R) := by
    rw [mul_smul, he, smul_add, sub_smul, add_smul, one_smul]
    abel
  rw [← hd] at h
  exact h

private theorem stretch (v : Two → ℂ) {l : ℝ} (hl : 0 < l) :
    ∃ R : Mat Two, R.PosSemidef ∧
      R = outer v v + ((l⁻¹-1)*Complex.normSq (v 0)) • atom 0 0 +
        ((l-1)*Complex.normSq (v 1)) • atom 1 1 := by
  let w : Two → ℂ := ![v 0, (l : ℂ)*v 1]
  refine ⟨l⁻¹ • outer w w, (outer_pos w).smul (inv_nonneg.mpr hl.le), ?_⟩
  have hn : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [w, atom, Complex.real_smul, Complex.normSq_eq_conj_mul_self] <;> field_simp <;> ring


private theorem transposed {c : ℝ} (hc : 0 < c) (a : ℝ) (v : Two → ℂ) :
    (block (0 : Two) 1 (top ((c+a^2)/2) c) (outer v (first a))
      ((a^2/c * weight v) • 1 + outer v v)).PosSemidef := by
  let q := (c+a^2)/2
  let u := a^2/c
  let l := 1+u
  let x := Complex.normSq (v 0)
  let y := Complex.normSq (v 1)
  have hx : 0 ≤ x := Complex.normSq_nonneg _
  have hu : 0 ≤ u := by unfold u; positivity
  have hl : 0 < l := by unfold l; positivity
  obtain ⟨R,hR,he⟩ := stretch v hl
  have h₀ : u * weight v = cost q c v * a^2 + (l⁻¹-1)*x + (u^2/l*x) := by
    have hq : 0 < q := by unfold q; positivity
    simp only [weight, Fin.sum_univ_two, cost]
    unfold x l u q
    field_simp
    ring
  have h₁ : u * weight v = (l-1)*y + u*x := by
    simp only [weight, Fin.sum_univ_two, x, y, l]
    ring
  have hi : (1 : Mat Two) = atom 0 0 + atom 1 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [atom]
  have h := schur (show 0 < q by unfold q; positivity) hc v (first a) _
    ((hR.add ((atom_pos 0).smul (show 0 ≤ u^2/l*x by positivity))).add
      ((atom_pos 1).smul (show 0 ≤ u*x by positivity)))
  have hd : (u * weight v) • (1 : Mat Two) + outer v v =
      cost q c v • outer (first a) (first a) +
        (R + (u^2/l*x) • atom 0 0 + (u*x) • atom 1 1) := by
    rw [hi, smul_add, outer_first, smul_smul, he]
    conv_lhs =>
      lhs
      lhs
      rw [h₀, add_smul, add_smul]
    conv_lhs =>
      lhs
      rhs
      rw [h₁, add_smul]
    unfold x y
    abel
  rw [← hd] at h
  exact h

/-- The first pair on its two-dimensional Bob support. -/
theorem first_pair {c : ℝ} (hc : 0 < c) (a : ℝ) (v : Two → ℂ) :
    Separable (block (0 : Two) 1 (top ((c+a^2)/2) c) (outer (first a) v)
      ((a^2/c * weight v) • 1 + outer v v)) := by
  apply ppt_pair _ _ _ (original hc a v)
  rw [outer_adj]
  exact transposed hc a v


theorem one_three : (1 : Mat Three) = atom 0 0 + atom 1 1 + atom 2 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [atom]

private theorem complement (i : Three) (hi : i ≠ 0) :
    ∃ P : Mat Three, P.PosSemidef ∧ incl 0 i * (incl 0 i)ᴴ + P = 1 := by
  have he : (1 : Mat Two) = atom 0 0 + atom 1 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [atom]
  have hv : incl 0 i * (incl 0 i)ᴴ = atom 0 0 + atom i i := by
    conv_lhs =>
      lhs
      rw [← Matrix.mul_one (incl 0 i), he]
    simp only [Matrix.mul_add, Matrix.add_mul, map_atom, incl_zero, incl_one, outer_basis]
  rw [hv, one_three]
  fin_cases i
  · exact False.elim (hi rfl)
  · exact ⟨atom 2 2, atom_pos _, rfl⟩
  · exact ⟨atom 1 1, atom_pos _, add_right_comm _ _ _⟩

/-- Coordinates of a vector supported on two chosen levels preserve its squared norm. -/
theorem supported (i : Three) (hi : i ≠ 0) (v : Three → ℂ)
    (hv : ∀ j, j ≠ 0 → j ≠ i → v j = 0) :
    ∃ y : Two → ℂ, incl 0 i *ᵥ y = v ∧ weight y = weight v := by
  refine ⟨![v 0, v i], ?_, ?_⟩
  · funext j
    rw [incl_mul]
    by_cases h : j = 0
    · subst j
      simp [basisVec, Ne.symm hi]
    by_cases e : j = i
    · subst j
      simp [basisVec, hi]
    simp [basisVec, h, e, hv j h e]
  · fin_cases i
    · exact False.elim (hi rfl)
    · simp [weight, Fin.sum_univ_succ, hv 2 (by decide) (by decide)]
    · simp [weight, Fin.sum_univ_succ, hv 1 (by decide) (by decide)]

/-- The qutrit block including the missing Bob direction. -/
theorem on_levels (i : Three) (hi : i ≠ 0) {c : ℝ} (hc : 0 < c)
    (a : ℝ) (v : Three → ℂ) (hv : ∀ j, j ≠ 0 → j ≠ i → v j = 0) :
    Separable (block (0 : Three) i (((c+a^2)/2) • atom 0 0 + c • atom i i)
      (outer (a • basisVec 0) v) ((a^2 * weight v / c) • 1 + outer v v)) := by
  obtain ⟨y,hy,hw⟩ := supported i hi v hv
  obtain ⟨P,hP,hV⟩ := complement i hi
  have hs := block_map 0 i (incl 0 i) (first_pair hc a y)
  simp only [top, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, map_atom,
    incl_zero, incl_one, outer_basis, map_outer, first, mulVec_smul, hy, hw, Matrix.mul_one] at hs
  have hr : 0 ≤ a^2 / c * weight v := mul_nonneg (by positivity) (weight_nonneg _)
  have ht := block_extra _ _ hs (hP.smul hr)
  rw [add_right_comm _ (outer v v), ← smul_add, hV, div_mul_eq_mul_div] at ht
  exact ht


end E19.Pair
