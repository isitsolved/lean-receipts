import E19.Orbit
import E19.Projections
import E19.Endpoints

/-!
# A sufficient condition directly on the nine ordered eigenvalues

Indices start at zero. We retain the two top increments, remove a
multiple of the complement of the bottom eigenvector, and put the
remaining middle spectrum in the interval [0, d 2 - d 7].
-/
noncomputable section
namespace E19.Ordered
open Matrix Frames Factors
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker

theorem card : Fintype.card Sites = 9 := by simp [Sites, Three]

def index : Sites ≃ Fin 9 :=
  (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card Sites))).symm.trans (finCongr card)

def values {X : Mat Sites} (h : X.IsHermitian) : Fin 9 → ℝ :=
  fun k => h.eigenvalues₀ ((finCongr card).symm k)

theorem descending {X : Mat Sites} (h : X.IsHermitian) : Antitone (values h) := by
  intro i j hij
  exact h.eigenvalues₀_antitone (show (finCongr card).symm i ≤ (finCongr card).symm j from hij)

theorem index_values {X : Mat Sites} (h : X.IsHermitian) (i : Sites) :
    values h (index i) = h.eigenvalues i := by
  simp [values, index, Matrix.IsHermitian.eigenvalues]

def diag (d : Fin 9 → ℝ) : Mat Sites := diagonal fun i => (d (index i) : ℂ)

theorem realized {X : Mat Sites} (h : X.IsHermitian) :
    ∃ U : Mat Sites, U ∈ unitaryGroup Sites ℂ ∧ X = U * diag (values h) * Uᴴ := by
  obtain ⟨V,hv,he⟩ := diagonalize h
  refine ⟨V,hv,?_⟩
  simp only [diag, index_values]
  rw [← he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, right hv, Matrix.one_mul,
    Matrix.mul_assoc, right hv, Matrix.mul_one]

def dir (i : Fin 9) : Sites → ℂ := basisVec (index.symm i)

theorem dir_unit (i : Fin 9) : star (dir i) ⬝ᵥ dir i = 1 := by simp [dir, basis_dot]

theorem dir_pair {i j : Fin 9} (h : i ≠ j) : OrthoPair (dir i) (dir j) :=
  ⟨dir_unit i, dir_unit j, by simp [dir, basis_dot, h]⟩

def middle (d : Fin 9 → ℝ) (i : Fin 9) : ℝ :=
  if i = 8 then 0 else d (max i 2) - d 7

theorem middle_bounds {d : Fin 9 → ℝ} (hd : Antitone d) (i : Fin 9) :
    0 ≤ middle d i ∧ middle d i ≤ d 2 - d 7 := by
  unfold middle
  split
  · exact ⟨le_rfl,sub_nonneg.mpr (hd (by decide))⟩
  · have hi : i ≤ 7 := by omega
    exact ⟨sub_nonneg.mpr (hd (max_le hi (by decide))),
      sub_le_sub (hd (le_max_right i 2)) le_rfl⟩

theorem interval {d : Fin 9 → ℝ} (hd : Antitone d) :
    (diag (middle d)).PosSemidef ∧ diag (middle d) ≤ (d 2 - d 7) • 1 := by
  constructor
  · exact Matrix.PosSemidef.diagonal fun i => Complex.zero_le_real.mpr (middle_bounds hd _).1
  · have he : (d 2 - d 7) • (1 : Mat Sites) =
        diagonal fun _ => ((d 2 - d 7 : ℝ) : ℂ) := by
      ext i j
      by_cases e : i = j <;> simp [e, Complex.real_smul]
    rw [he, ← sub_nonneg, diag, diagonal_sub]
    apply Matrix.PosSemidef.nonneg
    apply Matrix.PosSemidef.diagonal
    intro i
    exact sub_nonneg.mpr (Complex.le_def.mpr ⟨(middle_bounds hd _).2, rfl⟩)

theorem split (d : Fin 9 → ℝ) :
    diag d = d 8 • (1 : Mat Sites) + spikes (dir 0) (dir 1) (d 0-d 2) (d 1-d 2) +
      (d 7-d 8) • (1 - outer (dir 8) (dir 8)) + diag (middle d) := by
  have entry (k : Fin 9) (i j : Sites) : outer (dir k) (dir k) i j =
      if k = index i ∧ k = index j then 1 else 0 := by
    rw [dir, outer_basis, atom, Matrix.single_apply]
    simp [Equiv.symm_apply_eq]
  ext i j
  simp only [spikes, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, entry, diag,
    Matrix.diagonal_apply, Matrix.one_apply, Complex.real_smul]
  by_cases hij : i = j
  · subst j
    simp only [if_true, and_self]
    generalize index i = k
    by_cases h0 : k = 0
    · subst k
      simp +decide [middle]
      ring
    by_cases h1 : k = 1
    · subst k
      simp +decide [middle]
      ring
    by_cases h8 : k = 8
    · subst k
      simp +decide [middle]
    have hk : 2 ≤ k := by omega
    simp [middle, h8, Ne.symm h0, Ne.symm h1, Ne.symm h8, max_eq_left hk]
  · have hn (k : Fin 9) : ¬ (k = index i ∧ k = index j) :=
      fun h => hij (index.injective (h.1.symm.trans h.2))
    simp [hij,hn]

/-- The inequality in section 7 of Unequal.md, with zero-based indices. -/
def passes (d : Fin 9 → ℝ) : Prop :=
  threshold (d 0-d 2) (d 1-d 2) / 2 + (d 2-d 7) ≤ d 8

theorem absolute_diagonal {d : Fin 9 → ℝ} (hd : Antitone d) (hc : passes d) :
    ASep (diag d) := by
  have hm := interval hd
  rw [split d]
  exact absolute_mixture (dir_pair (by decide : (0 : Fin 9) ≠ 1)) (dir_unit 8)
    (sub_nonneg.mpr (hd (by decide))) (sub_le_sub (hd (by decide)) le_rfl)
    (sub_nonneg.mpr (hd (by decide))) (sub_nonneg.mpr (hd (by decide))) hm.1 hm.2 hc

/-- A test on the actual descending eigenvalues. No eigenbasis is an input. -/
theorem spectrum_test {ρ : Joint Three Three} (h : ρ.IsHermitian) (hc : passes (values h)) :
    ASep ρ := by
  obtain ⟨U,hu,he⟩ := realized h
  have hs := (absolute_diagonal (descending h) hc).conjugate hu
  rwa [← he] at hs

end E19.Ordered

/-!
## Comparison with interpolation between the two sharp endpoints

The new certificate strictly lowers the identity coefficient at every
interior ratio. It recovers the earlier nine-eigenvalue criterion too.
-/
namespace E19
open Matrix Frames Factors Certificate
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker

private theorem root_bounds : 4/3 < Real.sqrt 2 ∧ Real.sqrt 2 < 3/2 := by
  constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]

theorem threshold_strict {s t : ℝ} (ht : 0 < t) (hst : t < s) :
    threshold s t < s + (Real.sqrt 2-1)*t := by
  have hr := root_bounds
  have hb : 1/3 < Real.sqrt 2-1 := by linarith
  unfold threshold
  split
  · exact add_lt_add_right (mul_lt_mul_of_pos_right (improvement.2.2.trans hb) ht) _
  · rename_i h
    have hs := ht.trans hst
    have hst' : s-t < 5/4*t := by
      linarith only [h, mul_lt_mul_of_pos_right hr.1 hs]
    have he : K*(s-t) < 2*(Real.sqrt 2-1)*t := by
      linarith only [mul_lt_mul_of_pos_right improvement.1 (sub_pos.mpr hst),
        hst',mul_lt_mul_of_pos_right hb ht, ht]
    have hp : 0 < Real.sqrt 2-1 := by linarith
    apply (Real.sqrt_lt' (by positivity)).mpr
    have eq : (s+(Real.sqrt 2-1)*t)^2 - (s^2+t^2+K*(s-t)^2) =
        (2*(Real.sqrt 2-1)*t-K*(s-t))*(s-t) := by
      linear_combination t^2 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    exact sub_pos.mp (eq.symm ▸ mul_pos (sub_pos.mpr he) (sub_pos.mpr hst))

theorem threshold_equal {t : ℝ} (ht : 0 ≤ t) : threshold t t = Real.sqrt 2*t := by
  rcases ht.eq_or_lt with rfl|h
  · simp [threshold]
  unfold threshold
  rw [if_neg (by linarith only [mul_lt_mul_of_pos_right root_bounds.2 h,h])]
  have he : t^2+t^2+K*(t-t)^2 = (Real.sqrt 2*t)^2 := by
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  rw [he,Real.sqrt_sq (by positivity)]

theorem threshold_le {s t : ℝ} (ht : 0 ≤ t) (hst : t ≤ s) :
    threshold s t ≤ s+(Real.sqrt 2-1)*t := by
  rcases ht.eq_or_lt with rfl|h
  · simp [threshold,mul_nonneg (Real.sqrt_nonneg 2) hst]
  rcases hst.eq_or_lt with rfl|h'
  · rw [threshold_equal ht]
    exact le_of_eq (by ring)
  exact (threshold_strict h h').le

namespace Ordered

def interpolated (d : Fin 9 → ℝ) : Prop :=
  (d 0 - d 1)/2 + (d 1 - d 2)/Real.sqrt 2 + (d 2 - d 7) ≤ d 8

theorem improves {d : Fin 9 → ℝ} (hd : Antitone d) (hc : interpolated d) :
    passes d := by
  have ht := threshold_le (sub_nonneg.mpr (hd (by decide : (1 : Fin 9) ≤ 2)))
    (sub_le_sub (hd (by decide : (0 : Fin 9) ≤ 1)) (le_refl (d 2)))
  have he : (d 1 - d 2)/Real.sqrt 2 = (d 1-d 2)*Real.sqrt 2/2 := by
    rw [div_eq_iff (by positivity : Real.sqrt 2 ≠ 0)]
    linear_combination -((d 1-d 2)/2) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  unfold interpolated at hc
  unfold passes
  linarith only [hc, he, ht]

theorem endpoint_test {ρ : Joint Three Three} (h : ρ.IsHermitian)
    (hc : interpolated (values h)) : ASep ρ :=
  spectrum_test h (improves (descending h) hc)

end Ordered
end E19

/-!
## Exact APPT tests on the spectrum itself

The baseline eigenvalue may vanish. No positivity of a denominator is
needed in the final spectral statements.
-/
namespace E19
open Matrix Frames Factors
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker

section
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable {X Y : Joint m n}

theorem APPT.add (hx : APPT X) (hy : APPT Y) : APPT (X+Y) := by
  intro U
  rw [Matrix.mul_add, Matrix.add_mul, Test.pt_add]
  exact (hx U).add (hy U)

theorem APPT.scale (hx : APPT X) {r : ℝ} (hr : 0 ≤ r) : APPT (r • X) := by
  intro U
  rw [Matrix.mul_smul, Matrix.smul_mul, Test.pt_smul]
  exact (hx U).smul hr

theorem APPT.conjugate (hx : APPT X) {V : Joint m n} (hv : V ∈ unitaryGroup (m×n) ℂ) :
    APPT (V*X*Vᴴ) := by
  intro U
  have h := hx (U * ⟨V,hv⟩)
  change (pt ((U.val * V) * X * (U.val * V)ᴴ)).PosSemidef at h
  simpa only [conjTranspose_mul, Matrix.mul_assoc] using h

end

theorem projector_appt {P Q : Joint Three Three} (hp : OneProjection P)
    (hq : OneProjection Q) (h : P * Q = 0) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    APPT ((9+s+t)⁻¹ • ((1 : Joint Three Three) + s • P + t • Q)) ↔ s^2+t^2 ≤ 4 := by
  obtain ⟨x,y,hxy,rfl,rfl⟩ := projection_pair hp hq h
  simpa only [state, spikes, add_assoc] using appt_iff hxy hs ht

variable {s t a : ℝ} {x y : Sites → ℂ}

private theorem radius_pos (h : OrthoPair x y) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (ha : 0 < a) :
    APPT (a • (1 : Joint Three Three) + spikes x y s t) ↔ s^2+t^2 ≤ 4*a^2 := by
  have he : a⁻¹ • (a • (1 : Joint Three Three) + spikes x y s t) =
      1 + spikes x y (s/a) (t/a) := by
    rw [smul_add, inv_smul_smul₀ ha.ne']
    simp only [spikes, smul_add, smul_smul, div_eq_inv_mul]
  have hr : s^2+t^2 ≤ 4*a^2 ↔ (s/a)^2+(t/a)^2 ≤ 4 := by
    rw [div_pow,div_pow,← add_div,div_le_iff₀ (by positivity)]
  rw [hr, ← appt_iff h (by positivity) (by positivity), state, ← he]
  have hp : 0 < 9+s/a+t/a := by positivity
  refine ⟨fun hx => (hx.scale (inv_nonneg.mpr ha.le)).scale (inv_nonneg.mpr hp.le), ?_⟩
  intro hx
  have hz := (hx.scale hp.le).scale ha.le
  rwa [smul_inv_smul₀ hp.ne', smul_inv_smul₀ ha.ne'] at hz

theorem appt_affine (h : OrthoPair x y) (hs : 0 ≤ s) (ht : 0 ≤ t) (ha : 0 ≤ a) :
    APPT (a • (1 : Joint Three Three) + spikes x y s t) ↔ s^2+t^2 ≤ 4*a^2 := by
  rcases ha.eq_or_lt with rfl|ha'
  · rw [zero_smul, zero_add]
    constructor
    · intro hx
      by_cases hn : 0 < s+t
      · have hb := (radius_pos h hs ht (show 0 < (s+t)/4 by positivity)).mp
          ((necessary (absolute_one.scale (by positivity))).add hx)
        nlinarith only [hb,sq_nonneg (s-t),sq_pos_of_pos hn]
      · have hz : s = 0 := by linarith
        have ht' : t = 0 := by linarith
        simp [hz,ht']
    · intro hr
      have hz : s = 0 := by nlinarith
      have ht' : t = 0 := by nlinarith
      rw [hz, ht', spikes_zero]
      exact necessary fun U => by simp only [Matrix.mul_zero, Matrix.zero_mul]; exact Separable.zero
  exact radius_pos h hs ht ha'

namespace Ordered

variable {ρ : Mat Sites} {d : Fin 9 → ℝ}

theorem flat_diag (hd : Antitone d) (he : d 2 = d 8) :
    diag d = d 8 • (1 : Joint Three Three) + spikes (dir 0) (dir 1) (d 0-d 8) (d 1-d 8) := by
  have h7 : d 7 = d 8 := le_antisymm ((hd (by decide : (2:Fin 9) ≤ 7)).trans_eq he)
    (hd (by decide))
  have hm : middle d = 0 := by
    funext i
    exact le_antisymm ((middle_bounds hd i).2.trans_eq (by rw [he,h7,sub_self]; rfl))
      (middle_bounds hd i).1
  rw [split d,h7,sub_self,zero_smul,add_zero,hm,he]
  simp [diag]

theorem flat_appt (h : ρ.IsHermitian) (ha : 0 ≤ values h 8) (he : values h 2 = values h 8) :
    APPT ρ ↔ (values h 0-values h 8)^2+(values h 1-values h 8)^2 ≤ 4*values h 8^2 := by
  have hd := descending h
  obtain ⟨U,hu,heq⟩ := realized h
  have hi : diag (values h) = Uᴴ * ρ * U := by
    conv_rhs => rw [heq]
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,left hu,Matrix.one_mul,Matrix.mul_assoc,
      left hu,Matrix.mul_one]
  have hiff : APPT ρ ↔ APPT (diag (values h)) := by
    constructor
    · intro hx
      have hz := hx.conjugate (adj hu)
      rwa [conjTranspose_conjTranspose,← hi] at hz
    · intro hx
      exact heq.symm ▸ hx.conjugate hu
  rw [hiff, flat_diag hd he]
  exact appt_affine (dir_pair (by decide)) (sub_nonneg.mpr (hd (by decide)))
    (sub_nonneg.mpr (hd (by decide))) ha

theorem flat_equal (h : ρ.IsHermitian) (ha : 0 ≤ values h 8)
    (ht : values h 0 = values h 1) (he : values h 2 = values h 8) :
    APPT ρ ↔ ASep ρ := by
  refine ⟨fun hp => spectrum_test h ?_, necessary⟩
  have hd := descending h
  have h7 : values h 7 = values h 8 := le_antisymm
    ((hd (by decide : (2:Fin 9) ≤ 7)).trans_eq he) (hd (by decide))
  have hr := (flat_appt h ha he).mp hp
  rw [ht] at hr
  have hc : 0 ≤ values h 1-values h 8 := sub_nonneg.mpr (hd (by decide))
  have hn : Real.sqrt 2*(values h 1-values h 8) ≤ 2*values h 8 := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    linarith only [hr]
  unfold passes
  rw [ht,he,h7,threshold_equal hc]
  linarith only [hn]

end Ordered
end E19

/-!
## An absolutely separable spectrum beyond the ordered sufficient tests

We average two sharp rank-two states and compute its ordered spectrum
using the roots of its characteristic polynomial. This gives a
counterexample only to necessity of our sufficient conditions.
-/
namespace E19.Ordered
open Matrix Frames Factors
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker

private theorem reindex_values (d : Fin 9 → ℝ) :
    ((Finset.univ : Finset Sites).val.map (fun i => d (index i))) =
      (List.ofFn d : Multiset ℝ) := by
  have hi : (Finset.univ : Finset Sites).val.map index =
      (Finset.univ : Finset (Fin 9)).val :=
    congrArg Finset.val (Finset.map_univ_equiv index)
  have he := congrArg (Multiset.map d) hi
  simpa only [Multiset.map_map,Function.comp_def,Fin.univ_val_map,Multiset.map_coe,
    List.map_ofFn,Function.comp_id] using he

open Polynomial in
theorem diagonal_values {d : Fin 9 → ℝ} (hd : Antitone d) (h : (diag d).IsHermitian) :
    values h = d := by
  have he : (diag d).charpoly.roots = (Finset.univ : Finset Sites).val.map
      (fun i => (d (index i) : ℂ)) := by
    rw [diag,Matrix.charpoly_diagonal,Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  rw [h.roots_charpoly_eq_eigenvalues] at he
  have hr := congrArg (Multiset.map Complex.re) he
  have hm : h.eigenvalues = fun i => values h (index i) := funext fun i => (index_values h i).symm
  simp only [Multiset.map_map,Function.comp_def,RCLike.ofReal_eq_complex_ofReal,
    Complex.ofReal_re,hm,reindex_values] at hr
  rw [← List.ofFn_inj]
  exact List.Perm.eq_of_sortedGE (descending h).sortedGE_ofFn hd.sortedGE_ofFn
    (Multiset.coe_eq_coe.mp hr)

def triple (a b : ℝ) (i : Fin 9) :=
  a + if i = 0 then b+b else if i ≤ 2 then b else 0

theorem triple_order (a : ℝ) {b : ℝ} (hb : 0 ≤ b) : Antitone (triple a b) := by
  intro i j hij
  unfold triple
  split_ifs <;> first | omega | linarith

theorem triple_diag (a : ℝ) :
    diag (triple a (a*Real.sqrt 2/2)) =
      (a/2) • ((1 + spikes (dir 0) (dir 1) (Real.sqrt 2) (Real.sqrt 2)) +
        (1 + spikes (dir 0) (dir 2) (Real.sqrt 2) (Real.sqrt 2))) := by
  have entry (k : Fin 9) (i j : Sites) : outer (dir k) (dir k) i j =
      if k = index i ∧ k = index j then 1 else 0 := by
    rw [dir,outer_basis,atom,Matrix.single_apply]
    simp [Equiv.symm_apply_eq]
  ext i j
  simp only [diag,diagonal_apply,spikes,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
    entry,Complex.real_smul]
  by_cases e : i = j
  · subst j
    simp only [if_true,and_self]
    generalize index i = k
    fin_cases k <;> simp +decide [triple] <;> ring
  · have hn (k : Fin 9) : ¬ (k = index i ∧ k = index j) := fun h =>
      e (index.injective (h.1.symm.trans h.2))
    simp [hn,e]

theorem beyond :
    ∃ ρ : Joint Three Three, ∃ h : ρ.PosSemidef, ρ.trace = 1 ∧ ASep ρ ∧
      ¬ passes (values h.isHermitian) ∧ ¬ interpolated (values h.isHermitian) := by
  let a := (9+2*Real.sqrt 2)⁻¹
  let b := a*Real.sqrt 2/2
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  let X := state (dir 0) (dir 1) (Real.sqrt 2) (Real.sqrt 2)
  let Y := state (dir 0) (dir 2) (Real.sqrt 2) (Real.sqrt 2)
  have hp : OrthoPair (dir 0) (dir 1) := dir_pair (by decide)
  have hq : OrthoPair (dir 0) (dir 2) := dir_pair (by decide)
  have hx : ASep X := (equal_endpoint hp (Real.sqrt_nonneg 2)).mpr le_rfl
  have hy : ASep Y := (equal_endpoint hq (Real.sqrt_nonneg 2)).mpr le_rfl
  have he : diag (triple a b) = (1/2:ℝ) • (X+Y) := by
    rw [show b = a*Real.sqrt 2/2 from rfl,triple_diag]
    unfold X Y state a
    rw [show 9+Real.sqrt 2+Real.sqrt 2 = 9+2*Real.sqrt 2 by ring]
    module
  have hsep : ASep (diag (triple a b)) := he.symm ▸ (hx.add hy).scale (by norm_num)
  have hpos : (diag (triple a b)).PosSemidef := by
    simpa using (hsep 1).pos
  have ht : X.trace = 1 := (state_density hp (Real.sqrt_nonneg 2) (Real.sqrt_nonneg 2)).2
  have hu : Y.trace = 1 := (state_density hq (Real.sqrt_nonneg 2) (Real.sqrt_nonneg 2)).2
  have hr : 4/3 < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have fail : ¬ passes (values hpos.isHermitian) := by
    rw [diagonal_values (triple_order a hb)]
    have h₀ : triple a b 0 - triple a b 2 = b := by
      simp +decide [triple]
    have h₁ : triple a b 1 - triple a b 2 = 0 := by simp +decide [triple]
    have hg : threshold b 0 = b := by simp [threshold, mul_nonneg (Real.sqrt_nonneg 2) hb]
    rw [passes,h₀,h₁,hg]
    simp +decide [triple]
    unfold b
    linarith only [mul_lt_mul_of_pos_left hr ha]
  refine ⟨_,hpos,?_,hsep,fail,fun hh => fail (improves (descending _) hh)⟩
  rw [he,trace_smul,trace_add,ht,hu]
  norm_num [Complex.real_smul]

end E19.Ordered
