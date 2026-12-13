import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

open scoped RealInnerProductSpace BigOperators

namespace Erdos104Greedy
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {ι : Type*}

noncomputable def energy (W : Finset ι) (f : ι → H) : ℝ :=
  ∑ i ∈ W, ‖f i‖ ^ 2

noncomputable def row (W : Finset ι) (f : ι → H) (j : ι) : ℝ :=
  ∑ i ∈ W, ⟪f i, f j⟫ ^ 2

noncomputable def tail (W : Finset ι) (f : ι → H) : ℝ :=
  ∑ j ∈ W, row W f j

noncomputable def remove (x e : H) : H := x - ⟪x, e⟫ • e

theorem step_norm (x e : H) (he : ‖e‖ = 1) :
    ‖remove x e‖ ^ 2 = ‖x‖ ^ 2 - ⟪x, e⟫ ^ 2 := by
  rw [remove, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, he,
    mul_one, sq_abs]
  ring

theorem step_inner (x y e : H) (he : ‖e‖ = 1) :
    ⟪x, y⟫ = ⟪remove x e, remove y e⟫ + ⟪x, e⟫ * ⟪y, e⟫ := by
  unfold remove
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_self_eq_norm_sq, he, real_inner_comm y e]
  ring

theorem step_energy (W : Finset ι) (f : ι → H) (e : H) (he : ‖e‖ = 1) :
    energy W (fun i => remove (f i) e) =
      energy W f - ∑ i ∈ W, ⟪f i, e⟫ ^ 2 := by
  simp only [energy, step_norm _ _ he, Finset.sum_sub_distrib]

theorem split (W : Finset ι) (f : ι → H) {R a : ℝ} (hR : ∀ i ∈ W, ‖f i‖ ^ 2 ≤ R)
    (ha : 0 ≤ a) (ht : (W.card : ℝ) * R * a < tail W f) :
    ∃ e : H, ‖e‖ = 1 ∧ a < ∑ i ∈ W, ⟪f i, e⟫ ^ 2 := by
  classical
  have hx : ∃ j ∈ W, R * a < row W f j := by
    by_contra! hn
    apply (not_le_of_gt ht)
    unfold tail
    calc
      _ ≤ ∑ _j ∈ W, R*a := Finset.sum_le_sum hn
      _ = _ := by simp [mul_assoc]
  obtain ⟨j,hj,hj'⟩ := hx
  have hj0 : f j ≠ 0 := by
    intro h
    have hr : 0 ≤ R := (sq_nonneg _).trans (hR j hj)
    simp [row,h,not_lt.mpr (mul_nonneg hr ha)] at hj'
  let e := ‖f j‖⁻¹ • f j
  have hp : 0 < ‖f j‖ := norm_pos_iff.mpr hj0
  have he : ‖e‖ = 1 := by
    rw [show e = _ by rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hp.le)]
    exact inv_mul_cancel₀ hp.ne'
  use e, he
  have hi (i : ι) : ⟪f i, f j⟫ ^ 2 = ‖f j‖ ^ 2 * ⟪f i, e⟫ ^ 2 := by
    dsimp [e]
    rw [real_inner_smul_right]
    field_simp [hp.ne']
  have hr : row W f j = ‖f j‖ ^ 2 * ∑ i ∈ W, ⟪f i, e⟫ ^ 2 := by
    simp only [row, Finset.mul_sum, ← hi]
  by_contra! h
  rw [hr] at hj'
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (hR j hj) ha))) hj'
end Erdos104Greedy

namespace Erdos104Greedy
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {ι : Type*}

theorem budget (W : Finset ι) {R a : ℝ} (ha : 0 ≤ a) (k : ℕ)
    (f : ι → H) (hR : ∀ i ∈ W, ‖f i‖ ^ 2 ≤ R)
    (hc : energy W f ≤ (k + 1 : ℕ) * a) :
    ∃ (c : ι → Fin k → ℝ) (g : ι → H),
      (∀ i j, ⟪f i, f j⟫ = ⟪g i, g j⟫ + ∑ l, c i l * c j l) ∧
      (∀ i, ‖f i‖ ^ 2 = ‖g i‖ ^ 2 + ∑ l, c i l ^ 2) ∧
      tail W g ≤ (W.card : ℝ) * R * a := by
  induction k generalizing f with
  | zero =>
    refine ⟨fun _ l => Fin.elim0 l, f, ?_, ?_, ?_⟩
    · simp
    · simp
    · by_contra! hn
      obtain ⟨e,he,hh⟩ := split W f hR ha hn
      have hp : 0 ≤ energy W (fun i => remove (f i) e) :=
        Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      rw [step_energy W f e he] at hp
      simp at hc
      linarith
  | succ k ih =>
    by_cases ht : tail W f ≤ (W.card : ℝ) * R * a
    · exact ⟨fun _ _ => 0, f, by simp, by simp, ht⟩
    · obtain ⟨e,he,hh⟩ := split W f hR ha (lt_of_not_ge ht)
      let f' := fun i => remove (f i) e
      have hb i (hi : i ∈ W) : ‖f' i‖ ^ 2 ≤ R := by
        dsimp [f']
        rw [step_norm _ _ he]
        linarith [hR i hi, sq_nonneg ⟪f i, e⟫]
      have hc' : energy W f' ≤ (k + 1 : ℕ) * a := by
        change energy W (fun i => remove (f i) e) ≤ _
        rw [step_energy W f e he]
        push_cast at hc ⊢
        linarith
      obtain ⟨c,g,hcov,hnorm,hlow⟩ := ih f' hb hc'
      refine ⟨fun i => Fin.cases ⟪f i, e⟫ (c i), g, ?_, ?_, hlow⟩
      · intro i j
        rw [Fin.sum_univ_succ]
        change ⟪f i, f j⟫ = ⟪g i, g j⟫ + (⟪f i, e⟫ * ⟪f j, e⟫ + ∑ l, c i l * c j l)
        rw [step_inner (f i) (f j) e he, show ⟪remove (f i) e, remove (f j) e⟫ = _ from hcov i j]
        ring
      · intro i
        rw [Fin.sum_univ_succ]
        change ‖f i‖ ^ 2 = ‖g i‖ ^ 2 + (⟪f i, e⟫ ^ 2 + ∑ l, c i l ^ 2)
        have hz := hnorm i
        change ‖remove (f i) e‖ ^ 2 = _ at hz
        rw [step_norm _ _ he] at hz
        linarith

theorem greedy (W : Finset ι) {R : ℝ} (hR0 : 0 ≤ R) (k : ℕ)
    (f : ι → H) (hR : ∀ i ∈ W, ‖f i‖ ^ 2 ≤ R) :
    ∃ (c : ι → Fin k → ℝ) (g : ι → H),
      (∀ i j, ⟪f i, f j⟫ = ⟪g i, g j⟫ + ∑ l, c i l * c j l) ∧
      (∀ i, ‖f i‖ ^ 2 = ‖g i‖ ^ 2 + ∑ l, c i l ^ 2) ∧
      tail W g ≤ ((W.card : ℝ) * R)^2 / (k+1) := by
  classical
  have hk : 0 < (k : ℝ) + 1 := by positivity
  let a := (W.card : ℝ) * R / (k+1)
  have ha : 0 ≤ a := div_nonneg (mul_nonneg (by positivity) hR0) hk.le
  have hc : energy W f ≤ (k + 1 : ℕ) * a := by
    have h : (↑(k + 1) : ℝ) * a = (W.card : ℝ) * R := by
      push_cast
      dsimp [a]
      field_simp [hk.ne']
    rw [h]
    simpa [energy] using (Finset.sum_le_sum hR :
      ∑ i ∈ W, ‖f i‖ ^ 2 ≤ ∑ _i ∈ W, R)
  obtain ⟨c,g,hc',hn,ht⟩ := budget W ha k f hR hc
  exact ⟨c,g,hc',hn,by simpa [a, sq, mul_div_assoc] using ht⟩

#print axioms step_norm
#print axioms step_inner
#print axioms split
#print axioms budget
#print axioms greedy
end Erdos104Greedy

namespace Erdos104Greedy
open Finset
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {ι : Type*}

theorem tail_abs {W : Finset ι} {g : ι → H} {R : ℝ} (hR : 0 ≤ R) (k : ℕ)
    (ht : tail W g ≤ ((W.card : ℝ) * R)^2 / (k + 1))
    (E : Finset (ι × ι)) (he : E ⊆ W ×ˢ W) :
    ∑ ij ∈ E, |⟪g ij.1, g ij.2⟫| ≤ (W.card : ℝ)^2 * R / Real.sqrt (k+1) := by
  classical
  let a (ij : ι × ι) := |⟪g ij.1, g ij.2⟫|
  have hn : 0 ≤ ∑ ij ∈ E, a ij := sum_nonneg (fun _ _ => abs_nonneg _)
  have hs : ∑ ij ∈ E, a ij ^ 2 ≤ tail W g := by
    calc
      _ ≤ ∑ ij ∈ W ×ˢ W, a ij ^ 2 := sum_le_sum_of_subset_of_nonneg he
        (fun _ _ _ => sq_nonneg _)
      _ = _ := by
        rw [sum_product, sum_comm]
        simp [a, tail, row, sq_abs]
  have hcard : (E.card : ℝ) ≤ (W.card : ℝ)^2 := by
    have h := card_le_card he
    rw [card_product] at h
    exact_mod_cast (show E.card ≤ W.card^2 by simpa [pow_two] using h)
  have hcs : (∑ ij ∈ E, a ij)^2 ≤ (W.card : ℝ)^2 * (((W.card : ℝ)*R)^2/(k+1)) := by
    calc
      _ ≤ (E.card : ℝ) * ∑ ij ∈ E, a ij ^ 2 := by
        simpa using (sq_sum_le_card_mul_sum_sq (s := E) (f := a))
      _ ≤ _ := mul_le_mul hcard (hs.trans ht) (sum_nonneg (fun _ _ => sq_nonneg _))
        (sq_nonneg _)
  have hk : 0 < (k : ℝ) + 1 := by positivity
  have hsq : ((W.card : ℝ)^2 * R / Real.sqrt (k+1))^2 =
      (W.card : ℝ)^2 * (((W.card : ℝ)*R)^2/(k+1)) := by
    rw [div_pow, Real.sq_sqrt hk.le]
    ring
  let b := (W.card : ℝ)^2 * R / Real.sqrt (k+1)
  change (∑ ij ∈ E, a ij) ≤ b
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hh : (∑ ij ∈ E, a ij)^2 ≤ b^2 := hcs.trans_eq hsq.symm
  by_contra! hl
  have hz := mul_pos (sub_pos.mpr hl) (add_pos_of_pos_of_nonneg (hb.trans_lt hl) hb)
  nlinarith only [hh, hz]

theorem defect_identity {k : ℕ} (f g : ι → H) (c : ι → Fin k → ℝ) (L : ι → ℝ)
    (hc : ∀ i j, ⟪f i, f j⟫ = ⟪g i, g j⟫ + ∑ l, c i l * c j l)
    (i j : ι) :
    (L i + L j)/2 - ⟪f i, f j⟫ =
    ((L i - ∑ l, c i l ^ 2) + (L j - ∑ l, c j l ^ 2))/2 +
      (∑ l, (c i l - c j l)^2)/2 - ⟪g i, g j⟫ := by
  have hh : (∑ l, (c i l - c j l)^2) =
      (∑ l, c i l ^ 2) - 2 * (∑ l, c i l * c j l) + (∑ l, c j l ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [hc i j, hh]
  ring

#print axioms tail_abs
#print axioms defect_identity
end Erdos104Greedy
