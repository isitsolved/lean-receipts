import A49.Subcode
import A49.Radius

/-!
# A trace bound with one charge per coordinate

A term of a positive diagonal witness can cost at most one dimension.
Eliminating the expensive coordinates one by one gives this estimate for
arbitrary orthogonal projections.
-/

noncomputable section
namespace A49
open OqpA49 Matrix Finset
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ}

omit [DecidableEq ι] in
lemma diag_pos (hh : P.IsHermitian) (hp : P * P = P) (x : ι) : 0 ≤ (P x x).re := by
  have h := Matrix.posSemidef_self_mul_conjTranspose P
  rw [hh.eq, hp] at h
  exact (Complex.nonneg_iff.mp (h.diag_nonneg (i := x))).1

lemma diag_mono {Q : Matrix ι ι ℂ} (hh : P.IsHermitian) (hp : P * P = P)
    (hq : Q.IsHermitian) (he : Q * Q = Q) (h1 : Q * P = Q) (h2 : P * Q = Q)
    (x : ι) : (Q x x).re ≤ (P x x).re := by
  have hg : (P - Q).IsHermitian := by
    show (P - Q)ᴴ = P - Q
    rw [Matrix.conjTranspose_sub, hh.eq, hq.eq]
  have hd : (P - Q) * (P - Q) = P - Q := by
    rw [sub_mul, mul_sub, mul_sub, hp, h1, h2, he, sub_self, sub_zero]
  simpa using diag_pos hg hd x

lemma eliminate (hh : P.IsHermitian) (hp : P * P = P) (S : Finset ι) :
    ∃ Q : Matrix ι ι ℂ, Q.IsHermitian ∧ Q * Q = Q ∧ Q * P = Q ∧ P * Q = Q ∧
      P.trace.re ≤ S.card + Q.trace.re ∧ ∀ i ∈ S, (Q i i).re = 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨P,hh,hp,hp,hp,by simp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨R, hr, hrr, hrp, hpr, ht, hz⟩ := ih
    by_cases h : R i i = 0
    · refine ⟨R,hr,hrr,hrp,hpr,?_,?_⟩
      · rw [card_insert_of_notMem hi]; push_cast; linarith
      · intro x hx
        rcases mem_insert.mp hx with rfl|h'
        · simp [h]
        · exact hz x h'
    obtain ⟨Q,hq,hqq,he,hqr,hrq,hh'⟩ := delete_at hr hrr i h
    refine ⟨Q,hq,hqq,?_,?_,?_,?_⟩
    · calc
        Q * P = Q * R * P := by rw [hqr]
        _ = Q := by rw [Matrix.mul_assoc,hrp,hqr]
    · calc
        P * Q = P * (R * Q) := by rw [hrq]
        _ = Q := by rw [← Matrix.mul_assoc,hpr,hrq]
    · rw [card_insert_of_notMem hi, he, Complex.sub_re, Complex.one_re]
      push_cast
      linarith
    · intro x hx
      rcases mem_insert.mp hx with hxi|hx'
      · rw [hxi,hh',Complex.zero_re]
      · apply le_antisymm _ (diag_pos hq hqq x)
        exact (diag_mono hr hrr hq hqq hqr hrq x).trans (hz x hx').le

theorem capped_test (hh : P.IsHermitian) (hp : P * P = P) (d : ι → ℝ)
    (hc : P * diagonal (fun x => (d x : ℂ)) * P = P) :
    P.trace.re ≤ ∑ x, min 1 (max 0 (d x) * (P x x).re) := by
  let w (x : ι) := max 0 (d x) * (P x x).re
  let S := univ.filter fun x => 1 ≤ w x
  obtain ⟨Q,hq,hqq,h1,h2,ht,hz⟩ := eliminate hh hp S
  let D : Matrix ι ι ℂ := diagonal fun x => (d x : ℂ)
  have he : Q * D * Q = Q := by
    change P * D * P = P at hc
    calc
      Q * D * Q = Q * P * D * (P * Q) := by rw [h1,h2]
      _ = Q * (P * D * P) * Q := by simp only [Matrix.mul_assoc]
      _ = Q := by rw [hc,h1,hqq]
  have hu : (D * Q).trace = Q.trace := by
    have hh := congrArg Matrix.trace he
    rw [Matrix.trace_mul_cycle, hqq, Matrix.trace_mul_comm] at hh
    exact hh
  have htr : Q.trace.re = ∑ x, d x * (Q x x).re := by
    rw [← hu]
    simp [Matrix.trace, D, Matrix.diagonal_mul, Complex.re_sum]
  have hs : (S.card : ℝ) = ∑ x, if x ∈ S then (1 : ℝ) else 0 := by simp
  apply ht.trans
  rw [hs,htr,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  change _ ≤ min 1 (w x)
  by_cases hx : x ∈ S
  · rw [if_pos hx,hz x hx,min_eq_left (mem_filter.mp hx).2,mul_zero,add_zero]
  · have hs : w x < 1 := lt_of_not_ge fun he => hx (mem_filter.mpr ⟨mem_univ x, he⟩)
    rw [if_neg hx,zero_add,min_eq_right hs.le]
    exact (mul_le_mul_of_nonneg_right (le_max_right _ _) (diag_pos hq hqq x)).trans
      (mul_le_mul_of_nonneg_left (diag_mono hh hp hq hqq h1 h2 x) (le_max_left _ _))

end A49
end
