import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Analysis.Complex.Basic

/-! Newton's identities for multisets and a quantitative gap between
the traces of two different monic integral polynomials of equal degree.
Multiplicity is retained throughout. -/
noncomputable section
open Finset
namespace Trinomial.NewtonGap

def tr (Z : Multiset ℂ) (i : ℕ) := (Z.map (fun z => z^i)).sum

section
open MvPolynomial

lemma eval_psum {ι : Type} [Fintype ι] (f : ι → ℂ) (i : ℕ) :
    aeval f (psum ι ℂ i) = tr (univ.val.map f) i := by
  simp only [psum, map_sum, map_pow, aeval_X]
  simp only [tr,Multiset.map_map,
    Finset.sum_eq_multiset_sum,Function.comp_def]

theorem newton (Z : Multiset ℂ) (j : ℕ) (hj : 0 < j) :
    tr Z j = (-1:ℂ)^(j+1)*j*Z.esymm j -
      ∑ a ∈ antidiagonal j with a.1 ∈ Set.Ioo 0 j,
        (-1:ℂ)^a.1 * Z.esymm a.1 * tr Z a.2 := by
  let f := Z.toList.get
  have hf : univ.val.map f = Z := by
    rw [Fin.univ_val_map,List.ofFn_get,Multiset.coe_toList]
  have h := congrArg (aeval f) (psum_eq_mul_esymm_sub_sum (Fin Z.toList.length) ℂ j hj)
  simp only [eval_psum, map_sub, map_mul, map_pow, map_neg, map_one, map_natCast,
    aeval_esymm_eq_multiset_esymm, map_sum,hf] at h
  exact h
end

lemma newton_delta (X Y : Multiset ℂ) {j : ℕ} (hj : 0 < j)
    (h : ∀ i, i < j → X.esymm i = Y.esymm i ∧ tr X i = tr Y i) :
    tr X j - tr Y j = (-1:ℂ)^(j+1)*j*(X.esymm j - Y.esymm j) := by
  rw [newton X j hj,newton Y j hj,mul_sub,sub_sub_sub_comm,sub_eq_self]
  apply sub_eq_zero.mpr
  apply sum_congr rfl
  intro a ha
  rw [mem_filter,mem_antidiagonal,Set.mem_Ioo] at ha
  rw [(h a.1 ha.2.2).1,(h a.2 (by omega)).2]

lemma integer_gap (a b : ℤ) (h : (a:ℂ) ≠ (b:ℂ)) :
    (1:ℝ) ≤ ‖(a:ℂ)-(b:ℂ)‖ := by
  have hne : a - b ≠ 0 := sub_ne_zero.mpr (fun he => h (by rw [he]))
  rw [← Int.cast_sub, Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs hne

lemma esymm_ext (X Y : Multiset ℂ) (hcard : X.card = Y.card)
    (h : ∀ i, i ≤ X.card → X.esymm i = Y.esymm i) : X = Y := by
  open Polynomial in
    have he : (X.map (fun z => Polynomial.X - C z)).prod =
        (Y.map (fun z => Polynomial.X - C z)).prod := by
      rw [Multiset.prod_X_sub_X_eq_sum_esymm,Multiset.prod_X_sub_X_eq_sum_esymm,← hcard]
      apply sum_congr rfl
      intro j hj
      rw [h j (Nat.le_of_lt_succ (mem_range.mp hj))]
    simpa only [roots_multiset_prod_X_sub_C] using congrArg Polynomial.roots he

theorem trace_gap (X Y : Multiset ℂ) (hcard : X.card = Y.card) (hneq : X ≠ Y)
    (hx : ∀ i, i ≤ X.card → ∃ a : ℤ, X.esymm i = (a:ℂ))
    (hy : ∀ i, i ≤ Y.card → ∃ a : ℤ, Y.esymm i = (a:ℂ)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ X.card ∧ (j:ℝ) ≤
      ‖(X.map (fun z => z^j)).sum - (Y.map (fun z => z^j)).sum‖ := by
  by_contra h
  apply hneq
  apply esymm_ext X Y hcard
  suffices ∀ j, j ≤ X.card → X.esymm j = Y.esymm j ∧ tr X j = tr Y j from
    fun j hj => (this j hj).1
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    by_cases hj0 : j = 0
    · subst j
      simp [tr,Multiset.esymm,hcard]
    have hd := newton_delta X Y (j:=j) (by omega)
      (fun i hi => ih i hi (hi.le.trans hj))
    have he : X.esymm j = Y.esymm j := by
      obtain ⟨a,ha⟩ := hx j hj
      obtain ⟨b,hb⟩ := hy j (hj.trans_eq hcard)
      rw [ha,hb]
      by_contra hne
      apply h
      refine ⟨j, by omega, hj, ?_⟩
      change (j:ℝ) ≤ ‖tr X j - tr Y j‖
      rw [hd,ha,hb,norm_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,
        Complex.norm_natCast]
      exact le_mul_of_one_le_right (by positivity) (integer_gap a b hne)
    exact ⟨he,sub_eq_zero.mp (by rw [hd,he,sub_self,mul_zero])⟩

#print axioms newton
#print axioms trace_gap
end Trinomial.NewtonGap
