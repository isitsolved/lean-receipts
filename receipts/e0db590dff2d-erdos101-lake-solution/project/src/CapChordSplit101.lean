import CapChordLabels101
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace CapChordLabels101
noncomputable section
open Classical Finset CapChordData101
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {ι : Type} {n J D : ℕ} {E F : Finset ι} {X Z P b : ι → ℂ} {Y : ℂ → ℂ}

def HasLabels (E : Finset ι) (X Z P : ι → ℂ) :=
  ∃ f g h : ℂ → ℂ, Set.InjOn f (E.image X) ∧ Set.InjOn g (E.image Z) ∧
    Set.InjOn h (E.image P) ∧ ∀ i ∈ E, f (X i)+g (Z i)=h (P i)

theorem split (E : Finset ι) (Q : ι → Prop) :
    ∃ F ⊆ E, E.card ≤ 2*F.card ∧ ((∀ i ∈ F, Q i) ∨ (∀ i ∈ F, ¬Q i)) := by
  have sum := card_filter_add_card_filter_not (s:=E) Q
  by_cases h : E.card ≤ 2*(E.filter Q).card
  · exact ⟨_,filter_subset _ _,h,.inl fun _ hi => (mem_filter.mp hi).2⟩
  exact ⟨E.filter (fun i => ¬Q i),filter_subset _ _,by omega,
    .inr fun _ hi => (mem_filter.mp hi).2⟩

theorem strip (E : Finset ι) (u v : ι → ℂ) :
    ∃ F ⊆ E, E.card ≤ 2*F.card ∧ ∃ t : ℂ, ∀ i ∈ F,
      -Real.pi < (Complex.log (u i) + Complex.log (v i) + t).im ∧
        (Complex.log (u i) + Complex.log (v i) + t).im ≤ Real.pi := by
  obtain ⟨F,hf,hc,h|h⟩ := split E (fun i => (Complex.log (u i) + Complex.log (v i)).im ≤ 0)
  · refine ⟨F,hf,hc,Real.pi*Complex.I,fun i hi => ?_⟩
    have hh := h i hi
    simp only [Complex.add_im,Complex.mul_I_im,Complex.ofReal_re] at hh ⊢
    constructor <;> linarith [Complex.neg_pi_lt_log_im (u i),Complex.neg_pi_lt_log_im (v i)]
  refine ⟨F,hf,hc,-(Real.pi*Complex.I),fun i hi => ?_⟩
  have hh := h i hi
  simp only [Complex.add_im,Complex.neg_im,Complex.mul_I_im,Complex.ofReal_re] at hh ⊢
  constructor <;> linarith [Complex.log_im_le_pi (u i),Complex.log_im_le_pi (v i)]

theorem log_inj {S : Set ℂ} {f : ℂ → ℂ} (hi : Set.InjOn f S) (hn : ∀ x ∈ S, f x ≠ 0) :
    Set.InjOn (fun x => Complex.log (f x)) S := by
  intro x hx y hy he
  apply hi hx hy
  have h := congrArg Complex.exp he
  simpa only [Complex.exp_log (hn x hx), Complex.exp_log (hn y hy)] using h

theorem logarithm {f h : ℂ → ℂ}
    (ix : Set.InjOn f (E.image X)) (iz : Set.InjOn f (E.image Z))
    (ip : Set.InjOn h (E.image P))
    (nx : ∀ x ∈ E.image X, f x ≠ 0) (nz : ∀ z ∈ E.image Z, f z ≠ 0)
    (he : ∀ i ∈ E, f (X i)*f (Z i) = h (P i)) :
    ∃ F ⊆ E, E.card ≤ 2*F.card ∧ HasLabels F X Z P := by
  obtain ⟨F,hf,hc,t,ht⟩ := strip E (fun i => f (X i)) (fun i => f (Z i))
  have np (p) (hp : p ∈ E.image P) : h p ≠ 0 := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    rw [←he i hi]
    exact mul_ne_zero (nx _ (mem_image_of_mem _ hi)) (nz _ (mem_image_of_mem _ hi))
  refine ⟨F,hf,hc,_,_,fun p => Complex.log (h p * Complex.exp t)-t,
    (log_inj ix nx).mono (image_mono X hf), (log_inj iz nz).mono (image_mono Z hf),?_,?_⟩
  · intro x hx y hy eq
    have hx' := image_mono P hf hx
    have hy' := image_mono P hf hy
    apply ip hx' hy'
    have ee := congrArg Complex.exp (sub_left_inj.mp eq)
    rw [Complex.exp_log (mul_ne_zero (np _ hx') (Complex.exp_ne_zero t)),
        Complex.exp_log (mul_ne_zero (np _ hy') (Complex.exp_ne_zero t))] at ee
    exact mul_right_cancel₀ (Complex.exp_ne_zero t) ee
  intro i hi
  have eq := Complex.log_exp (ht _ hi).1 (ht _ hi).2
  rw [Complex.exp_add,Complex.exp_add,Complex.exp_log (nx _ (mem_image_of_mem _ (hf hi))),
    Complex.exp_log (nz _ (mem_image_of_mem _ (hf hi))),he i (hf hi)] at eq
  exact (eq_sub_iff_add_eq.mpr eq.symm)

theorem sq_exists (z : ℂ) : ∃ w : ℂ, w^2 = z := by
  by_cases h : z = 0
  · exact ⟨0,by simp [h]⟩
  refine ⟨Complex.exp (Complex.log z / 2),?_⟩
  rw [sq, ←Complex.exp_add,add_halves,Complex.exp_log h]

end
end CapChordLabels101

