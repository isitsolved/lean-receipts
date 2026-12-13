import CapHJGR101
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
open Classical Combinatorics

namespace CapHJ101
variable {A B C I J T D X Y : Type}

def av [Fintype X] (f : X → ℝ) := (∑ x, f x) * (Fintype.card X : ℝ)⁻¹

def bit (p : Prop) : ℝ := if p then 1 else 0

def dens [Fintype X] (P : X → Prop) := av (fun x => bit (P x))

theorem bit_bounds (p : Prop) : 0 ≤ bit p ∧ bit p ≤ 1 := by
  unfold bit
  split <;> simp

theorem bit_le_bit {p q : Prop} (h : p → q) : bit p ≤ bit q := by
  by_cases hp : p
  · simp [bit, hp, h hp]
  · simpa [bit, hp] using (bit_bounds q).1

theorem bit_neg (p : Prop) : bit (¬p) = 1 - bit p := by
  by_cases hp : p <;> simp [bit, hp]

section
variable [Fintype X] [Fintype Y]

theorem av_congr {f g : X → ℝ} (h : ∀ x, f x = g x) : av f = av g :=
  congrArg av (funext h)

theorem av_mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : av f ≤ av g :=
  mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (by positivity)

theorem av_const [Nonempty X] (c : ℝ) : av (fun _ : X => c) = c := by
  have h : (Fintype.card X : ℝ) ≠ 0 := by positivity
  simp only [av, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_comm _ c, mul_assoc, mul_inv_cancel₀ h, mul_one]

theorem av_upper [Nonempty X] {f : X → ℝ} {c : ℝ} (h : ∀ x, f x ≤ c) : av f ≤ c :=
  (av_mono (g := fun _ => c) h).trans_eq (av_const c)

theorem av_lower [Nonempty X] {f : X → ℝ} {c : ℝ} (h : ∀ x, c ≤ f x) : c ≤ av f :=
  (av_const c (X := X)).symm.trans_le (av_mono h)

theorem av_sub (f g : X → ℝ) : av (fun x => f x - g x) = av f - av g := by
  simp only [av, Finset.sum_sub_distrib, sub_mul]

theorem av_add (f g : X → ℝ) : av (fun x => f x + g x) = av f + av g := by
  simp only [av, Finset.sum_add_distrib, add_mul]

theorem av_scale (c : ℝ) (f : X → ℝ) : av (fun x => c * f x) = c * av f := by
  simp only [av, ← Finset.mul_sum, mul_assoc]

theorem av_swap (f : X → Y → ℝ) :
    av (fun x => av (fun y => f x y)) = av (fun y => av (fun x => f x y)) := by
  simp only [av, ← Finset.sum_mul]
  rw [Finset.sum_comm, mul_right_comm]

theorem av_sum (f : Y → X → ℝ) :
    av (fun x => ∑ y, f y x) = ∑ y, av (f y) := by
  simp only [av, ← Finset.sum_mul]
  rw [Finset.sum_comm]

theorem av_equiv (e : X ≃ Y) (f : Y → ℝ) : av f = av (fun x => f (e x)) := by
  unfold av
  rw [Fintype.card_congr e, Equiv.sum_comp]

theorem av_prod (f : X × Y → ℝ) : av f = av (fun x => av (fun y => f (x,y))) := by
  simp only [av, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type, ← Finset.sum_mul]
  rw [mul_inv_rev, mul_assoc]

theorem av_pick [Nonempty X] (f : X → ℝ) : ∃ x, av f ≤ f x := by
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  exact ⟨x, av_upper fun y => hx y (Finset.mem_univ _)⟩

theorem dens_bounds [Nonempty X] (P : X → Prop) : 0 ≤ dens P ∧ dens P ≤ 1 :=
  ⟨av_lower fun _ => (bit_bounds _).1, av_upper fun _ => (bit_bounds _).2⟩

theorem dens_count (P : X → Prop) [DecidablePred P] : dens P =
    ((Finset.univ.filter P).card : ℝ) * (Fintype.card X : ℝ)⁻¹ := by
  unfold dens av bit
  congr 1
  convert Finset.sum_boole (R:=ℝ) P Finset.univ using 1
  congr 1
  funext x
  by_cases hp : P x <;> simp [hp]

theorem dens_mono {P Q : X → Prop} (h : ∀ x, P x → Q x) : dens P ≤ dens Q :=
  av_mono fun x => bit_le_bit (h x)

theorem dens_neg [Nonempty X] (P : X → Prop) : dens (fun x => ¬P x) = 1 - dens P := by
  simp only [dens, bit_neg, av_sub, av_const]

theorem av_card [Nonempty X] (f : X → ℝ) :
    av f * (Fintype.card X : ℝ) = ∑ x, f x := by
  have h : (Fintype.card X : ℝ) ≠ 0 := by positivity
  simp only [av, mul_assoc, inv_mul_cancel₀ h, mul_one]

theorem av_present [Nonempty X] (f : X → ℝ) (h : ∀ x, 0 ≤ f x) (x : X) :
    f x ≤ av f * (Fintype.card X : ℝ) := by
  rw [av_card]
  exact Finset.single_le_sum (fun i _ => h i) (Finset.mem_univ _)

theorem dens_present [Nonempty X] (P : X → Prop) {x : X} (h : P x) :
    (1 / Fintype.card X : ℝ) ≤ dens P := by
  have k := av_present (fun y => bit (P y)) (fun _ => (bit_bounds _).1) x
  rw [show bit (P x) = 1 from if_pos h] at k
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < Fintype.card X)).2 k

end

theorem av_words [Fintype I] [Fintype J] [Fintype A] [DecidableEq I] [DecidableEq J] (f : (I ⊕ J → A) → ℝ) :
    av f = av (fun x => av (fun y => f (Sum.elim x y))) := by
  rw [av_equiv (Equiv.sumArrowEquivProdArrow I J A).symm, av_prod]
  rfl

def sectionR (x : I → A) : Cube J A (I ⊕ J) :=
  ⟨Sum.elim (fun i => .inl (x i)) Sum.inr, fun j => ⟨.inr j,rfl⟩⟩

def sectionL (y : J → A) : Cube I A (I ⊕ J) :=
  ⟨Sum.elim Sum.inr (fun j => .inl (y j)), fun i => ⟨.inl i,rfl⟩⟩

theorem sectionR_apply (x : I → A) (y : J → A) : sectionR x y = Sum.elim x y := by
  funext i
  cases i <;> rfl

theorem sectionL_apply (x : I → A) (y : J → A) : sectionL y x = Sum.elim x y := by
  funext i
  cases i <;> rfl


instance finiteLine [Fintype I] [Fintype A] : Fintype (Line A I) :=
  Fintype.ofInjective Line.idxFun (by intro l l' h; cases l; cases l'; congr)

instance finiteCube [Fintype D] [Fintype I] [Fintype A] : Fintype (Cube D A I) :=
  Fintype.ofInjective Subspace.idxFun (by intro l l' h; cases l; cases l'; congr)

theorem av_cover [Fintype X] [Nonempty X] [Fintype Y]
    (P : X → Prop) (Q : Y → X → Prop) (h : ∀ x, P x → ∃ y, Q y x) :
    dens P ≤ ∑ y, dens (Q y) := by
  unfold dens
  rw [← av_sum]
  refine av_mono fun x => ?_
  by_cases hx : P x
  · obtain ⟨y, hy⟩ := h x hx
    exact (bit_le_bit (fun _ => hy : P x → Q y x)).trans
      (Finset.single_le_sum (fun i _ => (bit_bounds (Q i x)).1) (Finset.mem_univ y))
  · rw [show bit (P x) = 0 from if_neg hx]
    exact Finset.sum_nonneg fun _ _ => (bit_bounds _).1

theorem dens_cover [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (P : X → Prop) (Q : Y → X → Prop) (h : ∀ x, P x → ∃ y, Q y x) :
    ∃ y, dens P / (Fintype.card Y : ℝ) ≤ dens (Q y) := by
  obtain ⟨y, hy⟩ := av_pick (fun y => dens (Q y))
  refine ⟨y, le_trans ?_ hy⟩
  rw [div_le_iff₀ (by positivity), av_card]
  exact av_cover P Q h

theorem av_threshold [Fintype X] [Nonempty X] (f : X → ℝ) (hf : ∀ x, f x ≤ 1)
    {b : ℝ} (hb : 0 ≤ b) : av f - b ≤ dens (fun x => b ≤ f x) := by
  have h : av f ≤ av (fun x => bit (b ≤ f x) + b) := by
    refine av_mono fun x => ?_
    by_cases h : b ≤ f x
    · rw [show bit (b ≤ f x) = 1 from if_pos h]
      exact (hf x).trans (le_add_of_nonneg_right hb)
    · rw [show bit (b ≤ f x) = 0 from if_neg h, zero_add]
      exact le_of_not_ge h
  rw [av_add, av_const] at h
  exact sub_le_iff_le_add.mpr h

theorem av_close [Fintype X] [Nonempty X] (f : X → ℝ) {c b : ℝ}
    (hf : ∀ x, f x ≤ c) (h : (c - av f) * (Fintype.card X : ℝ) ≤ b) :
    ∀ x, c - b ≤ f x := by
  intro x
  have k := av_present (fun x => c - f x) (fun i => sub_nonneg.mpr (hf i)) x
  rw [av_sub, av_const] at k
  linarith

theorem missing [Fintype I] [Fintype A] [DecidableEq I] :
    dens (fun x : I → Option A => ¬Wild x) =
      ((Fintype.card A : ℝ) / (Fintype.card A + (1:ℝ))) ^ Fintype.card I := by
  have h : Finset.univ.filter (fun x : I → Option A => ¬Wild x) =
      Finset.univ.image (filled (A := A) (I := I)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hx
      have hh (i : I) : ∃ a, x i = some a := by
        cases he : x i with
        | none => exact (hx ⟨i,he⟩).elim
        | some a => exact ⟨a,rfl⟩
      choose f hf using hh
      exact ⟨f, funext fun i => (hf i).symm⟩
    · rintro ⟨y, rfl⟩ ⟨i, he⟩
      cases he
  have inj : Function.Injective (filled (A := A) (I := I)) :=
    fun _ _ hh => funext fun i => Option.some.inj (congrFun hh i)
  rw [dens_count, h, Finset.card_image_of_injective _ inj, Finset.card_univ]
  simp only [Fintype.card_fun, Fintype.card_option, Nat.cast_pow, Nat.cast_add, Nat.cast_one,
    div_eq_mul_inv, mul_pow, inv_pow]

theorem few_missing (A I : Type) [Fintype A] [Fintype I] {b : ℝ} (hb : 0 < b) :
    ∃ J : Type, ∃ _ : Fintype J, dens (fun x : I ⊕ J → Option A => ¬Wild x) < b := by
  let r := (Fintype.card A : ℝ) / (Fintype.card A + (1:ℝ))
  have hr : r < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hb hr
  let _ : DecidableEq (Fin n) := Classical.typeDecidableEq _
  refine ⟨Fin n, inferInstance, ?_⟩
  refine lt_of_eq_of_lt (missing (A:=A) (I:=I ⊕ Fin n)) ?_
  rw [Fintype.card_sum, Fintype.card_fin]
  exact lt_of_le_of_lt (pow_le_pow_of_le_one (by unfold r; positivity) hr.le (by omega)) hn

end CapHJ101

