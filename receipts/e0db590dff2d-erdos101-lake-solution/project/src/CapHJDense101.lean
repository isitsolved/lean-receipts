import CapHJControl101

noncomputable section
open Classical Combinatorics
namespace CapHJ101
attribute [local instance 4000] CapHJ101.pivotDec
variable {A B C I J T D X Y : Type}
set_option maxHeartbeats 600000

def overlap (P : (I → Option A) → Prop) (x : I → Option A) :=
  ∀ a : A, P (filled (fill a x))

theorem line_of_overlap {P : (I → Option A) → Prop} {x : I → Option A}
    (hx : Wild x) (hp : P x) (he : overlap P x) : lineSet P := by
  let l : Line A I := ⟨x, hx⟩
  refine ⟨l.map some, fun a => ?_⟩
  cases a with
  | some a =>
    rw [Line.map_apply]
    exact he a
  | none =>
    have hh : l.map some none = x := by
      funext i
      simp only [Line.apply_def, Line.map, l]
      cases x i <;> rfl
    rwa [hh]

theorem squeeze [Fintype A] [Fintype I] [Fintype D]
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hc : controls A I D Finset.univ.toList ε)
    (ht : dens (fun x : I → Option A => ¬Wild x) < ε)
    (P : (I → Option A) → Prop) (hp : ¬lineSet P)
    (hf : ∀ S : Cube D (Option A) I, dens (fun z => P (S z)) ≤ δ + ε) :
    dens P + δ * dens (overlap P) ≤ δ + 3 * ε := by
  let E := fun (a : A) (x : I → Option A) => P (filled (fill a x))
  let l := (Finset.univ (α:=A)).toList
  have he (a : A) : insensitive a (E a) := by
    intro x y hxy
    unfold E
    rw [hxy]
  have om : omitted l E = fun x => ¬overlap P x := by
    funext x
    simp [omitted, l, E, overlap]
  have hcap : cap D (fun x => bit (P x) - (δ + ε)) := by
    intro S
    rw [av_sub, av_const]
    exact sub_nonpos.mpr (hf S)
  have hm := hc E he _ (fun x => (sub_le_self _ (add_pos hδ hε).le).trans (bit_bounds _).2) hcap
  rw [av_pay, om, dens_neg] at hm
  have hb : dens P ≤ av (mask (fun x => ¬overlap P x) (fun x => bit (P x))) +
      dens (fun x : I → Option A => ¬ Wild x) := by
    unfold dens
    rw [← av_add]
    refine av_mono fun x => ?_
    by_cases h : overlap P x
    · simp only [mask, h, not_true_eq_false, ↓reduceIte, zero_add]
      exact bit_le_bit (fun p hw => hp (line_of_overlap hw p h))
    · simp only [mask, h, not_false_eq_true, ↓reduceIte]
      exact le_add_of_nonneg_right (bit_bounds _).1
  linarith [mul_nonneg hε.le (dens_bounds (overlap P)).1]

theorem squeeze_many [Fintype A] [Fintype I] [Fintype D] [Fintype Y] [Nonempty Y]
    {δ ε θ : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hθε : 2 * ε ≤ θ)
    (hc : controls A I D Finset.univ.toList ε)
    (ht : dens (fun x : I → Option A => ¬Wild x) < ε)
    (P : (I → Option A) → Y → Prop) (hp : ∀ y, ¬lineSet (fun x => P x y))
    (hf : ∀ y, ∀ S : Cube D (Option A) I, dens (fun z => P (S z) y) ≤ δ + ε)
    (hw : ∀ x, Wild x → θ ≤ dens (event P x)) (hθ : θ ≤ 1)
    (hu : ∀ x, δ - ε ≤ dens (P x)) : δ * θ ≤ 8 * ε := by
  let f := fun y => dens (fun x => P x y)
  let g := fun y => dens (fun x => event P x y)
  have hn : av (fun y => f y + δ * g y) ≤ δ + 3 * ε :=
    av_upper fun y => squeeze hδ hε hc ht (fun x => P x y) (hp y) (hf y)
  rw [av_add, av_scale] at hn
  have hf' : δ - ε ≤ av f := by
    unfold f dens
    rw [av_swap]
    exact av_lower hu
  have hg : θ / 2 ≤ av g := by
    unfold g dens
    rw [av_swap]
    have m : av (fun x : I → Option A => θ - bit (¬Wild x)) ≤ av (fun x => dens (event P x)) := by
      apply av_mono
      intro x
      by_cases hx : Wild x
      · simpa [bit,hx] using hw x hx
      · rw [show bit (¬Wild x) = 1 from if_pos hx]
        exact (sub_nonpos.mpr hθ).trans (dens_bounds _).1
    rw [av_sub, av_const] at m
    unfold dens at ht
    exact le_trans (by linarith) m
  linarith [mul_le_mul_of_nonneg_left hg hδ.le]

theorem successor [Fintype A] [Nonempty A] (h : DHJ A) : DHJ (Option A) := by
  by_contra hf
  obtain ⟨δ, hδ, hδ', hp⟩ := peak_of_not_forced (G := lineSet) hf
  obtain ⟨T, ft, θ, hθ, hθ', hT⟩ := frequency h hδ hδ'
  let ε := δ * θ / 16
  have hε : 0 < ε := by unfold ε; positivity
  have hsmall : 2 * ε ≤ θ := by
    unfold ε
    linarith [mul_le_mul_of_nonneg_right hδ' hθ.le]
  have hsmall' : δ / 2 ≤ δ - ε := by
    unfold ε
    linarith [mul_le_mul_of_nonneg_left hθ' hδ.le]
  obtain ⟨D,fd,hd⟩ := hp.2 ε hε
  obtain ⟨I,fi,hc,⟨X⟩,ht⟩ := core h D T hε
  obtain ⟨J,fj,hJ⟩ := monochromate X hT
  obtain ⟨K,fk,P,hP,hu⟩ := peak_fibers (lineSet_inherited _) hp J hε
  obtain ⟨S,hS⟩ := hJ (K → Option A) inferInstance inferInstance
    (fun x y => P (Sum.elim x y)) (fun x => hsmall'.trans (hu x))
  let Q := fun x y => P (Sum.elim (up S x) y)
  have hq (y : K → Option A) : ¬lineSet (fun x => Q x y) := by
    intro hs
    apply hP
    apply lineSet_inherited _ (comp (sectionL y) (up S))
    simp only [comp_apply, sectionL_apply]
    exact hs
  have hb (y : K → Option A) (V : Cube D (Option A) I) :
      dens (fun z => Q (V z) y) ≤ δ + ε :=
    hd _ (fun hh => hq y (lineSet_inherited _ V _ hh))
  have hb' := squeeze_many hδ hε hsmall hc ht Q hq hb hS hθ' (fun x => hu (up S x))
  unfold ε at hb'
  linarith [mul_pos hδ hθ]

theorem relabel [Fintype A] [Fintype B] (h : DHJ A) (e : A ≃ B) : DHJ B := by
  intro δ hδ
  obtain ⟨I,fi,hi⟩ := h δ hδ
  refine ⟨I,fi,fun P hp => ?_⟩
  let E := Equiv.arrowCongr (Equiv.refl I) e
  have hd : δ ≤ dens (fun x => P (e ∘ x)) := by
    unfold dens at *
    rw [av_equiv E] at hp
    exact hp
  obtain ⟨l, hl⟩ := hi _ hd
  refine ⟨l.map e, fun b => ?_⟩
  obtain ⟨a, rfl⟩ := e.surjective b
  rw [Line.map_apply]
  exact hl a

theorem singleton : DHJ Unit := by
  intro δ hδ
  refine ⟨Unit, inferInstance, fun P hp => ?_⟩
  obtain ⟨x,hx⟩ := av_pick (fun x => bit (P x))
  have hc : P x := by
    by_contra hn
    rw [show bit (P x) = 0 from if_neg hn] at hx
    exact (lt_of_lt_of_le hδ (hp.trans hx)).false
  refine ⟨Line.diagonal _ _, fun a => ?_⟩
  exact (Subsingleton.elim x (Line.diagonal Unit Unit a)) ▸ hc

theorem alphabet (n : ℕ) :
    ∃ A : Type, ∃ _ : Fintype A, Nonempty A ∧ Fintype.card A = n+1 ∧ DHJ A := by
  induction n with
  | zero => exact ⟨Unit,inferInstance,inferInstance,by simp,singleton⟩
  | succ _ ih =>
    obtain ⟨B,fb,hb,hc,hd⟩ := ih
    exact ⟨Option B, inferInstance, inferInstance, by simp [hc], successor hd⟩

/-- The finite density Hales–Jewett theorem, with arbitrary finite nonempty alphabet. -/
theorem densityHJ (A : Type) [Fintype A] [Nonempty A] :
    ∀ δ : ℝ, 0 < δ → ∃ I : Type, ∃ _ : Fintype I, ∀ P : (I → A) → Prop,
      δ ≤ dens P → ∃ l : Line A I, ∀ a, P (l a) := by
  obtain ⟨B,fb,_,hc,hd⟩ := alphabet (Fintype.card A - 1)
  have h : Fintype.card B = Fintype.card A := by
    rw [hc, Nat.sub_add_cancel (Fintype.card_pos (α := A))]
  exact relabel hd (Fintype.equivOfCardEq h)

end CapHJ101

