import CapHJTile101
noncomputable section
open Classical Combinatorics
namespace CapHJ101
attribute [local instance 4000] CapHJ101.pivotDec
variable {A B C I J T D X Y : Type}
set_option maxHeartbeats 600000

def omitted (l : List A) (E : A → X → Prop) (x : X) := ¬ ∀ a ∈ l, E a x

theorem mask_omitted (l : List A) (E : A → X → Prop) (a : A) (f : X → ℝ) :
    mask (omitted (a :: l) E) f =
      fun z => mask (fun z => ¬E a z) f z + mask (E a) (mask (omitted l E) f) z := by
  funext z
  by_cases h : E a z <;> simp [mask, omitted, h]

theorem tube [Fintype A] [Nonempty A] [Fintype I] [Fintype D]
    (h : DHJ A) (l : List A) {ε : ℝ} (hε : 0 < ε)
    (ih : ∀ E : A → (I → Option A) → Prop, (∀ a, insensitive a (E a)) →
      ∀ f : (I → Option A) → ℝ, (∀ z, f z ≤ 1) → cap D f →
      av (mask (omitted l E) f) ≤ ε)
    (hi : ∀ f : (I → Option A) → ℝ, cap D f → av f ≤ 0) (a : A) :
    ∃ J : Type, ∃ _ : Fintype J, ∀ E : A → (J → Option A) → Prop, (∀ i, insensitive i (E i)) →
      ∀ f : (J → Option A) → ℝ, (∀ z, f z ≤ 1) → cap D f →
      av (mask (omitted (a :: l) E) f) ≤ 3 * ε := by
  obtain ⟨J, fj, hj⟩ := tile h I hε
  refine ⟨J, fj, fun E he f hf hc => ?_⟩
  have hk : cap I f := fun S => hi _ (cap_sub hc S)
  have hE : insensitive a (fun z => ¬E a z) :=
    fun x y hxy => not_congr (he a x y hxy)
  have hm := hj _ _ hE f hf hk
  let g := mask (omitted l E) f
  have hg : cap I (fun z => g z - ε) := by
    intro S
    rw [av_sub, av_const]
    apply sub_nonpos.mpr
    exact ih (fun i z => E i (S z)) (fun i => Ins_sub (he i) S)
      _ (fun _ => hf _) (cap_sub hc S)
  have hb : ∀ z, g z - ε ≤ 1 := fun z => (sub_le_self _ hε.le).trans
    ((mask_bound hf _ z).trans (bit_bounds _).2)
  have hp := hj _ _ (he a) _ hb hg
  rw [av_pay] at hp
  rw [mask_omitted, av_add]
  unfold g at hp
  linarith [mul_le_mul_of_nonneg_left (dens_bounds (E a)).2 hε.le]

def controls (A I D : Type) [Fintype A] [Fintype I] [Fintype D] (l : List A) (ε : ℝ) :=
  ∀ E : A → (I → Option A) → Prop, (∀ i, insensitive i (E i)) →
    ∀ f : (I → Option A) → ℝ, (∀ z, f z ≤ 1) → cap D f →
      av (mask (omitted l E) f) ≤ ε

theorem grow [Fintype A] [Fintype I] [Fintype D] [Fintype J]
    {l : List A} {ε : ℝ} (h : controls A I D l ε) : controls A (I ⊕ J) D l ε := by
  intro E he f hf hc
  rw [av_dims, av_swap]
  refine av_upper fun y => ?_
  let S := sectionL (I := I) y
  have hk := h (fun i z => E i (S z)) (fun i => Ins_sub (he i) S)
    (fun z => f (S z)) (fun z => hf _) (cap_sub hc S)
  simp only [S, sectionL_apply] at hk
  exact hk

theorem tubes [Fintype A] [Nonempty A] (h : DHJ A) (D : Type) [Fintype D]
    (l : List A) {ε : ℝ} (hε : 0 < ε) :
    ∃ I : Type, ∃ _ : Fintype I, controls A I D l ε ∧
      (∀ f : (I → Option A) → ℝ, cap D f → av f ≤ 0) := by
  induction l generalizing ε with
  | nil =>
    refine ⟨D, inferInstance, fun E _ f _ _ => ?_, fun f hc => hc (full _ _)⟩
    refine av_upper fun z => ?_
    simp [mask, omitted, hε.le]
  | cons a l ih =>
    have hb : 0 < ε / 3 := by positivity
    obtain ⟨I, fi, hi, hi'⟩ := ih hb
    obtain ⟨J, fj, hj⟩ := tube h l hb hi hi' a
    rw [show 3 * (ε/3) = ε by ring] at hj
    refine ⟨J ⊕ D, inferInstance, grow (I:=J) hj, fun f hc => ?_⟩
    rw [av_dims]
    refine av_upper fun x => ?_
    simpa only [sectionR_apply] using hc (sectionR x)

theorem core [Fintype A] [Nonempty A] (h : DHJ A) (D T : Type) [Fintype D] [Fintype T]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ I : Type, ∃ _ : Fintype I, controls A I D (Finset.univ.toList) ε ∧
      Nonempty (Cube T A I) ∧ dens (fun x : I → Option A => ¬Wild x) < ε := by
  obtain ⟨K,fk,hk,_⟩ := tubes h D Finset.univ.toList hε
  obtain ⟨J,fj,hj⟩ := few_missing A (K ⊕ T) hε
  refine ⟨(K ⊕ T) ⊕ J, inferInstance, grow (grow hk), ?_, ?_⟩
  · let a := Classical.arbitrary A
    exact ⟨comp (sectionL (fun _ : J => a)) (sectionR (fun _ : K => a))⟩
  · convert hj using 1
    congr 1
    exact Subsingleton.elim _ _

def event (P : (I → Option A) → Y → Prop) (x : I → Option A) (y : Y) : Prop :=
  ∀ a : A, P (filled (fill a x)) y

theorem frequency [Fintype A] [Nonempty A] (h : DHJ A)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ T : Type, ∃ _ : Fintype T, ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧
      ∀ Y : Type, ∀ _ : Fintype Y, ∀ _ : Nonempty Y, ∀ P : (T → Option A) → Y → Prop,
        (∀ x, δ / 2 ≤ dens (P x)) →
        ∃ x, Wild x ∧ θ ≤ dens (event P x) := by
  have hp : 0 < δ/2 := half_pos hδ
  obtain ⟨T,ft,ht⟩ := h ((δ/2)/2) (half_pos hp)
  have hp' : (δ/2)/2 ≤ dens (fun _ : T → A => True) := by
    simp only [dens, bit, ↓reduceIte, av_const]
    linarith
  let _ : Nonempty (Line A T) := ⟨(ht _ hp').choose⟩
  let θ := ((δ/2)/2) / (Fintype.card (Line A T) : ℝ)
  refine ⟨T, ft, min 1 θ, lt_min zero_lt_one (by unfold θ; positivity),
    min_le_left _ _, fun Y fy ny P hP => ?_⟩
  obtain ⟨l,hl⟩ := lines_in_many (fun x y => P (filled x) y) hp ht
    (av_lower (fun x => hP (filled x)))
  exact ⟨l.idxFun, l.proper, (min_le_right _ _).trans hl⟩

theorem monochromate [Fintype A] [Nonempty A] [Fintype I] [Fintype T]
    (X : Cube T A I) {δ θ : ℝ}
    (ht : ∀ Y : Type, ∀ _ : Fintype Y, ∀ _ : Nonempty Y, ∀ P : (T → Option A) → Y → Prop,
        (∀ x, δ / 2 ≤ dens (P x)) →
        ∃ x, Wild x ∧ θ ≤ dens (event P x)) :
    ∃ J : Type, ∃ _ : Fintype J, ∀ Y : Type, ∀ _ : Fintype Y, ∀ _ : Nonempty Y,
    ∀ P : (J → Option A) → Y → Prop, (∀ x, δ / 2 ≤ dens (P x)) →
      ∃ S : Cube I A J, ∀ x, Wild x → θ ≤ dens (event (fun z => P (up S z)) x) := by
  obtain ⟨J,fj,hj⟩ := gr A I
  refine ⟨J,fj,fun Y fy ny P hP => ?_⟩
  let c := fun x => decide (θ ≤ dens (event P x))
  obtain ⟨S,b,hS⟩ := hj c
  have transfer {D : Type} (W : Cube D A J) (x : D → Option A) :
      event P (up W x) = event (fun z => P (up W z)) x := by
    funext y
    simp only [event, fill_up, up_filled]
  obtain ⟨x,hx,hl⟩ := ht Y fy ny (fun z => P (up (comp S X) z)) (fun z => hP _)
  rw [← transfer, up_comp] at hl
  have hb : b = true := (hS _ (up_wild X hx)).symm.trans (decide_eq_true hl)
  refine ⟨S, fun z hz => ?_⟩
  rw [← transfer]
  exact of_decide_eq_true ((hS z hz).trans hb)

end CapHJ101

