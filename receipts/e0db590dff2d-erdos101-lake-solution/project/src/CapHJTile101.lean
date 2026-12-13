import CapHJMulti101
noncomputable section
open Classical Combinatorics
namespace CapHJ101
local instance (priority := 4000) pivotDec (X : Type) : DecidableEq X := fun a b => Classical.propDecidable (a = b)
variable {A B C I J T D X Y : Type}
set_option maxHeartbeats 600000

def insensitive (a : A) (E : (I → Option A) → Prop) : Prop :=
  ∀ x y, fill a x = fill a y → (E x ↔ E y)

def cap (D : Type) [Fintype D] [Fintype B] (f : (I → B) → ℝ) : Prop :=
  ∀ S : Cube D B I, av (fun x => f (S x)) ≤ 0

def mask (E : X → Prop) (f : X → ℝ) (x : X) : ℝ := if E x then f x else 0

theorem mask_bound {f : X → ℝ} (hf : ∀ x, f x ≤ 1) (E : X → Prop) (x : X) :
    mask E f x ≤ bit (E x) := by
  by_cases hx : E x <;> simp [mask, bit, hx, hf x]

theorem av_mask [Fintype X] [Nonempty X] {f : X → ℝ} (hf : ∀ x, f x ≤ 1)
    (E : X → Prop) : av (mask E f) ≤ dens E :=
  av_mono (mask_bound hf E)

theorem av_pay [Fintype X] (f : X → ℝ) (E : X → Prop) (c : ℝ) :
    av (mask E (fun x => f x - c)) = av (mask E f) - c * dens E := by
  have h : mask E (fun x => f x - c) = fun x => mask E f x - c * bit (E x) := by
    funext x
    by_cases hx : E x <;> simp [mask, bit, hx]
  rw [h, av_sub, av_scale]
  rfl

theorem Ins_sub {E : (I → Option A) → Prop} {a : A} (h : insensitive a E)
    (S : Cube D (Option A) I) : insensitive a (fun z => E (S z)) := by
  intro x y hxy
  apply h
  funext i
  simp only [fill, Subspace.apply_def]
  rcases S.idxFun i with c|j
  · rfl
  · exact congrFun hxy j

theorem cap_sub [Fintype D] [Fintype B] {f : (I → B) → ℝ} (h : cap D f)
    (S : Cube J B I) : cap D (fun z => f (S z)) := by
  intro T
  simpa only [comp_apply] using h (comp S T)

theorem present_space [Fintype A] [Fintype I]
    (a : A) (E : (I → Option A) → Prop) (h : insensitive a E)
    (hc : containsOld D E) : contains D E := by
  obtain ⟨S, hs⟩ := hc
  refine ⟨S, fun x => ?_⟩
  apply (Ins_sub h S (filled (fill a x)) x ?_).mp (hs (fill a x))
  funext i
  rfl

theorem sum_on_cube [Fintype I] [Fintype D] [Fintype B]
    (S : Cube D B I) (f : (I → B) → ℝ) :
    (∑ x, mask (fun x => x ∈ Set.range S) f x) = ∑ y, f (S y) := by
  have h : Function.Injective (⇑S) := by
    intro x y hx
    funext d
    obtain ⟨i, hi⟩ := S.proper d
    simpa only [Subspace.apply_def, hi, Sum.elim_inr] using congrFun hx i
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (⇑S))) ?_,
    Finset.sum_image h.injOn]
  · simp [mask]
  · intro x _ hxx
    apply if_neg
    rintro ⟨y,rfl⟩
    exact hxx (Finset.mem_image_of_mem _ (Finset.mem_univ _))

theorem av_penalty [Fintype I] [Fintype D] [Fintype B] [Nonempty B]
    (S : Cube D B I) (f : (I → B) → ℝ) {b : ℝ} (hb : 0 ≤ b) (hc : cap D f) :
    av (mask (fun x => x ∈ Set.range S) (fun x => f x - b)) ≤
      -b * (Fintype.card (I → B) : ℝ)⁻¹ := by
  rw [av_pay]
  have h : av (mask (fun x => x ∈ Set.range S) f) ≤ 0 := by
    unfold av
    rw [sum_on_cube, ← av_card]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (hc S) (by positivity)) (by positivity)
  have t := dens_present (fun x => x ∈ Set.range S) (Set.mem_range_self (f := ⇑S) (Classical.arbitrary (D → B)))
  rw [one_div] at t
  linarith [mul_le_mul_of_nonneg_left t hb]

def through (E : (I ⊕ J → B) → Prop) (S : Cube D B I) (y : J → B) :=
  ∀ z, E (Sum.elim (S z) y)

def outside (E : (I ⊕ J → B) → Prop) (S : Cube D B I) (x : I → B) (y : J → B) :=
  E (Sum.elim x y) ∧ ¬(x ∈ Set.range S ∧ through E S y)

theorem Ins_out {E : (I ⊕ J → Option A) → Prop} {a : A} (h : insensitive a E)
    (S : Cube D (Option A) I) (x : I → Option A) : insensitive a (outside E S x) := by
  intro y y' he
  have u (x' : I → Option A) : E (Sum.elim x' y) ↔ E (Sum.elim x' y') := by
    apply h
    funext j
    rcases j with i|i
    · rfl
    · exact congrFun he i
  unfold outside through
  exact and_congr (u x) (not_congr (and_congr Iff.rfl (forall_congr' fun _ => u _)))

theorem dense_through [Fintype A] [Fintype I] [Fintype J] [Fintype D]
    [Nonempty (Cube D (Option A) I)] {a : A} {b : ℝ} (hb : 0 < b)
    (hi : ∀ P : (I → Option A) → Prop, b / 2 ≤ dens P → containsOld D P)
    (E : (I ⊕ J → Option A) → Prop) (he : insensitive a E) (hm : b ≤ dens E) :
    ∃ S : Cube D (Option A) I, (b / 2) / (Fintype.card (Cube D (Option A) I) : ℝ) ≤
       dens (through E S) := by
  let g := fun y : J → Option A => dens (fun x : I → Option A => E (Sum.elim x y))
  have h : b ≤ av g := by
    unfold dens at hm
    rw [av_dims, av_swap] at hm
    exact hm
  have hn : b / 2 ≤ dens (fun y => b / 2 ≤ g y) :=
    le_trans (by linarith : b / 2 ≤ av g - b / 2)
      (av_threshold g (fun _ => (dens_bounds _).2) (half_pos hb).le)
  have ha (y) (hy : b / 2 ≤ g y) : ∃ S, through E (D := D) S y := by
    have hp := Ins_sub he (sectionL y)
    simp only [sectionL_apply] at hp
    exact present_space a _ hp (hi _ hy)
  obtain ⟨S,hS⟩ := dens_cover (fun y => b / 2 ≤ g y) (through E) ha
  exact ⟨S, (div_le_div_of_nonneg_right hn (by positivity)).trans hS⟩

theorem decomposition [Fintype I] [Fintype J] [Fintype D] [Fintype B] [Nonempty B]
    (S : Cube D B I) (f : (I ⊕ J → B) → ℝ) {b : ℝ} (hb : 0 ≤ b) (hc : cap D f)
    (E : (I ⊕ J → B) → Prop) :
    av (mask E (fun x => f x - b)) ≤
      av (fun x => av (mask (outside E S x) (fun y => f (Sum.elim x y) - b))) +
        (-b * (Fintype.card (I → B) : ℝ)⁻¹) * dens (through E S) := by
  let r := fun x y => mask (outside E S x) (fun y => f (Sum.elim x y) - b) y
  let q := fun x y => if through E S y then mask (fun x => x ∈ Set.range S)
    (fun x => f (Sum.elim x y) - b) x else 0
  have h (x y) : mask E (fun z => f z - b) (Sum.elim x y) = r x y + q x y := by
    by_cases hu : through E S y
    · by_cases hx : x ∈ Set.range S
      · obtain ⟨d,rfl⟩ := hx
        have he : E (Sum.elim (S d) y) := hu d
        simp [r,q,mask,outside,hu,he]
      · simp only [r,q,mask,outside,hu,hx,↓reduceIte,not_false_eq_true,and_true,add_zero]
    · simp [r,q,mask,outside,hu]
  rw [av_dims]
  simp only [h, av_add]
  apply add_le_add le_rfl
  rw [av_swap]
  unfold dens
  rw [← av_scale]
  refine av_mono fun y => ?_
  by_cases hu : through E S y
  · have hh := cap_sub hc (sectionL y)
    simp only [sectionL_apply] at hh
    simp only [hu, ↓reduceIte, bit, mul_one]
    exact av_penalty S _ hb hh
  · simp [hu,bit,av_const]


theorem tileAux [Fintype A] [Fintype I] [Fintype D] [Nonempty (Cube D (Option A) I)]
    {b α : ℝ} (hb : 0 < b)
    (hi : ∀ P : (I → Option A) → Prop, b / 2 ≤ dens P → containsOld D P)
    (ha : α = b * (Fintype.card (I → Option A) : ℝ)⁻¹ *
      ((b / 2) / (Fintype.card (Cube D (Option A) I) : ℝ))) (n : ℕ) :
    ∃ J : Type, ∃ _ : Fintype J, ∀ a : A, ∀ E : (J → Option A) → Prop,
      insensitive a E → ∀ f : (J → Option A) → ℝ, (∀ z, f z ≤ 1) → cap D f →
        av (mask E (fun z => f z - b)) ≤ max b (1 - n * α) := by
  induction n with
  | zero =>
    refine ⟨Unit, inferInstance, fun _ E _ f hf _ => ?_⟩
    exact (av_mask (fun z => (sub_le_self _ hb.le).trans (hf z)) E).trans
      ((dens_bounds E).2.trans (by simp))
  | succ n ih =>
    obtain ⟨J, fj, hj⟩ := ih
    refine ⟨I ⊕ J, inferInstance, fun a E he f hf hc => ?_⟩
    by_cases hm : b ≤ dens E
    · obtain ⟨S,hs⟩ := dense_through hb hi E he hm
      refine (decomposition S f hb.le hc E).trans ?_
      have k : av (fun x => av (mask (outside E S x) (fun y => f (Sum.elim x y) - b))) ≤
          max b (1 - n * α) := by
        refine av_upper fun x => hj a _ (Ins_out he S x) (fun y => f (Sum.elim x y)) (fun _ => hf _) ?_
        simpa only [sectionR_apply] using cap_sub hc (sectionR x)
      have hα : 0 ≤ α := by rw [ha]; positivity
      have hp := mul_le_mul_of_nonneg_left hs
        (show 0 ≤ b * (Fintype.card (I → Option A) : ℝ)⁻¹ by positivity)
      rw [← ha] at hp
      rw [Nat.cast_succ, neg_mul, neg_mul]
      rcases max_choice b (1 - n * α) with h|h
      · rw [h] at k
        exact le_trans (by linarith) (le_max_left _ _)
      · rw [h] at k
        exact le_trans (by linarith) (le_max_right _ _)
    · exact (av_mask (fun z => (sub_le_self _ hb.le).trans (hf z)) E).trans
        ((le_of_not_ge hm).trans (le_max_left _ _))

theorem tile [Fintype A] [Nonempty A] (h : DHJ A) (D : Type) [Fintype D]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ J : Type, ∃ _ : Fintype J, ∀ a : A, ∀ E : (J → Option A) → Prop,
      insensitive a E → ∀ f : (J → Option A) → ℝ, (∀ z, f z ≤ 1) → cap D f →
        av (mask E f) ≤ ε := by
  let b := min (ε/2) 1
  have hb : 0 < b := lt_min (half_pos hε) zero_lt_one
  have hb' : b ≤ 1 := min_le_right _ _
  obtain ⟨I, fi, hi⟩ := old h D (b/2) (half_pos hb)
  have hpos : b/2 ≤ dens (fun _ : I → Option A => True) := by
    simp only [dens,bit,↓reduceIte,av_const]
    linarith
  obtain ⟨S,_⟩ := hi _ hpos
  let _ : Nonempty (Cube D (Option A) I) := ⟨S⟩
  let α := b * (Fintype.card (I → Option A) : ℝ)⁻¹ *
      ((b / 2) / (Fintype.card (Cube D (Option A) I) : ℝ))
  have ha : 0 < α := by unfold α; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / α)
  obtain ⟨J, fj, hj⟩ := tileAux (α := α) hb hi rfl n
  refine ⟨J, fj, fun a E he f hf hc => ?_⟩
  have hp := hj a E he f hf hc
  rw [av_pay, max_eq_left (by linarith [(div_lt_iff₀ ha).mp hn] : 1 - n * α ≤ b)] at hp
  linarith [mul_le_mul_of_nonneg_left (dens_bounds E).2 hb.le,
    show b ≤ ε/2 from min_le_left _ _]

end CapHJ101

