import A0Bridge104

namespace Erdos104.A0
open Finset Erdos104C4 CapScaleVal101 CapVal101 WithZero
variable {F ι : Type} [Field F] {U : ι → Valuation F ℤᵐ⁰} {Z : Finset ι}
noncomputable section

open Erdos104.Poincare
variable {α β : Type} [DecidableEq α] {K : Finset β} {W : Finset α} {support : β → Finset α}
  {P : α → F × F} {C : β → F × F} {γ : ℝ} {m : ι → ℤ}
omit [DecidableEq α] in
theorem int_median (V : Finset α) (f : α → ℤ) :
    ∃ m : ℤ, 2*(V.filter (fun x => m < f x)).card ≤ V.card ∧
              2*(V.filter (fun x => f x < m)).card ≤ V.card := by
  obtain hV|hV := V.eq_empty_or_nonempty
  · exact ⟨0, by simp [hV]⟩
  let U := V.filter fun x => 2*(V.filter (fun y => f x < f y)).card ≤ V.card
  have hU : U.Nonempty := by
    obtain ⟨x,hx,hmax⟩ := V.exists_max_image f hV
    have ht : (V.filter fun y => f x < f y) = ∅ :=
      filter_eq_empty_iff.mpr fun y hy => not_lt.mpr (hmax y hy)
    exact ⟨x, mem_filter.mpr ⟨hx,by simp [ht]⟩⟩
  obtain ⟨x,hx,hmin⟩ := U.exists_min_image f hU
  refine ⟨f x,(mem_filter.mp hx).2,?_⟩
  let L := V.filter fun y => f y < f x
  change 2 * L.card ≤ V.card
  obtain hl|hl := L.eq_empty_or_nonempty
  · simp [hl]
  obtain ⟨z,hz,hmax⟩ := L.exists_max_image f hl
  have sub : (V.filter fun y => f z < f y) ⊆ V.filter (fun y => ¬f y < f x) := by
    intro y hy
    obtain ⟨hy,hyz⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy, fun h => hyz.not_ge (hmax y (mem_filter.mpr ⟨hy,h⟩))⟩
  have hh := card_filter_add_card_filter_not (s:=V) (fun y => f y < f x)
  change L.card + _ = V.card at hh
  by_contra! h
  have hsub := card_le_card sub
  have hzU : z ∈ U := mem_filter.mpr ⟨(mem_filter.mp hz).1,by omega⟩
  exact ((mem_filter.mp hz).2).not_ge (hmin z hzU)


def use (K : Finset β) (support : β → Finset α) : Finset ((_ : β) × α) :=
  K.sigma (fun e => support e)

def axis (U : ι → Valuation F ℤᵐ⁰) (m : ι → ℤ)
    (P : α → F × F) (C : β → F × F) (p : ι) (j : (_ : β) × α) :=
  (place (U p)).ord (jump P C j.1 j.2) - m p

def Median (U : ι → Valuation F ℤᵐ⁰) (m : ι → ℤ)
    (P : α → F × F) (C : β → F × F) (K : Finset β) (support : β → Finset α) :=
  ∀ p, 2*((use K support).filter (fun j => 0 < axis U m P C p j)).card ≤ (use K support).card ∧
    2*((use K support).filter (fun j => axis U m P C p j < 0)).card ≤ (use K support).card

omit [DecidableEq α] in
theorem choose_median (U : ι → Valuation F ℤᵐ⁰) (P : α → F × F)
    (C : β → F × F) (K : Finset β) (support : β → Finset α) :
    ∃ m : ι → ℤ, Median U m P C K support := by
  choose m hm using fun p => int_median (use K support)
    (fun j => (place (U p)).ord (jump P C j.1 j.2))
  exact ⟨m,fun p => by simpa only [axis,sub_pos,sub_neg] using hm p⟩

theorem Median.off (h : Median U m P C K support) (cov : Covers U Z P C K support)
    (D : Design K support W γ) (p : ι) (hp : p∉Z) : m p=0 := by
  have t (j) (hj : j∈use K support) : axis U m P C p j = -m p := by
    obtain ⟨e,x⟩ := mem_sigma.mp hj
    rw [axis,cov j.1 e j.2 x p hp,zero_sub]
  have k : 0 < (use K support).card := by
    obtain ⟨e,he⟩ := D.links
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (support e).card by rw [D.three _ he];decide)
    exact card_pos.mpr ⟨⟨e,v⟩,mem_sigma.mpr ⟨he,hv⟩⟩
  obtain ⟨a,b⟩ := h p
  rcases lt_trichotomy (m p) 0 with u|u|u
  · rw [filter_true_of_mem fun j hj => by rw [t j hj];omega] at a
    omega
  · exact u
  · rw [filter_true_of_mem fun j hj => by rw [t j hj];omega] at b
    omega

def rebase (U : ι → Valuation F ℤᵐ⁰) (m : ι → ℤ) (a : F) (p : ι) :=
  m p - (place (U p)).ord a

theorem rebase_eq (U : ι → Valuation F ℤᵐ⁰) (m : ι → ℤ) {a x : F}
    (ha : a≠0) (hx : x≠0) (p : ι) :
    (place (U p)).ord (x/a) - rebase U m a p = (place (U p)).ord x - m p := by
  have i : (place (U p)).ord a⁻¹ = -(place (U p)).ord a := by simp [ord_place,log_inv]
  rw [div_eq_mul_inv,(place (U p)).prod _ _ hx (inv_ne_zero ha),i,rebase]
  omega

theorem rebase_sum (U : ι → Valuation F ℤᵐ⁰) (Z : Finset ι) (m : ι → ℤ) (a : F) :
    ∑ p ∈ Z, |(rebase U m a p:ℝ)| = radius U Z m a := by
  apply sum_congr rfl
  intro p _
  rw [rebase,Int.cast_sub,abs_sub_comm]
  rfl

omit [DecidableEq α] in
theorem jump_eq (a : F) (o : F × F) (P : α → F × F) (C : β → F × F) (e : β) (v : α) :
    jump (placeAt a o ∘ P) (placeAt a o ∘ C) e v = jump P C e v/a := by
  simp only [jump,Function.comp_apply,placeAt,turn,Prod.fst_sub,sub_sub_sub_cancel_right,sub_div]

omit [DecidableEq α] in
theorem Median.placeAt (h : Median U m P C K support)
    (A : Physical K support W P C) {a : F} (ha : a≠0) (o : F × F) :
    Median U (rebase U m a) (Erdos104.A0.placeAt a o ∘ P) (Erdos104.A0.placeAt a o ∘ C)
      K support := by
  intro p
  have eq (j) (hj : j∈use K support) :
      axis U (rebase U m a) (Erdos104.A0.placeAt a o ∘ P)
        (Erdos104.A0.placeAt a o ∘ C) p j = axis U m P C p j := by
    obtain ⟨e,x⟩ := mem_sigma.mp hj
    rw [axis,axis,jump_eq,rebase_eq U m (x:=jump P C j.1 j.2) ha (A.hit j.1 e j.2 x).nz]
  rw [filter_congr (fun j hj => iff_of_eq (congrArg (0 < ·) (eq j hj))),
    filter_congr (fun j hj => iff_of_eq (congrArg (· < 0) (eq j hj)))]
  exact h p

omit [DecidableEq α] in
theorem scale_rebase (A : Physical K support W P C) (U : ι → Valuation F ℤᵐ⁰)
    (Z : Finset ι) (m : ι → ℤ) {a : F} (ha : a≠0) (o : F × F) :
    scale U Z (rebase U m a) (placeAt a o ∘ P) (placeAt a o ∘ C) K support =
    scale U Z m P C K support := by
  unfold scale total
  congr 1
  apply sum_congr rfl
  intro e he
  apply sum_congr rfl
  intro v hv
  rw [jump_eq]
  apply sum_congr rfl
  intro p _
  unfold ν
  rw [← Int.cast_sub,rebase_eq U m (x:=jump P C e v) ha (A.hit _ he _ hv).nz,Int.cast_sub]

end

end Erdos104.A0

namespace Erdos104.A0
open Finset Erdos104C4 CapScaleVal101 CapVal101 WithZero
variable {F ι : Type} [Field F] {U : ι → Valuation F ℤᵐ⁰} {Z : Finset ι}
noncomputable section

open Erdos104.Poincare
variable {α β : Type} [DecidableEq α] {K : Finset β} {W : Finset α} {support : β → Finset α}
  {P : α → F × F} {C : β → F × F} {γ : ℝ} {m : ι → ℤ}

def sites (pr : Principal U) (P : α → F × F) (C : β → F × F)
    (K : Finset β) (support : β → Finset α) : Finset ι := by
  classical
  exact (use K support).biUnion fun j => pr.domain (jump P C j.1 j.2)

omit [DecidableEq α] in
theorem covers (pr : Principal U) (P : α → F × F) (C : β → F × F)
    (K : Finset β) (support : β → Finset α) :
    Covers U (sites pr P C K support) P C K support := by
  classical
  intro e he v hv p hp
  exact ord_keep pr _ _ (fun h => hp (mem_biUnion.mpr
    ⟨⟨e,v⟩,mem_sigma.mpr ⟨he,hv⟩,h⟩))

omit [DecidableEq α] in
theorem Covers.rebased (h : Covers U Z P C K support) (A : Physical K support W P C)
    {e : β} {v : α} (he : e ∈ K) (hv : v ∈ support e) (o : F × F) :
    let T := placeAt (jump P C e v) o
    Covers U Z (T ∘ P) (T ∘ C) K support := by
  intro T j hj y hy p hp
  have eq := rebase_eq U (fun _ => 0) (a:=jump P C e v) (x:=jump P C j y)
    (A.hit e he v hv).nz (A.hit j hj y hy).nz p
  rw [rebase,h e he v hv p hp,h j hj y hy p hp,sub_zero,sub_zero] at eq
  unfold T
  rw [jump_eq]
  exact eq

theorem Median.extend (h : Median U m P C K support) (cov : Covers U Z P C K support)
    (D : Design K support W γ)
    {Z' : Finset ι} (inc : Z ⊆ Z') :
    scale U Z' m P C K support = scale U Z m P C K support ∧
    ∑ p ∈ Z', |(m p:ℝ)| = ∑ p ∈ Z, |(m p:ℝ)| := by
  have g := h.off cov D
  refine ⟨?_,(sum_subset inc (fun p _ hp => by simp [g p hp])).symm⟩
  unfold scale total
  congr 1
  apply sum_congr rfl
  intro e he
  apply sum_congr rfl
  intro x hx
  symm
  apply sum_subset inc
  intro p _ hp
  simp only [ν,cov e he x hx p hp,g p hp,sub_self,abs_zero]

open Erdos104Valuation
variable [Algebra ℂ F] [Algebra RF F] [IsScalarTower ℂ RF F] [FiniteDimensional RF F]

theorem standard (A : Physical K support W P C) (D : Design K support W γ)
    {x y : α} (hx : x ∈ W) (hy : y ∈ W) (non : ¬∃ c : ℂ, algebraMap ℂ F c=chord (P x) (P y)) :
    let U := functionPlaces F
    let H := budget (functionPrincipal F)
    let Z := sites (functionPrincipal F) P C K support
    ∃ e∈K, ∃ u∈support e, ∃ v∈W, ∃ m,
      let a := jump P C e u
      let T := placeAt a (P v)
      let Q := T ∘ P
      let R := T ∘ C
      let S := scale U Z m Q R K support
      a≠0 ∧ Physical K support W Q R ∧ Median U m Q R K support ∧
        Covers U Z Q R K support ∧
        0<S ∧ 1 ≤ 2 * (factor γ * S) ∧ (∑ p ∈ Z, |(m p:ℝ)|) ≤ S ∧
        (∀ z ∈ W, mass H (Q z) ≤ factor γ * S) ∧
        (∀ j ∈ K, mass H (R j) ≤ 200*(factor γ * S)) := by
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  intro U H Z
  have cov := covers (functionPrincipal F) P C K support
  obtain ⟨m,h⟩ := choose_median U P C K support
  obtain ⟨e,he,u,hu,v,hv,g,t,l,b,q⟩ := normalize A D (functionPrincipal F) cov m
  refine ⟨e,he,u,hu,v,hv,rebase U m (jump P C e u),g,l,
    h.placeAt A g (P v),cov.rebased A he hu (P v),?_⟩
  rw [scale_rebase A U Z m g,rebase_sum]
  exact ⟨(scale_pos A D cov m hx hy non).1,(scale_pos A D cov m hx hy non).2,t,b,q⟩

end

end Erdos104.A0

namespace Erdos104.A0
open Finset Erdos104C4 CapScaleVal101 CapVal101 WithZero
variable {F ι : Type} [Field F] {U : ι → Valuation F ℤᵐ⁰} {Z : Finset ι}
noncomputable section

open Erdos104.Poincare
variable {α β : Type} [DecidableEq α] {K : Finset β} {W : Finset α} {support : β → Finset α}
  {P : α → F × F} {C : β → F × F} {γ : ℝ} {m : ι → ℤ}

open Erdos104Valuation
open scoped Classical

def minor (a j : ℤ) := (0 ≤ j ∧ j < a) ∨ (j < 0 ∧ a ≤ j)

theorem minor_count {a l h : ℤ} (l₀ : l≤0) (h₀ : 0≤h) (lo : l ≤ a) (hi : a ≤ h) :
    ∑ j ∈ Ico l h, (if minor a j then (1:ℝ) else 0) = |(a:ℝ)| := by
  have b : ∑ j ∈ Ico l h, indicator (minor a j) = |a| := by
    rcases le_total 0 a with r|r
    · rw [abs_of_nonneg r,← add_zero a]
      refine Eq.trans ?_ (Erdos104Valuation.mass a 0 l h lo (by omega) hi (by omega))
      apply sum_congr rfl
      intro j _
      unfold indicator score minor
      split_ifs <;> omega
    · rw [abs_of_nonpos r,← zero_add (-a)]
      refine Eq.trans ?_ (Erdos104Valuation.mass 0 (-a) l h l₀ (by omega) h₀ (by omega))
      apply sum_congr rfl
      intro j _
      unfold indicator score minor
      split_ifs <;> omega
  have c := congrArg (fun n : ℤ => (n:ℝ)) b
  simpa only [Int.cast_sum,indicator,Int.cast_ite,Int.cast_one,Int.cast_zero,Int.cast_abs] using c

def nonprimary (U : ι → Valuation F ℤᵐ⁰) (m : ι → ℤ)
    (P : α → F × F) (C : β → F × F) (t : (_ : ι) × ℤ) (j : (_ : β) × α) :=
  minor (axis U m P C t.1 j) t.2

def freq (U : ι → Valuation F ℤᵐ⁰) (m : ι → ℤ) (P : α → F × F) (C : β → F × F)
    (K : Finset β) (support : β → Finset α) (t : (_ : ι) × ℤ) :=
  (((use K support).filter (nonprimary U m P C t)).card : ℝ) / (use K support).card

theorem Design.use_size (D : Design K support W γ) :
    (use K support).card = 3*K.card := by
  rw [use,card_sigma]
  calc
    _ = ∑ _ ∈ K, 3 := sum_congr rfl D.three
    _ = _ := by simp [Nat.mul_comm]

omit [DecidableEq α] in
theorem Median.half (h : Median U m P C K support) (t : (_ : ι) × ℤ) :
    2*((use K support).filter (nonprimary U m P C t)).card ≤ (use K support).card := by
  rcases le_or_gt 0 t.2 with r|r
  · refine le_trans (Nat.mul_le_mul_left 2 (card_le_card ?_)) (h t.1).1
    intro j hj
    obtain ⟨hj,hx⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨hj,?_⟩
    rcases hx with g|g
    · exact lt_of_le_of_lt r g.2
    · exact absurd g.1 (not_lt.mpr r)
  · refine le_trans (Nat.mul_le_mul_left 2 (card_le_card ?_)) (h t.1).2
    intro j hj
    obtain ⟨hj,hx⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨hj,?_⟩
    rcases hx with g|g
    · exact absurd r (not_lt.mpr g.1)
    · exact lt_of_le_of_lt g.2 r

theorem Median.range (h : Median U m P C K support) (D : Design K support W γ)
    (t : (_ : ι) × ℤ) : 0 ≤ freq U m P C K support t ∧ freq U m P C K support t ≤ 1/2 := by
  have pos : (0:ℝ) < (use K support).card := by
    rw [D.use_size]
    exact_mod_cast Nat.mul_pos (by decide : 0<3) (card_pos.mpr D.links)
  refine ⟨by unfold freq;positivity,(div_le_iff₀ pos).mpr ?_⟩
  have b : 2*(((use K support).filter (nonprimary U m P C t)).card:ℝ) ≤ (use K support).card :=
    by exact_mod_cast h.half t
  linarith

structure Ranges (U : ι → Valuation F ℤᵐ⁰) (m : ι → ℤ) (P : α → F × F) (C : β → F × F)
    (K : Finset β) (support : β → Finset α) (Z : Finset ι) (lo hi : ι → ℤ) : Prop where
  zero : ∀ p ∈ Z, lo p ≤ 0 ∧ 0 ≤ hi p
  inside : ∀ p ∈ Z, ∀ j ∈ use K support, lo p ≤ axis U m P C p j ∧ axis U m P C p j ≤ hi p

variable {lo hi : ι → ℤ}

theorem integral (D : Design K support W γ) (r : Ranges U m P C K support Z lo hi) :
    ∑ t ∈ cells Z lo hi, freq U m P C K support t = scale U Z m P C K support := by
  unfold freq
  rw [←sum_div]
  unfold scale
  have e : ((use K support).card:ℝ) = 3*K.card := by exact_mod_cast D.use_size
  rw [e]
  congr 1
  have k : ∀ t, (((use K support).filter (nonprimary U m P C t)).card:ℝ) =
      ∑ j ∈ use K support, (if nonprimary U m P C t j then 1 else 0) := by
    intro t
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  simp_rw [k]
  rw [sum_comm]
  unfold total
  rw [sum_sigma' K (fun e => support e)]
  apply sum_congr rfl
  intro j hj
  rw [cells,sum_sigma]
  apply sum_congr rfl
  intro p hp
  have b := r.inside p hp j hj
  have a := minor_count (r.zero p hp).1 (r.zero p hp).2 b.1 b.2
  unfold ν
  rw [←Int.cast_sub]
  exact a

end

end Erdos104.A0

namespace Erdos104.A0
open Finset Erdos104C4 CapScaleVal101 CapVal101 WithZero
variable {F ι : Type} [Field F] {U : ι → Valuation F ℤᵐ⁰} {Z : Finset ι}
noncomputable section

open Erdos104.Poincare
variable {α β : Type} [DecidableEq α] {K : Finset β} {W : Finset α} {support : β → Finset α}
  {P : α → F × F} {C : β → F × F} {γ : ℝ} {m : ι → ℤ}

open Erdos104Valuation
open scoped Classical

def reach (U : ι → Valuation F ℤᵐ⁰) (m : ι → ℤ) (P : α → F × F) (C : β → F × F)
    (K : Finset β) (support : β → Finset α) (W : Finset α) (p : ι) :=
  (∑ j ∈ use K support, |axis U m P C p j|) +
    Erdos104Valuation.radius U W (Prod.fst ∘ P) (Prod.snd ∘ P) m p

omit [DecidableEq α] in
theorem reach_cover (U : ι → Valuation F ℤᵐ⁰) (m : ι → ℤ) (P : α → F × F) (C : β → F × F)
    (K : Finset β) (support : β → Finset α) (W : Finset α) (Z : Finset ι) :
    let r := reach U m P C K support W
    Ranges U m P C K support Z (fun p => -r p) r ∧
      ∀ p, Erdos104Valuation.radius U W (Prod.fst ∘ P) (Prod.snd ∘ P) m p ≤ r p := by
  let c := Erdos104Valuation.radius U W (Prod.fst ∘ P) (Prod.snd ∘ P) m
  have b (p) : 0 ≤ c p := sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
  intro r
  have h (p) : c p ≤ r p := le_add_of_nonneg_left (sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨⟨fun p _ => ⟨neg_nonpos.mpr ((b p).trans (h p)),(b p).trans (h p)⟩,?_⟩,h⟩
  intro p _ j hj
  exact abs_le.mp ((single_le_sum (f:=fun y => |axis U m P C p y|)
    (fun _ _ => abs_nonneg _) hj).trans (le_add_of_nonneg_right (b p)))

omit [DecidableEq α] in
theorem axis_rules (A : Physical K support W P C) (U : ι → Valuation F ℤᵐ⁰)
    (m : ι → ℤ) (t : (_ : ι) × ℤ) (j : (_ : β) × α) (hj : j ∈ use K support) :
    let z := Sum.elim (Prod.fst ∘ P) (Prod.fst ∘ C)
    let w := Sum.elim (Prod.snd ∘ P) (Prod.snd ∘ C)
    let X := placeName (toFamily U) z (fun t => m t.1+t.2) t
    let Y := placeName (toFamily U) w (fun t => -m t.1-t.2-1) t
    (X (.inl j.2) = X (.inr j.1) ↔ t.2 < axis U m P C t.1 j) ∧
    (Y (.inl j.2) = Y (.inr j.1) ↔ axis U m P C t.1 j ≤ t.2) ∧
    (nonprimary U m P C t j ↔
      (0 ≤ t.2 ∧ X (.inl j.2) = X (.inr j.1)) ∨
      (t.2 < 0 ∧ Y (.inl j.2) = Y (.inr j.1))) := by
  intro z w X Y
  obtain ⟨he,hx⟩ := mem_sigma.mp hj
  have h := A.hit j.1 he j.2 hx
  have h1 := h.nz
  have h2 := right_ne_zero_of_mul_eq_one h
  have f : X (.inl j.2) = X (.inr j.1) ↔ t.2 < axis U m P C t.1 j := by
    unfold X placeName
    rw [valName_eq]
    change ((m t.1+t.2:ℤ):WithTop ℤ) < (toFamily U).value t.1 (jump P C j.1 j.2) ↔ _
    rw [family_at_nonzero U _ (x:=jump P C j.1 j.2) h1,WithTop.coe_lt_coe]
    unfold axis
    omega
  have g : Y (.inl j.2) = Y (.inr j.1) ↔ axis U m P C t.1 j ≤ t.2 := by
    unfold Y placeName
    rw [valName_eq]
    change ((-m t.1-t.2-1:ℤ):WithTop ℤ) < (toFamily U).value t.1 ((P j.2).2 - (C j.1).2) ↔ _
    rw [family_at_nonzero U _ h2,WithTop.coe_lt_coe]
    have q := (place (U t.1)).prod _ _ h1 h2
    unfold unit at h
    rw [h] at q
    have a : (place (U t.1)).ord 1 = 0 := by simp
    rw [a] at q
    unfold axis jump
    omega
  exact ⟨f,g,by rw [f,g];rfl⟩

end

end Erdos104.A0
