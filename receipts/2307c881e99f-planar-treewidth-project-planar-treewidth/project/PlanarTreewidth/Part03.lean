import PlanarTreewidth.Part02

/-!
# Tracking a reference order
-/

set_option linter.unusedSectionVars false

-- Planar.FilterCompare
section
/-!
# Computing a comparison without the full threshold
-/

namespace Planar.Sweep.Local
open Finset Demand Model
variable {α ι : Type} [DecidableEq α] {M F H : Model α Refined}
    {L N P Q S T U W O X Y Z A B J D R G : Finset α} {q : Refined} {c : Colors α}
    {ds : Charges α} {es : Edges α} {perm : Finset α → Prop}
    {d : ι → Finset α} {w : ι → Refined} {i : ι} {a : Atom α} {t : Bool}
open Incidence
variable [DecidableEq ι] {ord fac : List ι} {f g : ι → ℤ} {n : ℕ}
    {b : Boundary ι α} {E : Finset ι} {ρ : ι → Bool} {v : α}
variable {z : Guess ι}

def Within (d : ι → Finset α) (b : Boundary ι α) :=
  ∀ i H K, (b i).2 = some (H,K) → H ⊆ d i ∧ K ⊆ d i

omit [DecidableEq ι] in
lemma Colors.within (c : Colors α) (d : ι → Finset α) : Within d (c.boundary d) := by
  intro i H K h
  by_cases hw : c.omega (d i)
  · rw [c.slot d i hw] at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨inter_subset_left,inter_subset_left⟩
  rw [c.unmarked d i hw] at h
  contradiction

omit [DecidableEq ι] in
lemma charge_bounds (a : Atom α) (X Y : Finset α) :
    -4 ≤ a.charge X Y ∧ a.charge X Y ≤ 4 := by
  cases a with
  | mixed D =>
    have hh : 0 ≤ fee D X Y ∧ fee D X Y ≤ 1 := bit_bounds _
    rw [Atom.charge]; omega
  | slots H K =>
    have hh : 0 ≤ Full.hit H Y ∧ Full.hit H Y ≤ 1 := bit_bounds _
    have ht := bit_bounds (K.Nonempty ∧ K ⊆ X)
    rw [Atom.slots_charge]
    omega

omit [DecidableEq ι] in
lemma slit_empty (h : Within d b) (hi : X ⊆ Y) (hd : Disjoint (d i) Y) :
    ((slit d b E ρ v).atom i).charge X Y = 0 := by
  have hh (A B : Finset α) (ha : A ⊆ d i) (hb : B ⊆ d i) :
      (Atom.slots A B).charge X Y = 0 := by
    have hm := (hd.mono_left hb).mono_right hi
    have he : Held.miss B X = Held.miss B ∅ := by
      simpa only [empty_union] using miss_union_clear hm ∅
    rw [Atom.charge,he,Full.hit_zero (hd.mono_left ha),zero_add,sub_self]
  simp only [slit,slitAtom]
  split
  · exact hh _ _ (empty_subset _) (empty_subset _)
  cases he : (b i).2 with
  | none => exact Held.fee_disjoint (hd.mono_right hi) hd
  | some a =>
    obtain ⟨A,B⟩ := a
    obtain ⟨ha,hb⟩ := h _ _ _ he
    dsimp only
    split
    · exact hh A B ha hb
    exact hh B A hb ha

theorem Guess.Exact.slit_step_cmp [Fintype ι] (hg : z.Exact ord fac n q)
    (h : Within d b) (hi : X ⊆ Y) (hd : Disjoint (d z.mark) Y) :
    let M := (slit d b E ρ v).model (weights ord fac n) perm
    M.step X Y ≠ q ∧ (M.step X Y < z.threshold ord ↔ M.step X Y < q) := by
  intro M
  unfold M
  rw [slit_step,Local.total,weights_code]
  exact hg.cmp _ (fun j _ => charge_bounds _ _ _) (slit_empty h hi hd)

end Planar.Sweep.Local
end

-- Planar.FilterMixed
section
/-!
# Held increments at the old shore
-/

namespace Planar.Sweep.Local
open Finset Demand Model
variable {α ι : Type} [DecidableEq α] {M F H : Model α Refined}
    {L N P Q S T U W O X Y Z A B J D R G : Finset α} {q : Refined} {c : Colors α}
    {ds : Charges α} {es : Edges α} {perm : Finset α → Prop}
    {d : ι → Finset α} {w : ι → Refined} {i : ι} {a : Atom α} {t : Bool}
open Held Full
variable {b : Boundary ι α} {E : Finset ι} {ρ : ι → Bool} {v : α}

lemma changed_anti (hu : ¬ Disjoint D U) (ho : ¬ Disjoint D O)
    (hx : P ⊆ X) :
    heldFee U O D X Y ≤ heldFee U O D P P := by
  simp only [heldFee,hu,ho,or_self,if_false]
  split
  · exact add_le_add (miss_anti _ hx) (miss_anti _ hx)
  exact miss_anti _ hx

lemma changed_zero (hu : ¬ Disjoint D U) (ho : ¬ Disjoint D O)
    (hx : D ⊆ X) :
    heldFee U O D X Y = 0 := by
  simp only [heldFee,hu,ho,or_self,if_false]
  split
  · rw [miss_zero (inter_subset_left.trans hx),miss_zero (inter_subset_left.trans hx),zero_add]
  exact miss_zero hx

lemma mixed_forward (U O D P : Finset α) (hx : P ⊆ X) (hi : X ⊆ Y) :
    heldFee U O D X Y + fee D P P ≤ fee D X Y + heldFee U O D P P := by
  by_cases h : Disjoint D U ∨ Disjoint D O
  · simp [heldFee,h]
  obtain ⟨hu,ho⟩ := not_or.mp h
  by_cases hh : D ⊆ X
  · rw [changed_zero hu ho hh,zero_add]
    exact (held_dominates U O D Subset.rfl).trans
      (le_add_of_nonneg_left (bit_bounds _).1)
  have he : fee D P P ≤ fee D X Y := by
    by_cases hd : Disjoint D P
    · rw [fee_disjoint hd hd]; exact (bit_bounds _).1
    rw [fee_eq_miss hi (fun h => hd (h.mono_right hx)),miss_one hh]
    exact (bit_bounds _).2
  rw [add_comm (fee D X Y)]
  exact add_le_add (changed_anti hu ho hx) he

lemma skip_forward (h : c.omega D ∨ c.tri D) (hx : c.P ⊆ X) (hi : X ⊆ Y) :
    heldFee c.U c.O D X Y ≤ heldFee c.U c.O D c.P c.P := by
  have hu := h.elim c.omega_U And.left
  by_cases ho : Disjoint D c.O
  · have hh := h.resolve_right (fun g => g.2.2 ho)
    have hp := ((c.omega_without_O ho).mp hh).1
    simp only [heldFee,ho,or_true,if_true]
    rw [fee_eq_miss hi (fun h => hp (h.mono_right hx)),fee_eq_miss Subset.rfl hp]
    exact miss_anti _ hx
  exact changed_anti hu ho hx

end Planar.Sweep.Local
end

-- Planar.FilterForward
section
/-!
# Every slit orientation dominates the forward increment
-/

namespace Planar.Sweep.Local
open Finset Demand Model
variable {α ι : Type} [DecidableEq α] {M F H : Model α Refined}
    {L N P Q S T U W O X Y Z A B J D R G : Finset α} {q : Refined} {c : Colors α}
    {ds : Charges α} {es : Edges α} {perm : Finset α → Prop}
    {d : ι → Finset α} {w : ι → Refined} {i : ι} {a : Atom α} {t : Bool}
open Held Full
variable {b : Boundary ι α} {E : Finset ι} {ρ : ι → Bool} {v : α}

lemma marked_formula (hw : c.omega D) (hx : c.P ⊆ X) (hi : X ⊆ Y) :
    heldFee c.U c.O D X Y = miss (D ∩ c.L) X + miss (D ∩ (c.P ∪ c.O)) X := by
  by_cases ho : Disjoint D c.O
  · have hp := ((c.omega_without_O ho).mp hw).1
    have hh : D ∩ (c.P ∪ c.O) ⊆ X := by
      intro a ha
      obtain ⟨hd,h⟩ := mem_inter.mp ha
      exact hx ((mem_union.mp h).resolve_right (disjoint_left.mp ho hd))
    simp only [heldFee,ho,or_true,if_true]
    rw [fee_eq_miss hi (fun h => hp (h.mono_right hx)),miss_zero hh,add_zero]
    apply bit_eq.mpr
    apply not_congr
    rw [cover_subset (c.demand_cover D),and_iff_right hh]
  have hu := c.omega_U hw
  have hj := ((c.omega_with_O ho).mp hw).2
  have hs : D ⊆ c.U ∪ c.O := c.noJ.mpr hj
  simp only [heldFee,hu,ho,hs,or_self,if_true,if_false]
  congr 1
  · apply bit_eq.mpr
    apply not_congr
    constructor
    · intro h a ha
      obtain ⟨hd,ha⟩ := mem_inter.mp ha
      exact h (mem_inter.mpr ⟨hd,mem_union_right _
        ((mem_union.mp ha).resolve_right (disjoint_left.mp hj hd))⟩)
    intro h a ha
    obtain ⟨hd,ha⟩ := mem_inter.mp ha
    exact (mem_union.mp ha).elim (fun ha => hx ha)
      (fun hr => h (mem_inter.mpr ⟨hd,mem_union_left _ hr⟩))
  apply bit_eq.mpr
  apply not_congr
  exact ⟨fun h a ha => (mem_union.mp (mem_inter.mp ha).2).elim (fun ha => hx ha)
    (fun ho => h (mem_inter.mpr ⟨(mem_inter.mp ha).1,ho⟩)),
    fun h => (inter_subset_inter_left (show c.O ⊆ c.P ∪ c.O from subset_union_right)).trans h⟩

theorem SlitRule.increase (h : SlitRule c D a) (hx : c.P ⊆ X) (hi : X ⊆ Y) :
    heldFee c.U c.O D X Y + a.charge c.P c.P ≤
      a.charge X Y + heldFee c.U c.O D c.P c.P := by
  cases h with
  | plain => exact mixed_forward _ _ _ _ hx hi
  | skip he =>
    have hh := skip_forward he hx hi
    have hm := hit_mono ∅ (hx.trans hi)
    have hn := miss_anti ∅ hx
    rw [Atom.charge,Atom.charge,miss_zero (empty_subset X),miss_zero (empty_subset c.P)]
    omega
  | forward he =>
    have hm := hit_mono (D ∩ (c.P ∪ c.O)) (hx.trans hi)
    have hn := miss_anti (D ∩ (c.P ∪ c.O)) hx
    rw [marked_formula he hx hi,marked_formula he Subset.rfl Subset.rfl,Atom.charge,Atom.charge]
    omega
  | backward he =>
    have hm := hit_mono (D ∩ c.L) (hx.trans hi)
    have hn := miss_anti (D ∩ c.L) hx
    rw [marked_formula he hx hi,marked_formula he Subset.rfl Subset.rfl,Atom.charge,Atom.charge]
    omega

theorem slit_increase [Fintype ι] (ex : Expansion ds es d w)
    (h : ∀ i ∈ E, c.omega (d i) ∨ c.tri (d i)) :
    Dominates ((slit d (c.boundary d) E ρ v).model w perm)
      (Held.model ds es perm c.U c.O) c.P c.P L := by
  intro X Y hi _
  rw [price,price,slit_step,slit_step]
  simp only [Held.model,ex.eval]
  exact total_pair ex.nonneg
    (fun i => (slit_rule h i).increase subset_union_right (union_subset_union_left hi))

end Planar.Sweep.Local
end

-- Planar.FilterSafety
section
/-!
# Safety of every choice of rows on a true slit
-/

namespace Planar.Sweep.Local
open Finset Demand Model
variable {α ι : Type} [DecidableEq α] {M F H : Model α Refined}
    {L N P Q S T U W O X Y Z A B J D R G : Finset α} {q : Refined} {c : Colors α}
    {ds : Charges α} {es : Edges α} {perm : Finset α → Prop}
    {d : ι → Finset α} {w : ι → Refined} {i : ι} {a : Atom α} {t : Bool}
open Held Full
variable {b : Boundary ι α} {E : Finset ι} {ρ : ι → Bool} {v : α}
variable [Fintype α] [Fintype ι]

structure SlitBarriers (c : Colors α) (F H : Model α Refined) (q : Refined) (D : Finset α) : Prop where
  inside : c.L ⊆ D
  outer : F.Fixed (F.relative D q) D univ
  add : H.Fixed (H.relative c.P q) c.P (D ∪ c.P)
  remove : F.Fixed (F.relative c.L q) c.L ((D ∩ c.P) ∪ c.L)

theorem slit_safe (ex : Expansion ds es d w)
    (h : ∀ i ∈ E, c.omega (d i) ∨ c.tri (d i))
    (hp : ∀ ⦃X Y⦄, X ⊆ Y → perm Y → perm X)
    (hb : SlitBarriers c (refined ds es perm) (Held.model ds es perm c.U c.O) q D) :
    ((slit d (c.boundary d) E ρ v).model w perm).Fixed (· < q) ∅ univ := by
  let a := slit d (c.boundary d) E ρ v
  let M := a.model w perm
  have hm := a.laws ex.nonneg (show 0 ≤ a.credit from le_rfl) hp
  have hf := refined_laws ds es hp
  have hh := Held.model_laws ds es hp c.U c.O
  have hz := a.zero w perm
  intro hg
  have he : univ \ D ⊆ Dᶜ := fun _ h => mem_compl.mpr (mem_sdiff.mp h).2
  have h₁ := (slit_exterior ex h hb.inside).clip_empty hg hz hm hf rfl he
    disjoint_compl_left (hb.outer.restrict (subset_univ _))
  rw [univ_inter] at h₁
  have hd : Disjoint (D \ c.P) c.P := disjoint_sdiff_self_left
  have h₂ := (slit_increase ex h).clip_empty h₁ hz hm hh rfl Subset.rfl hd
    (hb.add.restrict (union_subset_union_left sdiff_subset))
  exact deletion_transfer hf (show M.permit = (refined ds es perm).permit from rfl) hz
    (fun _ _ hi hy => slit_delete ex h hi hy) hb.remove h₂

end Planar.Sweep.Local
end

-- Planar.SweepReadClip
section
/-!
# Strict clipping of a signed least gain

A least gain in an enlarged interval cannot use any extra sites if
the hypothetical comparison base is fixed at the relative cap. A
nonempty extra selection yields a strictly lower unsigned step price,
so the signed list comparison remains strict as well.
-/

namespace Planar.Sweep.Model

open Finset

variable {α R J : Type*} [DecidableEq α] [LinearOrder R] [LinearOrder J]
  {F : Model α R} {M : Model α J} {π : J → R}
  {S T U X Y W B N : Finset α} {p q : List (Step α)}

omit [LinearOrder J] in
theorem Passage.last_outside (hp : M.Passage S T p) (hs : S ⊆ B) (ht : ¬ T ⊆ B) :
    ∃ a ∈ p, ¬ a.2 ⊆ B := by
  induction hp with
  | nil => exact (ht hs).elim
  | @cons s x t l _ _ _ ih =>
    by_cases h : x ⊆ B
    · obtain ⟨a,ha,hh⟩ := ih h ht
      exact ⟨a,List.mem_cons_of_mem _ ha,hh⟩
    · exact ⟨_,List.mem_cons_self ..,h⟩

theorem LeastGain.restrict (h : M.LeastGain S N T p) (hu : U ⊆ N) (ht : T ⊆ U) :
    M.LeastGain S U T p :=
  ⟨h.passage,ht,h.target,fun _ _ h' => h.best (h'.trans hu)⟩

variable [AddCommGroup R] [IsOrderedAddMonoid R] {k : R}

theorem LeastGain.keep (h : M.LeastGain S N T p) (href : M.Refines F π)
    (hl : F.Laws) (hs : F.Separates S N) (hsb : S ⊆ B)
    (hsep : F.Separates B (N ∪ B)) (hf : F.Fixed (F.relative B k) B (N ∪ B))
    (hb : M.Under ((F.relative S k) ∘ π) p) : T ⊆ B := by
  by_contra ht
  have hc := hf.comparison hl hsb
  have hd := href.departure hs h.upper h.departure
  have hb' := (href.under h.passage).mp hb
  obtain ⟨W,q,r,he,hq⟩ := hc.clip hl hd.passage hb' h.upper hd.saving
  obtain ⟨U,hu,hr⟩ := (show F.Passage S T (q ++ r) from he ▸ hd.passage).split
  have hW : W ⊆ N := (hq.passage.endpoint hu).symm ▸ hr.subset.trans h.upper
  have hpass := (hq.projected hl hsb (under_append.mp (he ▸ hb')).1).1
  apply h.best (inter_subset_left.trans hW) (href.lt hq.saving) (href.passage.mpr hpass)
  apply Better.of_drop (h.passage.last_outside hsb ht)
  intro e he'
  obtain ⟨a,ha,_,rfl⟩ := mem_project.mp he'
  have hap : a ∈ p := by rw [he]; exact List.mem_append_left _ ha
  obtain ⟨_,hxy,hy,_⟩ := hd.passage.mem hap
  by_cases hn : a.2 ⊆ B
  · left
    rw [inter_eq_left.mpr hn,inter_eq_left.mpr (hxy.1.trans hn)]
    exact ⟨hap,not_not.mpr hn⟩
  · right
    have hu' := hy.trans h.upper
    have hpos : 0 < (F.extraModel B).price (a.2 \ B) := by
      refine lt_of_le_of_ne (hc.nonneg hu' (hq.extra _ ha)) ?_
      intro hz
      have hh : B ⊂ (a.2 \ B) ∪ B := by
        rw [sdiff_union_self_eq_union]
        exact ⟨subset_union_right,fun h => hn (subset_union_left.trans h)⟩
      exact hsep Subset.rfl hh (union_subset_union_left (sdiff_subset.trans hu'))
        (sub_eq_zero.mp hz.symm).symm
    exact ⟨a,hap,hn,href.key_lt (inter_subset_inter_right hxy.1) hxy.1 (hq.strict _ ha hpos)⟩

end Planar.Sweep.Model
end

-- Planar.SweepReadExpand
section
/-!
# Invariance of a least gain under enlargement

An affordable least gain stays least when the extra sites pass the
fixedness comparison. The repeated form uses the parent free set,
the complement of an anchor and the complement of an opposite shore.
-/

namespace Planar.Sweep.Model

open Finset

variable {α R J : Type*} [DecidableEq α] [LinearOrder R] [LinearOrder J]
  [AddCommGroup R] [IsOrderedAddMonoid R]
  {F : Model α R} {M : Model α J} {π : J → R}
  {S T U X Y W B C D N : Finset α} {p q : List (Step α)} {k β : R}

theorem LeastGain.expand (h : M.LeastGain S U T p) (href : M.Refines F π)
    (hl : F.Laws) (hs : F.Separates S N) (hk : M.SeparateKeys S N)
    (hu : U ⊆ N) (hsb : S ⊆ B) (hbu : N ∩ B ⊆ U)
    (hsep : F.Separates B (N ∪ B)) (hf : F.Fixed (F.relative B k) B (N ∪ B))
    (hb : M.Under ((F.relative S k) ∘ π) p) : M.LeastGain S N T p := by
  have hg : M.Gain ((F.relative S k) ∘ π) S N :=
    ⟨T,h.upper.trans hu,⟨p,h.passage,hb⟩,h.target⟩
  obtain ⟨W,q,hq⟩ := hg.exists_least
  have hb' := hq.under hk (href.downward relative_downward) (h.upper.trans hu) h.target
    ⟨p,h.passage,hb⟩
  have hh := hq.keep href hl hs hsb hsep hf hb'
  have hw : W ⊆ U := (subset_inter hq.upper hh).trans hbu
  obtain ⟨rfl,rfl⟩ := h.unique (hq.restrict hu hw) (hk.restrict Subset.rfl hu)
  exact hq

omit [DecidableEq α] [LinearOrder J] in
theorem under_relative (F : Model α R) (S : Finset α)
    (h : M.Under ((· < β) ∘ π) p) :
    M.Under ((F.relative S (β - F.price S)) ∘ π) p :=
  fun _ ha => (sub_lt_sub_iff_right _).mpr (h _ ha)

theorem LeastGain.expand_three (h : M.LeastGain S U T p) (href : M.Refines F π)
    (hl : F.Laws) (hs : F.Separates S N) (hk : M.SeparateKeys S N)
    (hu : U ⊆ N) (hu' : U ⊆ D ∩ B ∩ C) (hsmall : N ∩ D ∩ B ∩ C ⊆ U)
    (hsep : ∀ X, F.Separates X (N ∪ X))
    (hd : F.Fixed (F.relative D k) D (N ∪ D))
    (hb : F.Fixed (F.relative B k) B (N ∩ D ∪ B))
    (hc : F.Fixed (F.relative C k) C (N ∩ D ∩ B ∪ C))
    (hp : M.Under ((F.relative S k) ∘ π) p) : M.LeastGain S N T p := by
  have h₁ := subset_inter_iff.mp hu'
  have h₂ := subset_inter_iff.mp h₁.1
  have hsu := h.passage.subset.trans h.upper
  have hsmall' : N ∩ D ∩ B ⊆ N := inter_subset_left.trans inter_subset_left
  have hq := h.expand href hl (hs.restrict Subset.rfl hsmall') (hk.restrict Subset.rfl hsmall')
    (subset_inter (subset_inter hu h₂.1) h₂.2) (hsu.trans h₁.2) hsmall
    ((hsep C).restrict Subset.rfl (union_subset_union_left hsmall')) hc hp
  have hr := hq.expand href hl (hs.restrict Subset.rfl inter_subset_left)
    (hk.restrict Subset.rfl inter_subset_left) inter_subset_left (hsu.trans h₂.2) Subset.rfl
    ((hsep B).restrict Subset.rfl (union_subset_union_left inter_subset_left)) hb hp
  exact hr.expand href hl hs hk inter_subset_left (hsu.trans h₂.1) Subset.rfl (hsep D) hd hp

end Planar.Sweep.Model
end

-- Planar.SweepPressure
section
/-!
# Exterior pressure

Pressure on E is fixedness against additions at its complement. For a
symmetric model this is equivalent to the original definition using
relative deletion prices on E. Enlarging the exterior is then exactly
three applications of the clipping lemma.
-/

namespace Planar.Sweep.Model

open Finset

variable {α K : Type*} [DecidableEq α] [Fintype α] [LinearOrder K]
  [AddCommGroup K] {M : Model α K}
  {S T U V W X Y Z L N A O D E : Finset α} {p q r : List (Step α)}
  {h β : K} {cap : K → Prop}

def Pressure (M : Model α K) (E : Finset α) (h : K) :=
  M.Fixed (M.relative Eᶜ h) Eᶜ univ

/-- Step and state prices for selections in the exterior. -/
def pressureModel (M : Model α K) (E : Finset α) : Model α K where
  permit := M.permit
  step X Y := M.step (E \ Y) (E \ X) - M.price E

omit [Fintype α] [LinearOrder K] in
@[simp] theorem pressure_empty : (M.pressureModel E).price ∅ = 0 := by
  simp [price, pressureModel]

omit [LinearOrder K] in
theorem StepSymmetric.pressure_step (hs : M.StepSymmetric) (E : Finset α) (hxy : X ⊆ Y) :
    (M.pressureModel E).step X Y = M.step (X ∪ Eᶜ) (Y ∪ Eᶜ) - M.price Eᶜ := by
  rw [← hs (union_subset_union_left (t := Eᶜ) hxy), hs.states E, compl_union, compl_union,
    compl_compl, inter_comm Yᶜ, inter_comm Xᶜ, ← sdiff_eq_inter_compl, ← sdiff_eq_inter_compl]
  rfl

omit [LinearOrder K] in
theorem StepSymmetric.pressure_price (hs : M.StepSymmetric) (E X : Finset α) :
    (M.pressureModel E).price X = M.price (X ∪ Eᶜ) - M.price Eᶜ :=
  hs.pressure_step E Subset.rfl

omit [LinearOrder K] [AddCommGroup K] in
theorem StepSymmetric.reaches_same (hs : M.StepSymmetric) :
    M.reverse.Reaches cap S T ↔ M.Reaches cap S T := by
  constructor
  · intro hr
    apply hr.transfer (F := M) (fun _ hp => hp)
    intro X Y _ hxy _ hb
    rwa [← hs hxy.1]
  · intro hr
    apply hr.transfer (F := M.reverse) (fun _ hp => hp)
    intro X Y _ hxy _ hb
    change cap (M.step Yᶜ Xᶜ)
    rwa [hs hxy.1]

omit [AddCommGroup K] in
theorem StepSymmetric.fixed_same (hs : M.StepSymmetric) :
    M.reverse.Fixed cap S T ↔ M.Fixed cap S T := by
  have he (U : Finset α) : M.reverse.price U = M.price U := hs.states U
  simp only [Fixed, Gain, hs.reaches_same, he]

theorem Pressure.lower (hp : M.Pressure E h) {h' : K} (hh : h' ≤ h) :
    M.Pressure E h' := Fixed.lower hp hh

variable [IsOrderedAddMonoid K]

/-- Equivalence with sequences of selections starting at the empty set
and using the chapter's relative deletion prices. -/
theorem pressure_iff (hs : M.StepSymmetric) (hl : M.Laws) :
    M.Pressure E h ↔ (M.pressureModel E).Fixed (· < h) ∅ E := by
  constructor
  · intro hp
    rintro ⟨U, _, hr, hlt⟩
    have hr' : (M.extraModel Eᶜ).Reaches (· < h) ∅ U := by
      apply hr.transfer (F := M.extraModel Eᶜ) (fun _ h => h)
      intro X Y _ hxy _ hb
      rw [hs.pressure_step E hxy.1] at hb
      exact hb
    have hg := hr'.liftExtras hl
    rw [empty_union] at hg
    rw [hs.pressure_price, pressure_empty] at hlt
    exact hp ⟨_, subset_univ _, hg, sub_neg.mp hlt⟩
  · intro hf
    rintro ⟨U, _, ⟨p, hp, hb⟩, hlt⟩
    have hq := hp.diff hl Eᶜ
    rw [sdiff_self] at hq
    have hsub : U \ Eᶜ ⊆ E := fun _ hx => notMem_compl.mp (mem_sdiff.mp hx).2
    apply hf
    refine ⟨_, hsub, ⟨_, hq.transfer (fun _ h => h), ?_⟩, ?_⟩
    · intro e he
      obtain ⟨a, ha, _, rfl⟩ := mem_project.mp he
      obtain ⟨hx, hxy, _, _⟩ := hp.mem ha
      have hsub' : a.1 \ Eᶜ ⊆ a.2 \ Eᶜ :=
        fun _ h => mem_sdiff.mpr ⟨hxy.1 (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩
      change (M.pressureModel E).step (a.1 \ Eᶜ) (a.2 \ Eᶜ) < h
      rw [hs.pressure_step E hsub', sdiff_union_of_subset hx, sdiff_union_of_subset (hx.trans hxy.1)]
      exact hb _ ha
    · rw [pressure_empty, hs.pressure_price, sdiff_union_of_subset hp.subset]
      exact sub_neg.mpr hlt

/-- Opposite fixedness assumptions inside [L,N] protect the enlarged
exterior outside [X,W]. -/
theorem Pressure.enlarge (hp : M.Pressure (N \ L)ᶜ h) (hl : M.Laws)
    (hx : L ⊆ X) (hw : W ⊆ N)
    (hout : M.Fixed (M.relative Xᶜ h) Xᶜ Lᶜ)
    (hin : M.Fixed (M.relative W h) W N) : M.Pressure (W \ X)ᶜ h := by
  unfold Pressure at hp ⊢
  rw [compl_compl] at hp ⊢
  have hdw : W \ X ⊆ N \ L := by
    intro a ha
    obtain ⟨ha, han⟩ := mem_sdiff.mp ha
    exact mem_sdiff.mpr ⟨hw ha, fun h => han (hx h)⟩
  have hn : (N \ L) ∩ W ⊆ Lᶜ := by
    intro a ha
    exact mem_compl.mpr (mem_sdiff.mp (mem_inter.mp ha).1).2
  exact hp.enlarge hl (subset_univ _) (subset_univ _) hdw
    (hin.restrict (union_subset sdiff_subset hw))
    (hout.restrict (union_subset hn (compl_subset_compl.mpr hx)))

omit [IsOrderedAddMonoid K] in
/-- Immutable sites are unavailable in every movement. -/
theorem pressure_immutable (ha : ∀ B, M.permit B → B ⊆ D) (h : K) :
    M.Pressure Dᶜ h := by
  unfold Pressure
  rw [compl_compl]
  rintro ⟨T, _, ⟨p, hp, _⟩, hlt⟩
  cases hp with
  | nil => exact lt_irrefl _ hlt
  | cons hxy hb _ =>
    apply hxy.2
    intro a ha'
    by_contra hn
    exact hn (ha _ hb (mem_sdiff.mpr ⟨ha', hn⟩))

end Planar.Sweep.Model
end

-- Planar.SweepInvariant
section
/-!
# Propagation of pressure

The invariant is quantified over every supported position at the cap.
Projecting any passage to its minimum then includes substitute passages.
We prove the root and the child rule, with both orientations of the
parent. No relation between auxiliary orders in different branches is
required.
-/

namespace Planar.Sweep.Model

open Finset

variable {α R K : Type*} [DecidableEq α] [Fintype α] [LinearOrder R]
  [AddCommGroup R] {F : Model α R}
  {S T U V W X Y Z L N A O D E : Finset α} {p q r : List (Step α)}
  {h β : R}

def Invariant (F : Model α R) (L N : Finset α) (β : R) : Prop :=
  ∀ ⦃U⦄, U ⊆ N → F.Supported (· < β) L U → F.Pressure (N \ U)ᶜ (β - F.price U)

variable [IsOrderedAddMonoid R]

theorem invariant_root (hl : F.Laws) (hs : F.Symmetric)
    (ha : ∀ B, F.permit B → B ⊆ N \ L) (β : R) : F.Invariant L N β := by
  intro U hu hm
  have hn : F.MinOn N N N :=
    ⟨Subset.rfl, Subset.rfl, fun _ hx hx' => (congrArg F.price (hx.antisymm hx')).le⟩
  exact (pressure_immutable ha _).enlarge hl hm.1.subset Subset.rfl
    (hs.minOn hm.2).fixed hn.fixed

theorem Invariant.at_min (hi : F.Invariant L N β) (hl : F.Laws)
    (ht : T ⊆ N) (hr : F.Reaches (· < β) L T) (hm : F.MinOn L T U) :
    F.Pressure (N \ U)ᶜ (β - F.price U) :=
  hi (hm.upper.trans ht) (hr.support hl (downward_lt _) hm)

theorem Invariant.interval (hi : F.Invariant L N β) (hl : F.Laws)
    (hr : F.Reaches (· < β) L X) (hx : X ⊆ W) (hw : W ⊆ N)
    (hh : h ≤ β - F.price X)
    (hout : F.Fixed (F.relative Xᶜ h) Xᶜ Lᶜ)
    (hin : F.Fixed (F.relative W h) W N) : F.Pressure (W \ X)ᶜ h := by
  obtain ⟨U, hm⟩ := F.exists_minOn hr.subset
  have hp := hi.at_min hl (hx.trans hw) hr hm
  exact (hp.lower (hh.trans (sub_le_sub le_rfl hm.le_right))).enlarge hl hm.upper hw
    (hout.restrict (compl_subset_compl.mpr hm.lower)) hin

variable [LinearOrder K] {M : Model α K} {π : K → R} {k : K} {e : Step α}

omit [Fintype α] [IsOrderedAddMonoid R] [AddCommGroup R] in
theorem Refines.parent_reaches (href : M.Refines F π) (hk : π k < β)
    (hr : M.Reaches (· < k) X W) : F.Reaches (· < β) X W :=
  href.reaches.mp (hr.weaken (fun _ hx => (href.mono (le_of_lt hx)).trans_lt hk))

omit [Fintype α] in
theorem Refines.relative_fixed (href : M.Refines F π) (hf : M.Fixed (· < k) X N)
    (hh : h ≤ π k - F.price X) : F.Fixed (F.relative X h) X N := by
  rintro ⟨U, hu, hr, hlt⟩
  apply href.fixed_cap hf
  refine ⟨U, hu, hr.weaken ?_, hlt⟩
  intro y hy
  exact (sub_lt_sub_iff_right (F.price X)).mp (lt_of_lt_of_le hy hh)

theorem Refines.outward_fixed (href : M.Refines F π) (hs : F.StepSymmetric)
    (hf : M.reverse.Fixed (· < k) Xᶜ Lᶜ) (hh : h ≤ π k - F.price X) :
    F.Fixed (F.relative Xᶜ h) Xᶜ Lᶜ := by
  apply hs.fixed_same.mp
  rw [← hs.states X] at hh
  have hp : F.reverse.price Xᶜ = F.price Xᶜ := hs.states _
  have hh' : h ≤ π k - F.reverse.price Xᶜ := by rwa [hp]
  have hfixed := href.reverse.relative_fixed hf hh'
  have he : F.reverse.relative Xᶜ h = F.relative Xᶜ h := by
    funext y
    rw [relative, hp, relative]
  rwa [he] at hfixed

/-- Pressure on a child interval read in the parent's original direction. -/
theorem Invariant.forward (hi : F.Invariant L N β)
    (ha : M.Anchor L S A Z X k p) (he : M.Earlier X W S A N k)
    (hl : F.Laws) (hs : F.StepSymmetric) (href : M.Refines F π)
    (hk : π k < β) (hr : F.Reaches (· < β) L X) (hn : A ⊆ N)
    (hh : h ≤ π k - F.price W) : F.Pressure (W \ X)ᶜ h := by
  have hle := href.le (ha.min.from_self.le he.before.subset he.min.upper)
  have hh' := hh.trans (sub_le_sub (le_refl (π k)) hle)
  exact hi.interval hl hr he.before.subset (he.min.upper.trans hn)
    (hh'.trans (sub_le_sub hk.le le_rfl))
    (href.outward_fixed hs ha.fixed hh') (href.relative_fixed he.fixed hh)

/-- In reversed coordinates the earlier gap in the original direction is
the complement of W. It is reachable after inserting the auxiliary passage. -/
theorem Invariant.backward (hi : F.Invariant Nᶜ Lᶜ β)
    (ha : M.Anchor L S A Z X k p) (he : M.Earlier X W S A N k)
    (hl : F.Laws) (hs : F.StepSymmetric) (href : M.Refines F π)
    (hk : π k < β) (hr : F.Reaches (· < β) Nᶜ Sᶜ)
    (hh : h ≤ π k - F.price W) : F.Pressure (W \ X)ᶜ h := by
  have hle := href.le (ha.min.from_self.le he.before.subset he.min.upper)
  have hh' := hh.trans (sub_le_sub (le_refl (π k)) hle)
  have hr' := hr.trans (hs.reaches (href.parent_reaches hk he.middle))
  have hb : h ≤ β - F.price Wᶜ := by
    rw [hs.states]
    exact hh.trans (sub_le_sub hk.le le_rfl)
  have hf : F.Fixed (F.relative Wᶜᶜ h) Wᶜᶜ Nᶜᶜ := by
    rw [compl_compl, compl_compl]
    exact href.relative_fixed he.fixed hh
  have hp := hi.interval hl hr' (compl_subset_compl.mpr he.before.subset)
    (compl_subset_compl.mpr ha.subsets.1) hb hf (href.outward_fixed hs ha.fixed hh')
  rwa [rev_movement] at hp

variable [AddCommGroup K] [IsOrderedAddMonoid K]

/-- Every supported child position inherits pressure, including positions
reached by substitute passages. Either orientation of the parent suffices. -/
theorem Anchor.child_invariant (ha : M.Anchor L S e.1 Z X (M.key e) p)
    (ho : M.FixedOpt L N (p ++ q ++ e :: r))
    (hq : M.Passage S e.1 q) (ht : M.Passage e.1 N (e :: r))
    (hl : M.Laws) (hf : F.Laws) (hs : F.Separates L N) (href : M.Refines F π)
    (hsym : F.StepSymmetric) (hd : Disjoint S O) (hk : π (M.key e) < β)
    (hparent : (F.Invariant L N β ∧ F.Reaches (· < β) L X) ∨
      (F.Invariant Nᶜ Lᶜ β ∧ F.Reaches (· < β) Nᶜ Sᶜ)) :
    F.Invariant (child O S) (child O X) (F.reset O S (π (M.key e))) := by
  intro U hu hm
  obtain ⟨W, hx, hw, hchild, he, hh, _⟩ :=
    ha.child_earlier ho hq ht hl hf hs href hsym hd hm hu
  rw [hchild, child_diff hx (hd.mono_left hw)]
  rw [hchild] at hh
  rcases hparent with ⟨hi, hr⟩ | ⟨hi, hr⟩
  · exact hi.forward ha he hf hsym href hk hr ht.subset hh
  · exact hi.backward ha he hf hsym href hk hr hh

end Planar.Sweep.Model
end

-- Planar.SweepReadCompare
section
/-!
# The three comparisons for a capped auxiliary gain

The true upper end in deletion coordinates is the intersection of
the three comparison bases. The guessed upper end removes only the
sites supplied by exit data and the pinned sites.
-/

namespace Planar.Sweep.Model

open Finset

variable {α R J : Type*} [DecidableEq α] [LinearOrder R] [LinearOrder J]
  [AddCommGroup R] [IsOrderedAddMonoid R]
  {F : Model α R} {M : Model α J} {π : J → R}
  {S T U X Y W B C D N : Finset α} {p q : List (Step α)} {k β : R}

variable [Fintype α] {L A O Z : Finset α}

theorem LeastGain.read (h : M.LeastGain S (child O X) T p)
    (href : M.Refines F π) (hl : F.Laws) (hk : M.SeparateKeys S (A \ Z))
    (ha : child O X ⊆ A) (hz : Z ⊆ O) (hd : child O X ⊆ D)
    (hd' : D ⊆ Lᶜ) (hx : L ⊆ X)
    (hsep : ∀ B, F.Separates B (A ∪ B))
    (hf : F.Pressure Dᶜ (β - F.price S))
    (hu : F.Fixed (F.relative Xᶜ (β - F.price S)) Xᶜ Lᶜ)
    (hv : F.Fixed (F.relative Oᶜ (β - F.price S)) Oᶜ (D ∩ (O \ Z) ∪ Oᶜ))
    (hp : M.Under ((· < β) ∘ π) p) : M.LeastGain S (A \ Z) T p := by
  have h₁ : child O X ⊆ Xᶜ := compl_subset_compl.mpr subset_union_left
  have h₂ : child O X ⊆ Oᶜ := compl_subset_compl.mpr subset_union_right
  have hs : F.Separates S (A \ Z) :=
    (hsep S).restrict Subset.rfl (sdiff_subset.trans subset_union_left)
  have he : child O X ⊆ A \ Z := fun _ h =>
    mem_sdiff.mpr ⟨ha h,fun hh => mem_compl.mp (h₂ h) (hz hh)⟩
  have he' : A \ Z ∩ D ∩ Xᶜ ∩ Oᶜ ⊆ child O X := by
    rw [child,compl_union]
    exact inter_subset_inter inter_subset_right Subset.rfl
  unfold Pressure at hf
  rw [compl_compl] at hf
  refine h.expand_three href hl hs hk he (subset_inter (subset_inter hd h₁) h₂) he'
    (fun B => (hsep B).restrict Subset.rfl (union_subset_union_left sdiff_subset))
    (hf.restrict (subset_univ _))
    (hu.restrict (union_subset (inter_subset_right.trans hd') (compl_subset_compl.mpr hx)))
    (hv.restrict (union_subset ?_ subset_union_right)) (under_relative _ _ hp)
  intro x h'
  obtain ⟨h₃,h₄⟩ := mem_inter.mp (mem_inter.mp h').1
  by_cases ho : x ∈ O
  · exact mem_union_left _ (mem_inter.mpr ⟨h₄,mem_sdiff.mpr ⟨ho,(mem_sdiff.mp h₃).2⟩⟩)
  · exact mem_union_right _ (mem_compl.mpr ho)

end Planar.Sweep.Model
end

-- Planar.SweepComponent
section
/-!
# Components and ordinary-edge witnesses

The ordinary graph is the same list of pairs used for the perturbation.
A component is a nonempty connected set with no edge to the remaining
sites of its shore. Connectivity uses the cut characterization in
SweepDemandGroup.
-/

namespace Planar.Sweep

open Finset Demand

variable {α : Type*} [DecidableEq α] {es : Edges α}
  {X Y S O D A B C W U V : Finset α} {e : α × α}

def Links (es : Edges α) (A B : Finset α) : Prop :=
  ∃ e ∈ es, (e.1 ∈ A ∧ e.2 ∈ B) ∨ (e.2 ∈ A ∧ e.1 ∈ B)

structure Component (es : Edges α) (D X : Finset α) : Prop where
  nonempty : D.Nonempty
  subset : D ⊆ X
  connected : Spans es D
  closed : ¬ Links es D (X \ D)

section
omit [DecidableEq α]

theorem Links.mono (h : Links es A B) (ha : A ⊆ X) (hb : B ⊆ Y) : Links es X Y := by
  obtain ⟨e, he, h⟩ := h
  exact ⟨e, he, h.imp (fun h => ⟨ha h.1, hb h.2⟩) (fun h => ⟨ha h.1, hb h.2⟩)⟩

theorem Links.symm (h : Links es A B) : Links es B A := by
  obtain ⟨e, he, h⟩ := h
  exact ⟨e, he, h.symm.imp And.symm And.symm⟩

theorem Links.nonempty_left (h : Links es A B) : A.Nonempty := by
  obtain ⟨e, _, h | h⟩ := h
  · exact ⟨_, h.1⟩
  · exact ⟨_, h.1⟩

end

theorem Links.union_right (h : Links es A (B ∪ C)) : Links es A B ∨ Links es A C := by
  obtain ⟨e, he, h | h⟩ := h
  · rcases mem_union.mp h.2 with hb | hc
    · exact .inl ⟨e, he, .inl ⟨h.1,hb⟩⟩
    · exact .inr ⟨e, he, .inl ⟨h.1,hc⟩⟩
  · rcases mem_union.mp h.2 with hb | hc
    · exact .inl ⟨e, he, .inr ⟨h.1,hb⟩⟩
    · exact .inr ⟨e, he, .inr ⟨h.1,hc⟩⟩

theorem Links.witness (h : Links es A B) (hd : Disjoint A B) :
    ∃ e ∈ es, {e.1, e.2} ⊆ A ∪ B ∧ Split {e.1, e.2} A := by
  obtain ⟨e, he, h⟩ := h
  refine ⟨e, he, ?_, ?_⟩
  · intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact h.elim (fun h => mem_union_left _ h.1) (fun h => mem_union_right _ h.2)
    · rw [mem_singleton.mp ha]
      exact h.elim (fun h => mem_union_right _ h.2) (fun h => mem_union_left _ h.1)
  · rw [split_pair]
    intro hh
    rcases h with h | h
    · exact disjoint_left.mp hd (hh.mp h.1) h.2
    · exact disjoint_left.mp hd (hh.mpr h.1) h.2

theorem Links.of_split (he : e ∈ es) (hx : {e.1,e.2} ⊆ X) (hs : Split {e.1,e.2} D) :
    Links es D (X \ D) := by
  rw [split_pair] at hs
  have h₁ := hx (mem_insert_self ..)
  have h₂ := hx (mem_insert_of_mem (mem_singleton_self _))
  refine ⟨e, he, ?_⟩
  by_cases h : e.1 ∈ D
  · exact .inl ⟨h, mem_sdiff.mpr ⟨h₂, fun h' => hs (iff_of_true h h')⟩⟩
  · have h' : e.2 ∈ D := by
      by_contra hn
      exact hs (iff_of_false h hn)
    exact .inr ⟨h', mem_sdiff.mpr ⟨h₁,h⟩⟩

theorem Spans.edge (he : e ∈ es) : Spans es {e.1,e.2} := by
  intro C hc hn
  obtain ⟨a, ha⟩ := hn
  obtain ⟨b, hb, hb'⟩ := exists_of_ssubset hc
  exact ⟨e,he,Subset.rfl,⟨a,hc.1 ha,ha⟩,b,hb,hb'⟩

theorem spans_univ [Fintype α] (hc : Connects es) : Spans es univ := by
  intro C hC hn
  obtain ⟨a,ha⟩ := hn
  obtain ⟨b,_,hb⟩ := exists_of_ssubset hC
  by_contra h
  have he : ∀ e ∈ es, e.1 ∈ C ↔ e.2 ∈ C := by
    intro e he
    by_contra hn
    exact h ⟨e,he,subset_univ _,(split_pair ..).mpr hn⟩
  exact hb ((hc (· ∈ C) he a b).mp ha)

theorem Spans.split_edge (hc : Spans es D) (hs : Split D X) :
    ∃ e ∈ es, {e.1,e.2} ⊆ D ∧ Split {e.1,e.2} X := by
  by_contra hn
  exact hc.no_split Subset.rfl hn hs

theorem Spans.trapped (hc : Spans es A) (ha : A ⊆ X)
    (hn : ¬ Links es D (X \ D)) (hit : ∃ a ∈ A, a ∈ D) : A ⊆ D := by
  by_contra h
  obtain ⟨e, he, hsub, hs⟩ := hc.split_edge ⟨hit, not_subset.mp h⟩
  exact hn (Links.of_split he (hsub.trans ha) hs)

/-- If deleting D creates a split on A, an earlier constant demand
must already have crossed the whole old shore X. -/
theorem Component.erase_alternative (h : Component es D X) (hc : Spans es A)
    (hs : Split A (Y \ D)) : Split A Y ∨ (Split A X ∧ ¬ A ⊆ X) := by
  obtain ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ := hs
  obtain ⟨hay, had⟩ := mem_sdiff.mp ha'
  by_cases hby : b ∈ Y
  · have hbd : b ∈ D := by
      by_contra hn
      exact hb' (mem_sdiff.mpr ⟨hby,hn⟩)
    have hnx : ¬ A ⊆ X := fun hax =>
      had (hc.trapped hax h.closed ⟨b,hb,hbd⟩ ha)
    exact .inr ⟨⟨⟨b,hb,h.subset hbd⟩, not_subset.mp hnx⟩, hnx⟩
  · exact .inl ⟨⟨a,ha,hay⟩,b,hb,hby⟩

theorem Component.erase_split (h : Component es D X) (hc : Spans es A)
    (hy : Y ⊆ X) (hs : Split A (Y \ D)) : Split A Y := by
  rcases h.erase_alternative hc hs with h' | h'
  · exact h'
  · obtain ⟨a,ha,ha'⟩ := hs.1
    exact ⟨⟨a,ha,(mem_sdiff.mp ha').1⟩,
      not_subset.mp (fun h => h'.2 (h.trans hy))⟩

theorem Component.erase_fee (h : Component es D X) (hc : Spans es A)
    (hu : U ⊆ X) (hv : V ⊆ X) : fee A (U \ D) (V \ D) ≤ fee A U V :=
  bit_mono (fun hs => hs.imp (h.erase_split hc hu) (h.erase_split hc hv))

theorem Component.replacement_fee (h : Component es D X) (hc : Spans es A) (Y : Finset α) :
    fee A (X \ D) (Y \ D) ≤ fee A X Y ∧ fee A (Y \ D) Y ≤ fee A X Y := by
  have hy : Split A (Y \ D) → Pays A X Y := fun hs =>
    (h.erase_alternative hc hs).elim Or.inr (fun hs => Or.inl hs.1)
  exact ⟨bit_mono (fun hs => hs.elim (fun h' => Or.inl (h.erase_split hc Subset.rfl h')) hy),
    bit_mono (fun hs => hs.elim hy Or.inr)⟩

end Planar.Sweep
end

-- Planar.SweepEraseCost
section
/-!
# The cost of erasing an old component

Every changed earlier step loses an ordinary edge. The two replacement
steps each lose an edge as well, at opposite sides of the movement.
No assumption on the positivity of a face charge is needed.
-/

namespace Planar.Sweep

open Finset Demand

variable {α : Type*} [DecidableEq α] {es : Edges α}
  {ds : Charges α} {p : Finset α → Prop} {l : List α} {s : Bool}
  {X Y S O D A B C W U V P Q : Finset α} {e : α × α}

theorem refined_le_of_spans (p : Finset α → Prop) (hd : ∀ d ∈ ds, Spans es d.1)
    (h : ∀ E, Spans es E → fee E U V ≤ fee E X Y) :
    (refined ds es p).step U V ≤ (refined ds es p).step X Y :=
  lex_le (cost_le_of_mem (fun d hd' => h d.1 (hd d hd')))
    (place_le (l := es) (r := 16) (by decide) (fun _ he => h _ (.edge he)))

theorem signed_lt_of_loss (p : Finset α → Prop) (l : List α) (s : Bool)
    (hd : ∀ d ∈ ds, Spans es d.1)
    (h : ∀ E, Spans es E → fee E U V ≤ fee E X Y)
    (he : ∃ e ∈ es, fee {e.1,e.2} U V < fee {e.1,e.2} X Y) :
    (make ds es p l s).step U V < (make ds es p l s).step X Y := by
  have hlt : (refined ds es p).step U V < (refined ds es p).step X Y :=
    lex_lt (cost_le_of_mem (fun d hd' => h d.1 (hd d hd')))
      (place_lt (l := es) (r := 16) (by decide) (fun _ he => h _ (.edge he)) he)
  exact Prod.Lex.toLex_lt_toLex.mpr (.inl hlt)

theorem fee_lost (ha : ¬ Pays A U V) (hb : Pays A X Y) : fee A U V < fee A X Y := by
  simp [fee, bit, ha, hb]

theorem fee_lost_future (hu : U ⊆ V) (hd : Disjoint A V) (hb : Pays A X Y) :
    fee A U V < fee A X Y := by
  apply fee_lost _ hb
  rintro (h | h)
  · obtain ⟨a,ha,ha'⟩ := h.1
    exact disjoint_left.mp hd ha (hu ha')
  · obtain ⟨a,ha,ha'⟩ := h.1
    exact disjoint_left.mp hd ha ha'

theorem fee_lost_old (hu : U ⊆ V) (hd : A ⊆ U) (hb : Pays A X Y) :
    fee A U V < fee A X Y := by
  apply fee_lost _ hb
  rintro (h | h)
  · obtain ⟨a,ha,ha'⟩ := h.2
    exact ha' (hd ha)
  · obtain ⟨a,ha,ha'⟩ := h.2
    exact ha' (hu (hd ha))

variable [Fintype α]

/-- A path inside the component need not be chosen. Either its whole
vertex set has moved, or the partial set already splits an internal edge. -/
theorem Component.future_loss (h : Component es D X) (hxy : X ⊆ Y)
    (hf : Links es D Yᶜ) (hq : Q ⊆ Y) (hh : ¬ Disjoint Q D) :
    ∃ e ∈ es, Split {e.1,e.2} Q ∧ Disjoint {e.1,e.2} (Y \ D) := by
  by_cases hd : D ⊆ Q
  · have hdy : Disjoint D Yᶜ := disjoint_left.mpr fun _ h' hy =>
      mem_compl.mp hy (hxy (h.subset h'))
    obtain ⟨e,he,hsub,⟨a,ha,ha'⟩,b,hb,hb'⟩ := hf.witness hdy
    have hby := mem_compl.mp ((mem_union.mp (hsub hb)).resolve_left hb')
    refine ⟨e,he,⟨⟨a,ha,hd ha'⟩,b,hb,fun h => hby (hq h)⟩, ?_⟩
    refine disjoint_left.mpr ?_
    intro v hv h'
    obtain ⟨hy,hn⟩ := mem_sdiff.mp h'
    exact mem_compl.mp ((mem_union.mp (hsub hv)).resolve_left hn) hy
  · obtain ⟨a,ha,ha'⟩ := not_disjoint_iff.mp hh
    obtain ⟨e,he,hsub,hs⟩ := h.connected.split_edge ⟨⟨a,ha',ha⟩, not_subset.mp hd⟩
    exact ⟨e,he,hs,disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 (hsub h)⟩

theorem Component.earlier_lt (h : Component es D X) (hxy : X ⊆ Y)
    (hf : Links es D Yᶜ) (hd : ∀ d ∈ ds, Spans es d.1)
    (hpq : P ⊆ Q) (hq : Q ⊆ X) (hh : ¬ Disjoint Q D) :
    (make ds es p l s).step (P \ D) (Q \ D) < (make ds es p l s).step P Q := by
  apply signed_lt_of_loss _ _ _ hd (fun _ hc => h.erase_fee hc (hpq.trans hq) hq)
  obtain ⟨e,he,hs,hdis⟩ := h.future_loss hxy hf (hq.trans hxy) hh
  exact ⟨e,he,fee_lost_future (sdiff_subset_sdiff hpq Subset.rfl)
    (hdis.mono_right (sdiff_subset_sdiff (hq.trans hxy) Subset.rfl)) (.inr hs)⟩

/-- Cost comparison for the step moving B before D and the step moving
D after B. -/
theorem Component.replacement_lt (h : Component es D X) (hxy : X ⊆ Y)
    (hf : Links es D Yᶜ) (hb : Links es (Y \ X) (X \ D))
    (hd : ∀ d ∈ ds, Spans es d.1) :
    (make ds es p l s).step (X \ D) (Y \ D) < (make ds es p l s).step X Y ∧
    (make ds es p l s).step (Y \ D) Y < (make ds es p l s).step X Y := by
  constructor
  · apply signed_lt_of_loss _ _ _ hd (fun _ hc => (h.replacement_fee hc Y).1)
    have hh : ¬ Disjoint Y D := by
      obtain ⟨a,ha⟩ := h.nonempty
      exact fun he => disjoint_left.mp he (hxy (h.subset ha)) ha
    obtain ⟨e,he,hs,hdis⟩ := h.future_loss hxy hf Subset.rfl hh
    exact ⟨e,he,fee_lost_future (sdiff_subset_sdiff hxy Subset.rfl) hdis (.inr hs)⟩
  · apply signed_lt_of_loss _ _ _ hd (fun _ hc => (h.replacement_fee hc Y).2)
    have hh : Disjoint (Y \ X) (X \ D) :=
      disjoint_left.mpr fun _ hy hx => (mem_sdiff.mp hy).2 (mem_sdiff.mp hx).1
    obtain ⟨e,he,hsub,⟨a,ha,ha'⟩,b,hb,hb'⟩ := hb.witness hh
    have hold : {e.1,e.2} ⊆ Y \ D := hsub.trans (union_subset
      (sdiff_subset_sdiff Subset.rfl h.subset) (sdiff_subset_sdiff hxy Subset.rfl))
    have hbx := (mem_sdiff.mp ((mem_union.mp (hsub hb)).resolve_left hb')).1
    have hs : Split {e.1,e.2} X := ⟨⟨b,hb,hbx⟩,a,ha,(mem_sdiff.mp ha').2⟩
    exact ⟨e,he,fee_lost_old sdiff_subset hold (.inl hs)⟩

theorem Component.closed_after (h : Component es D X) (hf : ¬ Links es D Yᶜ) :
    ¬ Links es D ((Y \ X)ᶜ \ D) := by
  intro he
  have hu : (Y \ X)ᶜ \ D ⊆ (X \ D) ∪ Yᶜ := by
    intro a ha
    obtain ⟨ha, han⟩ := mem_sdiff.mp ha
    by_cases hx : a ∈ X
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,han⟩)
    · exact mem_union_right _ (mem_compl.mpr
        (fun hy => mem_compl.mp ha (mem_sdiff.mpr ⟨hy,hx⟩)))
  exact (he.mono Subset.rfl hu).union_right.elim h.closed hf

/-- If all available exits enter the next group, filling the component
into this group creates no new mixed charge. -/
theorem Component.fill_split (h : Component es D X) (hf : ¬ Links es D Yᶜ)
    (hc : Spans es A) (hs : Split A ((Y \ X) ∪ D)) : Split A (Y \ X) := by
  by_contra hn
  have hd := hs.union.resolve_left hn
  obtain ⟨b,hb,hb'⟩ := hs.2
  have hsub : A ⊆ (Y \ X)ᶜ := by
    intro a ha
    exact mem_compl.mpr (fun hat => hn ⟨⟨a,ha,hat⟩,b,hb,(notMem_union.mp hb').1⟩)
  have haa := hc.trapped hsub (h.closed_after hf) hd.1
  obtain ⟨a,ha,ha'⟩ := hd.2
  exact ha' (haa ha)

theorem Component.fill_le (h : Component es D X) (hf : ¬ Links es D Yᶜ)
    (hd : ∀ d ∈ ds, Spans es d.1) :
    (refined ds es p).price ((Y \ X) ∪ D) ≤ (refined ds es p).price (Y \ X) := by
  apply refined_le_of_spans _ hd
  intro A hc
  rw [fee_state, fee_state]
  exact bit_mono (h.fill_split hf hc)

end Planar.Sweep
end

-- Planar.SweepErasure
section
/-!
# Erasure of an allowed old component

An old component in the free interval can be erased from the past and
moved after the next group. If it has no future exit, we instead fill it
into the next moving group. The latter uses precisely the filling
condition supplied by the marked-mask rules.
-/

namespace Planar.Sweep

open Finset Demand

variable {α K : Type*} [DecidableEq α] {es : Edges α}
  {ds : Charges α} {p : Finset α → Prop} {l : List α} {s : Bool}
  {X Y S O D A B C W U V P Q L N : Finset α} {q r t : List (Step α)}

def erasePast (D : Finset α) (q : List (Step α)) (X Y : Finset α) :=
  project (· \ D) q ++ [(X \ D, Y \ D), (Y \ D,Y)]

theorem erase_passage [LinearOrder K] [AddCommGroup K] {M : Model α K}
    (hq : M.Passage L X q) (hl : M.Laws) (hd : D ⊆ X) (hfree : Disjoint D L)
    (hne : D.Nonempty) (hperm : M.permit D) (hxy : X ⊂ Y) (hp : M.permit (Y \ X)) :
    M.Passage L Y (erasePast D q X Y) := by
  have hq' := hq.diff hl D
  rw [sdiff_eq_self_of_disjoint hfree.symm] at hq'
  have h₁ : X \ D ⊂ Y \ D := by
    refine ⟨sdiff_subset_sdiff hxy.1 Subset.rfl, ?_⟩
    intro h
    obtain ⟨a, ha, ha'⟩ := exists_of_ssubset hxy
    exact ha' (mem_sdiff.mp (h (mem_sdiff.mpr ⟨ha,fun h => ha' (hd h)⟩))).1
  have h₂ : M.permit (Y \ (Y \ D)) := by rwa [Finset.sdiff_sdiff_eq_self (hd.trans hxy.1)]
  exact hq'.append (.cons h₁ (hl.hered (diff_move_subset ..) hp)
    (.single (Finset.sdiff_ssubset (hd.trans hxy.1) hne) h₂))

variable [Fintype α]

theorem Component.erase_better (h : Component es D X) (hxy : X ⊆ Y)
    (hf : Links es D Yᶜ) (hb : Links es (Y \ X) (X \ D))
    (hd : ∀ d ∈ ds, Spans es d.1) (hq : (make ds es p l s).Passage L X q) :
    (make ds es p l s).Better (erasePast D q X Y) (q ++ [(X,Y)]) := by
  obtain ⟨v,hv⟩ := h.nonempty
  have hhit : ¬ Disjoint Y D := fun he => disjoint_left.mp he (hxy (h.subset hv)) hv
  have he : (X,Y) ∈ q ++ [(X,Y)] := List.mem_append_right _ (List.mem_cons_self ..)
  apply Model.Better.of_drop (P := fun a => ¬ Disjoint a.2 D) ⟨(X,Y),he,hhit⟩
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨b, hb', _, rfl⟩ := mem_project.mp ha
    obtain ⟨_, hxy', hy, _⟩ := hq.mem hb'
    have hmem : b ∈ q ++ [(X,Y)] := List.mem_append_left _ hb'
    by_cases hdis : Disjoint b.2 D
    · left
      rw [sdiff_eq_self_of_disjoint hdis, sdiff_eq_self_of_disjoint (hdis.mono_left hxy'.1)]
      exact ⟨hmem, fun hn => hn hdis⟩
    · exact .inr ⟨b, hmem, hdis, h.earlier_lt hxy hf hd hxy'.1 hy hdis⟩
  · have hlt := h.replacement_lt (p := p) (l := l) (s := s) hxy hf hb hd
    right
    refine ⟨(X,Y), he, hhit, ?_⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hlt.1
    · rw [List.mem_singleton.mp ha]
      exact hlt.2

/-- Only the no-future-exit case uses the filling condition. All other
ingredients are expressed using the ordinary graph and the actual prices. -/
theorem signed_erasure (ho : (make ds es p l s).FixedOpt L N t) (he : (X,Y) ∈ t)
    (hp : ∀ ⦃B C⦄, B ⊆ C → p C → p B) (hc : Connects es)
    (hd : ∀ d ∈ ds, Spans es d.1) (h : Component es D X)
    (hfree : D ⊆ N \ L) (hpD : p D)
    (hfill : ¬ Links es D Yᶜ → p ((Y \ X) ∪ D)) :
    ¬ Links es (Y \ X) (X \ D) := by
  intro hb
  obtain ⟨hlx, hxy, hyn, hpB⟩ := ho.passage.mem he
  change X ⊂ Y at hxy
  change L ⊆ X at hlx
  change Y ⊆ N at hyn
  by_cases hf : Links es D Yᶜ
  · obtain ⟨q, r, rfl, hq, hr⟩ := ho.passage.split_step he
    have hnew := erase_passage hq (make_laws ds es hp l s) h.subset
      (subset_sdiff.mp hfree).2 h.nonempty hpD hxy hpB
    have hold := hq.append (Model.Passage.single hxy hpB)
    have hbetter := h.erase_better hxy.1 hf hb hd hq
    apply ho.best Subset.rfl rfl (hnew.append hr)
    simpa only [List.append_assoc, List.singleton_append] using
      hbetter.append_right (hold.disjoint hr)
  · obtain ⟨a,ha⟩ := hb.symm.nonempty_left
    have hpin : a ∉ (Y \ X) ∪ D := by
      intro h'
      rcases mem_union.mp h' with hy | ha'
      · exact (mem_sdiff.mp hy).2 (mem_sdiff.mp ha).1
      · exact (mem_sdiff.mp ha).2 ha'
    have hstr : Y \ X ⊂ (Y \ X) ∪ D := by
      obtain ⟨b,hb⟩ := h.nonempty
      exact ⟨subset_union_left, fun h' =>
        (mem_sdiff.mp (h' (mem_union_right _ hb))).2 (h.subset hb)⟩
    have hfree' := union_subset (sdiff_subset_sdiff hyn hlx) hfree
    have hlt := signed_group_min ho he hp hc ⟨a,hpin⟩ hstr hfree' (hfill hf)
    exact hlt.not_ge (h.fill_le hf hd)

end Planar.Sweep
end

-- Planar.SweepMarked
section
/-!
# Permission in a marked search

Each connected component may have its own cover in the original free
domain. Taking a further subset preserves the test. The characterization
for connected groups can always use a connected cover.
-/

namespace Planar.Sweep

open Finset Demand

variable {α : Type*} [DecidableEq α] {es : Edges α}
  {ds : Charges α} {X Y S O D A B C W U V P Q L N : Finset α}
  {masks : Finset α → Prop} {c : ℤ}

theorem spans_singleton (es : Edges α) (a : α) : Spans es {a} := by
  intro C hc hn
  obtain ⟨b,hb⟩ := hn
  have he := mem_singleton.mp (hc.1 hb)
  subst b
  exact (hc.2 (singleton_subset_iff.mpr hb)).elim

theorem Spans.of_split_test
    (h : ∀ X, Split B X → ∃ e ∈ es, {e.1,e.2} ⊆ B ∧ Split {e.1,e.2} X) :
    Spans es B := by
  intro C hc hn
  obtain ⟨a,ha⟩ := hn
  exact h C ⟨⟨a,hc.1 ha,ha⟩, not_subset.mp hc.2⟩

theorem Spans.union_overlap (ha : Spans es A) (hb : Spans es B)
    (hh : ¬ Disjoint A B) : Spans es (A ∪ B) := by
  obtain ⟨v,hva,hvb⟩ := not_disjoint_iff.mp hh
  apply of_split_test
  intro X hx
  have hsplit : Split A X ∨ Split B X := by
    obtain ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ := hx
    by_cases h : v ∈ X
    · rcases mem_union.mp hb with hb | hb
      · exact .inl ⟨⟨v,hva,h⟩, b,hb,hb'⟩
      · exact .inr ⟨⟨v,hvb,h⟩, b,hb,hb'⟩
    · rcases mem_union.mp ha with ha | ha
      · exact .inl ⟨⟨a,ha,ha'⟩, v,hva,h⟩
      · exact .inr ⟨⟨a,ha,ha'⟩, v,hvb,h⟩
  rcases hsplit with h | h
  · obtain ⟨e,he,hsub,hs⟩ := ha.split_edge h
    exact ⟨e,he,hsub.trans subset_union_left,hs⟩
  · obtain ⟨e,he,hsub,hs⟩ := hb.split_edge h
    exact ⟨e,he,hsub.trans subset_union_right,hs⟩

theorem Spans.component (hb : Spans es B) (hn : B.Nonempty) (hx : B ⊆ X) :
    ∃ D, Component es D X ∧ B ⊆ D := by
  classical
  obtain ⟨D,hd,hm⟩ := exists_max_image ((Icc B X).filter (Spans es)) card
    ⟨B, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hx⟩,hb⟩⟩
  obtain ⟨hd,hsp⟩ := mem_filter.mp hd
  obtain ⟨hbD,hDx⟩ := mem_Icc.mp hd
  refine ⟨D, ⟨hn.mono hbD, hDx, hsp, ?_⟩,hbD⟩
  intro he
  have hdis : Disjoint D (X \ D) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  obtain ⟨e,he,he',⟨a,ha,ha'⟩,b,hb,hb'⟩ := he.witness hdis
  have hover : ¬ Disjoint D {e.1,e.2} := fun h => disjoint_left.mp h ha' ha
  have hsp' := hsp.union_overlap (Spans.edge he) hover
  have hstr : D ⊂ D ∪ {e.1,e.2} := ⟨subset_union_left, fun h => hb' (h (mem_union_right _ hb))⟩
  apply (card_lt_card hstr).not_ge
  apply hm
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Subset.trans hbD subset_union_left,
    union_subset hDx (he'.trans (union_subset hDx sdiff_subset))⟩,hsp'⟩

theorem Component.self (h : Component es D X) : Component es D D := by
  refine ⟨h.nonempty, Subset.rfl, h.connected, ?_⟩
  intro he
  obtain ⟨a,ha⟩ := he.symm.nonempty_left
  exact (mem_sdiff.mp ha).2 (mem_sdiff.mp ha).1

theorem Component.restrict (h : Component es D X) (hd : D ⊆ Y) (hy : Y ⊆ X) :
    Component es D Y :=
  ⟨h.nonempty,hd,h.connected,
    fun he => h.closed (he.mono Subset.rfl (sdiff_subset_sdiff hy Subset.rfl))⟩

theorem Component.split (h : Component es D X) (ha : Spans es A) (hs : Split A D) :
    Split A X := by
  obtain ⟨a,ha',ha''⟩ := hs.1
  refine ⟨⟨a,ha',h.subset ha''⟩,not_subset.mp ?_⟩
  intro hx
  obtain ⟨b,hb,hb'⟩ := hs.2
  exact hb' (ha.trapped hx h.closed hs.1 hb)

theorem Component.cost_le (h : Component es D X) (hd : ∀ d ∈ ds, Spans es d.1) :
    cost ds D D ≤ cost ds X X := by
  apply cost_le_of_mem
  intro d he
  rw [fee_state,fee_state]
  exact bit_mono (h.split (hd d he))

/-- The mask predicate lists the marked upper masks. Several demands may
charge the same support. -/
def Direct (ds : Charges α) (masks : Finset α → Prop) (c : ℤ) (B : Finset α) :=
  cost ds B B ≤ c ∧ ∃ U, masks U ∧ B ⊆ U

def Permitted (es : Edges α) (ds : Charges α) (masks : Finset α → Prop)
    (c : ℤ) (A B : Finset α) :=
  ∀ ⦃D⦄, Component es D B → ∃ U, D ⊆ U ∧ U ⊆ A ∧ Direct ds masks c U

theorem Direct.restrict (h : Direct ds masks c B) (hx : X ⊆ B) (hcost : cost ds X X ≤ cost ds B B) :
    Direct ds masks c X := by
  obtain ⟨hc,U,hu,hb⟩ := h
  exact ⟨hcost.trans hc,U,hu,hx.trans hb⟩

theorem Direct.component (h : Direct ds masks c B) (hd : ∀ d ∈ ds, Spans es d.1)
    (hx : Component es X B) : Direct ds masks c X :=
  h.restrict hx.subset (hx.cost_le hd)

theorem Direct.permits (h : Direct ds masks c B) (ha : B ⊆ A) (hx : X ⊆ B) :
    Permitted es ds masks c A X :=
  fun _ hc => ⟨B,hc.subset.trans hx,ha,h⟩

theorem Permitted.hered (h : Permitted es ds masks c A B) (hx : X ⊆ B) :
    Permitted es ds masks c A X := by
  intro D hd
  obtain ⟨C,hc,hsub⟩ := hd.connected.component hd.nonempty (hd.subset.trans hx)
  obtain ⟨U,hu,ha,hd'⟩ := h hc
  exact ⟨U,hsub.trans hu,ha,hd'⟩

theorem Permitted.free (h : Permitted es ds masks c A B) : B ⊆ A := by
  intro a ha
  obtain ⟨D,hd,had⟩ := (spans_singleton es a).component (singleton_nonempty a)
    (singleton_subset_iff.mpr ha)
  obtain ⟨U,hu,hua,_⟩ := h hd
  exact hua (hu (had (mem_singleton_self _)))

theorem Permitted.cover (h : Permitted es ds masks c A B) (hn : B.Nonempty)
    (hb : Spans es B) : ∃ U, B ⊆ U ∧ U ⊆ A ∧ Direct ds masks c U :=
  h ⟨hn,Subset.rfl,hb,by
    intro he
    obtain ⟨a,ha⟩ := he.symm.nonempty_left
    exact (mem_sdiff.mp ha).2 (mem_sdiff.mp ha).1⟩

theorem Permitted.connected_cover (h : Permitted es ds masks c A B)
    (hd : ∀ d ∈ ds, Spans es d.1) (hn : B.Nonempty) (hb : Spans es B) :
    ∃ U, B ⊆ U ∧ U ⊆ A ∧ Direct ds masks c U ∧ Spans es U := by
  obtain ⟨V,hV,hva,hdir⟩ := h.cover hn hb
  obtain ⟨U,hu,hbu⟩ := hb.component hn hV
  exact ⟨U,hbu,hu.subset.trans hva,hdir.component hd hu,hu.connected⟩

theorem Component.permitted_iff (h : Component es B A) (hd : ∀ d ∈ ds, Spans es d.1) :
    Permitted es ds masks c A B ↔ Direct ds masks c B := by
  constructor
  · intro hp
    obtain ⟨U,hu,hua,hdir⟩ := hp h.self
    exact hdir.component hd (h.restrict hu hua)
  · exact fun hdir => hdir.permits h.subset Subset.rfl

end Planar.Sweep
end

-- Planar.SweepMarkedFill
section
/-!
# Filling direct covers

This is the use of the initialization and filling lemma in the erasure
proof. A cover of a connected movement can be chosen connected. Any
exterior component of the cover that meets the old component is then
trapped inside it, so is low and lies in the same marked upper mask.
-/

namespace Planar.Sweep

open Finset Demand

variable {α : Type*} [DecidableEq α] [Fintype α] {es : Edges α}
  {ds : Charges α} {l : List α} {s : Bool} {q : List (Step α)}
  {X Y S O D A B C W U V E H P Q L N : Finset α}
  {masks : Finset α → Prop} {c : ℤ}

/-- The filling conclusion from the closure rules in §5, stated without
an enumeration of all components. -/
def Filling (es : Edges α) (ds : Charges α) (masks : Finset α → Prop) (c : ℤ) :=
  ∀ ⦃E C : Finset α⦄, E.Nonempty → Spans es E → Direct ds masks c E → E ⊆ C →
    (∀ ⦃H⦄, Component es H Eᶜ → (H ⊆ C ∧ Direct ds masks c H) ∨ Disjoint H C) →
      Direct ds masks c C

theorem Component.exterior_cost (h : Component es H Eᶜ)
    (hd : ∀ d ∈ ds, Spans es d.1) : cost ds H H ≤ cost ds E E := by
  simpa only [cost_reverse] using h.cost_le hd

theorem Component.exterior_disjoint (h : Component es H Eᶜ) : Disjoint H E :=
  disjoint_left.mpr fun _ ha => mem_compl.mp (h.subset ha)

theorem Filling.permits_union (hf : Filling es ds masks c)
    (hd : ∀ d ∈ ds, Spans es d.1)
    (hpB : Permitted es ds masks c A B) (hnB : B.Nonempty) (hb : Spans es B)
    (hpD : Permitted es ds masks c A D) (hnD : D.Nonempty) (hd' : Spans es D)
    (hclosed : ¬ Links es D (Bᶜ \ D)) :
    Permitted es ds masks c A (B ∪ D) := by
  obtain ⟨E,hbe,hea,hdir,hsp⟩ := hpB.connected_cover hd hnB hb
  obtain ⟨U,hdu,_,_,V,hmask,huv⟩ := hpD.cover hnD hd'
  have hdir' : Direct ds masks c (E ∪ D) := by
    apply hf (hnB.mono hbe) hsp hdir subset_union_left
    intro H hh
    by_cases h : Disjoint H D
    · exact .inr (disjoint_union_right.mpr ⟨hh.exterior_disjoint,h⟩)
    obtain ⟨a,ha,ha'⟩ := not_disjoint_iff.mp h
    have hsub := hh.connected.trapped
      (hh.subset.trans (compl_subset_compl.mpr hbe)) hclosed ⟨a,ha,ha'⟩
    exact .inl ⟨hsub.trans subset_union_right,
      (hh.exterior_cost hd).trans hdir.1, V, hmask, (hsub.trans hdu).trans huv⟩
  exact hdir'.permits (union_subset hea hpD.free) (union_subset_union hbe Subset.rfl)

/-- Erasure for marked permission in either time direction. The only
marking-specific premise is the filling property of direct covers. -/
theorem marked_erasure
    (ho : (make ds es (Permitted es ds masks c A) l s).FixedOpt L N q) (he : (X,Y) ∈ q)
    (hc : Connects es) (hl : ∀ a, a ∈ l) (hd : ∀ d ∈ ds, Spans es d.1)
    (hf : Filling es ds masks c) (h : Component es D X)
    (hfree : D ⊆ N \ L) (hpD : Permitted es ds masks c A D) :
    ¬ Links es (Y \ X) (X \ D) := by
  have hp : ∀ ⦃B C⦄, B ⊆ C → Permitted es ds masks c A C → Permitted es ds masks c A B :=
    fun _ _ h h' => h'.hered h
  apply signed_erasure ho he hp hc hd h hfree hpD
  intro hn
  obtain ⟨_,hxy,_,hpB⟩ := ho.passage.mem he
  exact hf.permits_union hd hpB (sdiff_nonempty.mpr hxy.2)
    (signed_group_spans ho he hp hl hd) hpD h.nonempty h.connected (h.closed_after hn)

end Planar.Sweep
end

-- Planar.SweepMarkedSearch
section
/-!
# Supported restriction and initialization of a marked search

We use the integer and ordinary-edge coordinates of the demand model.
A full component of the original free set can be moved at the price of
the current state. At a supported end, all components with exterior edges
must instead have attached to the old set.
-/

namespace Planar.Sweep

open Finset Demand

variable {α : Type*} [DecidableEq α] {es : Edges α}
  {ds : Charges α} {p : Finset α → Prop} {b : Refined}
  {X Y S O D A B C W U V E H P Q L N : Finset α}
  {masks : Finset α → Prop} {c : ℤ}

theorem Permitted.hereditary (es : Edges α) (ds : Charges α)
    (masks : Finset α → Prop) (c : ℤ) (A : Finset α) :
    ∀ ⦃B C⦄, B ⊆ C → Permitted es ds masks c A C → Permitted es ds masks c A B :=
  fun _ _ h h' => h'.hered h

theorem Permitted.enlarge (h : Permitted es ds masks c A B) (ha : A ⊆ X) :
    Permitted es ds masks c X B := by
  intro D hd
  obtain ⟨U,hu,hua,hdir⟩ := h hd
  exact ⟨U,hu,hua.trans ha,hdir⟩

theorem Component.extend (h : Component es D (Y \ P)) (hd : ¬ Links es D P) :
    Component es D Y := by
  refine ⟨h.nonempty,h.subset.trans sdiff_subset,h.connected,?_⟩
  intro he
  have hu : Y \ D ⊆ ((Y \ P) \ D) ∪ P := by
    intro a ha
    obtain ⟨ha',hn⟩ := mem_sdiff.mp ha
    by_cases hp : a ∈ P
    · exact mem_union_right _ hp
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ha',hp⟩,hn⟩)
  exact (he.mono Subset.rfl hu).union_right.elim h.closed hd

theorem Component.deletion_le (h : Component es D Y) (hd : ∀ d ∈ ds, Spans es d.1) :
    (refined ds es p).price (Y \ D) ≤ (refined ds es p).price Y :=
  refined_le_of_spans p hd (fun _ hc => h.erase_fee hc Subset.rfl Subset.rfl)

/-- A component added at a minimum cannot be detached if there is
any site fixed on either side. An exterior edge suffices in particular. -/
theorem Component.attaches (h : Component es D (Y \ P)) (hc : Connects es)
    (hd : ∀ d ∈ ds, Spans es d.1) (hm : (refined ds es p).MinOn P Y Y)
    (hpin : ∃ a : α, a ∈ P ∨ a ∉ Y) : Links es D P := by
  by_contra hn
  have hpy : P ⊆ Y \ D := by
    intro a ha
    exact mem_sdiff.mpr ⟨hm.lower ha,fun hh => (mem_sdiff.mp (h.subset hh)).2 ha⟩
  have hy : Y \ D ⊂ Y := Finset.sdiff_ssubset (h.subset.trans sdiff_subset) h.nonempty
  exact refined_separates ds p hc hpin hpy hy Subset.rfl
    (le_antisymm ((h.extend hn).deletion_le hd) (hm.le hpy sdiff_subset))

theorem fixed_empty (ds : Charges α) (es : Edges α) (p : Finset α → Prop)
    (b : Refined) (P : Finset α) : (refined ds es p).Fixed (· < b) P P := by
  rintro ⟨T,ht,hr,hl⟩
  exact hl.ne (congrArg _ (Subset.antisymm ht hr.subset))

theorem fixed_expensive (h : b ≤ (refined ds es p).price P) (N : Finset α) :
    (refined ds es p).Fixed (· < b) P N := by
  rintro ⟨T,_,⟨q,hq,hu⟩,hlt⟩
  cases hq with
  | nil => exact hlt.false
  | cons hxy _ _ =>
    exact (hu _ (List.mem_cons_self ..)).not_ge
      (h.trans (refined_ends ds es p hxy.1).1)

variable [Fintype α]

theorem Component.attaches_of_exit (h : Component es D (Y \ P)) (hc : Connects es)
    (hd : ∀ d ∈ ds, Spans es d.1) (hm : (refined ds es p).MinOn P Y Y)
    (hexit : Links es D Yᶜ) : Links es D P := by
  obtain ⟨a,ha⟩ := hexit.symm.nonempty_left
  exact h.attaches hc hd hm ⟨a,.inr (mem_compl.mp ha)⟩

theorem Permitted.shrink (hp : ∀ ⦃B C⦄, B ⊆ C → p C → p B)
    (hm : (refined ds es p).MinOn P Y Y) (hb : B ⊆ Yᶜ) :
    Permitted es ds masks c Pᶜ B ↔ Permitted es ds masks c Yᶜ B := by
  constructor
  · intro h D hd
    obtain ⟨U,hdu,hup,hdir⟩ := h hd
    have hdis : Disjoint U P :=
      disjoint_left.mpr fun _ ha => mem_compl.mp (hup ha)
    have hle := (refined_symmetric ds es p).states.shrink (refined_laws ds es hp) hm hdis
    have hcost : cost ds (U \ Y) (U \ Y) ≤ cost ds U U :=
      (Prod.Lex.toLex_le_toLex'.mp hle).1
    exact ⟨U \ Y, fun _ ha => mem_sdiff.mpr ⟨hdu ha, mem_compl.mp (hb (hd.subset ha))⟩,
      fun _ ha => mem_compl.mpr (mem_sdiff.mp ha).2, hdir.restrict sdiff_subset hcost⟩
  · exact fun h => h.enlarge (compl_subset_compl.mpr hm.lower)

/-- No extra permission hypothesis is needed when using the original
marked price model. -/
theorem marked_shrink
    (hm : (refined ds es (Permitted es ds masks c Pᶜ)).MinOn P Y Y) (hb : B ⊆ Yᶜ) :
    Permitted es ds masks c Pᶜ B ↔ Permitted es ds masks c Yᶜ B :=
  Permitted.shrink (Permitted.hereditary ..) hm hb

theorem Component.add_split (h : Component es B Pᶜ)
    (hc : Spans es A) (hs : Split A (P ∪ B)) : Split A P := by
  rw [← split_compl, compl_union, ← sdiff_eq_inter_compl] at hs
  exact (split_compl ..).mp (h.erase_split hc Subset.rfl hs)

theorem Component.initial_price (h : Component es B Pᶜ) (hd : ∀ d ∈ ds, Spans es d.1) :
    (refined ds es p).step P (P ∪ B) = (refined ds es p).price P := by
  apply le_antisymm _ (refined_ends ds es p subset_union_left).1
  apply refined_le_of_spans p hd
  intro A hc
  rw [fee_state]
  exact bit_mono (fun hs => hs.elim id (h.add_split hc))

theorem Component.initial_gain (h : Component es B Pᶜ) (hc : Connects es)
    (hd : ∀ d ∈ ds, Spans es d.1) (hpin : P.Nonempty) (hp : p B)
    (hb : (refined ds es p).price P < b) :
    (refined ds es p).Gain (· < b) P univ := by
  obtain ⟨a,ha⟩ := hpin
  have hdis : Disjoint B P := h.exterior_disjoint
  have hstr : P ⊂ P ∪ B := by
    obtain ⟨x,hx⟩ := h.nonempty
    exact ⟨subset_union_left,fun hh => disjoint_left.mp hdis hx (hh (mem_union_right _ hx))⟩
  have he := h.initial_price (p := p) hd
  refine ⟨P ∪ B,subset_univ _,.one hstr.1 (fun _ => ⟨?_,he.trans_lt hb⟩),?_⟩
  · change p ((P ∪ B) \ P)
    rwa [union_sdiff_left, sdiff_eq_self_of_disjoint hdis]
  · exact lt_of_le_of_ne ((refined_ends ds es p hstr.1).2.trans_eq he)
      (refined_separates ds p hc ⟨a,.inl ha⟩ Subset.rfl hstr Subset.rfl).symm

theorem Component.marked_gain (h : Component es B Pᶜ) (hc : Connects es)
    (hd : ∀ d ∈ ds, Spans es d.1) (hpin : P.Nonempty) (hp : Direct ds masks c B)
    (hb : (refined ds es (Permitted es ds masks c Pᶜ)).price P < b) :
    (refined ds es (Permitted es ds masks c Pᶜ)).Gain (· < b) P univ :=
  h.initial_gain hc hd hpin ((h.permitted_iff hd).mpr hp) hb

end Planar.Sweep
end

-- Planar.SweepCount
section
/-!
# Ordinary boundaries counted with multiplicity

The cut size is twice the manuscript's order. All comparisons use the
doubled quantity to avoid division or parity assumptions. A repeated
edge is counted as many times as it occurs, and a loop contributes zero.
-/

namespace Planar.Sweep

open Finset Demand

variable {α : Type*} [DecidableEq α] {es : Edges α}
  {X Y S O D A B C W U V E H P Q L N : Finset α}

def ordinary (es : Edges α) (t : ℕ) : Charges α :=
  es.map fun e => ({e.1,e.2},t)

def cutSize (es : Edges α) (X : Finset α) : ℤ :=
  cost (ordinary es 1) X X

def between (X Y : Finset α) (e : α × α) : ℤ :=
  bit ((e.1 ∈ X ∧ e.2 ∈ Y) ∨ (e.2 ∈ X ∧ e.1 ∈ Y))

def crossSize (es : Edges α) (X Y : Finset α) : ℤ :=
  (es.map (between X Y)).sum

theorem ordinary_spans (es : Edges α) (t : ℕ) :
    ∀ d ∈ ordinary es t, Spans es d.1 := by
  intro d hd
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
  exact Spans.edge he

@[simp] theorem cutSize_nil (X : Finset α) : cutSize [] X = 0 := rfl
@[simp] theorem cutSize_cons (e : α × α) (es : Edges α) (X : Finset α) :
    cutSize (e :: es) X = edgeFee X X e + cutSize es X := by
  simp [cutSize,ordinary,edgeFee,cost_cons]

@[simp] theorem crossSize_nil (X Y : Finset α) : crossSize [] X Y = 0 := rfl
@[simp] theorem crossSize_cons (e : α × α) (es : Edges α) (X Y : Finset α) :
    crossSize (e :: es) X Y = between X Y e + crossSize es X Y := by
  simp [crossSize]

theorem cutSize_nonneg (es : Edges α) (X : Finset α) : 0 ≤ cutSize es X :=
  (cost_bounds ..).1

@[simp] theorem cutSize_empty (es : Edges α) : cutSize es ∅ = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [edgeFee,ih,bit,split_pair]

@[simp] theorem cutSize_compl [Fintype α] (es : Edges α) (X : Finset α) :
    cutSize es Xᶜ = cutSize es X := cost_reverse ..

theorem Component.cut_le (h : Component es D X) : cutSize es D ≤ cutSize es X :=
  h.cost_le (ordinary_spans es 1)

theorem crossSize_nonneg (es : Edges α) (X Y : Finset α) : 0 ≤ crossSize es X Y := by
  induction es with
  | nil => exact le_rfl
  | cons e es ih =>
    rw [crossSize_cons]
    exact add_nonneg (bit_bounds _).1 ih

theorem crossSize_zero (h : ¬ Links es X Y) : crossSize es X Y = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have hh : ¬ ((e.1 ∈ X ∧ e.2 ∈ Y) ∨ (e.2 ∈ X ∧ e.1 ∈ Y)) :=
      fun he => h ⟨e,List.mem_cons_self ..,he⟩
    have hh' : ¬ Links es X Y := by
      rintro ⟨a,ha,ha'⟩
      exact h ⟨a,List.mem_cons_of_mem _ ha,ha'⟩
    simp [between,bit,hh,ih hh']

theorem edgeFee_union (hd : Disjoint X Y) (e : α × α) :
    edgeFee (X ∪ Y) (X ∪ Y) e + 2 * between X Y e = edgeFee X X e + edgeFee Y Y e := by
  have h₁ : e.1 ∈ X → e.1 ∉ Y := fun h => disjoint_left.mp hd h
  have h₂ : e.2 ∈ X → e.2 ∉ Y := fun h => disjoint_left.mp hd h
  by_cases hx : e.1 ∈ X <;> by_cases hy : e.2 ∈ X <;>
    by_cases hz : e.1 ∈ Y <;> by_cases hw : e.2 ∈ Y <;>
    simp_all [edgeFee,split_pair,bit,between]

theorem cutSize_union (es : Edges α) (hd : Disjoint X Y) :
    cutSize es (X ∪ Y) + 2 * crossSize es X Y = cutSize es X + cutSize es Y := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have h := edgeFee_union hd e
    simp only [cutSize_cons,crossSize_cons]
    omega

theorem cutSize_separate (hd : Disjoint X Y) (hh : ¬ Links es X Y) :
    cutSize es (X ∪ Y) = cutSize es X + cutSize es Y := by
  simpa only [crossSize_zero hh,mul_zero,add_zero] using cutSize_union es hd

theorem Component.cut_add (h : Component es D X) :
    cutSize es X = cutSize es D + cutSize es (X \ D) := by
  have hd : Disjoint D (X \ D) :=
    disjoint_left.mpr fun _ ha hh => (mem_sdiff.mp hh).2 ha
  simpa only [union_sdiff_of_subset h.subset] using cutSize_separate hd h.closed

theorem crossSize_cut (es : Edges α) (hd : Disjoint B X) :
    crossSize es B X ≤ cutSize es B := by
  induction es with
  | nil => exact le_rfl
  | cons e es ih =>
    rw [crossSize_cons,cutSize_cons]
    apply add_le_add _ ih
    unfold edgeFee
    rw [fee_state]
    apply bit_mono
    rw [split_pair]
    rintro (h | h) hh
    · exact disjoint_left.mp hd (hh.mp h.1) h.2
    · exact disjoint_left.mp hd (hh.mpr h.1) h.2

theorem crossSize_union (es : Edges α) (hbx : Disjoint B X) (hby : Disjoint B Y)
    (hd : Disjoint X Y) :
    crossSize es B (X ∪ Y) = crossSize es B X + crossSize es B Y := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have hh : between B (X ∪ Y) e = between B X e + between B Y e := by
      by_cases h : e.1 ∈ B
      · have hx := disjoint_left.mp hbx h
        have hy := disjoint_left.mp hby h
        by_cases he : e.2 ∈ X
        · simp [between,bit,h,hx,hy,he,disjoint_left.mp hd he]
        · simp [between,bit,h,hx,hy,he]
      · by_cases he : e.1 ∈ X
        · simp [between,bit,h,he,disjoint_left.mp hd he]
        · simp [between,bit,h,he]
    simp only [crossSize_cons]
    omega

end Planar.Sweep
end

-- Planar.SweepIndependent
section
/-!
# Independent changes of a cut

Two additions are independent at a base if each demand meeting both
also meets the two fixed shores. Every shared demand is then constantly
mixed. The resulting equality holds for the full refined price.
-/

namespace Planar.Sweep

open Finset Demand

variable {α : Type*} [DecidableEq α] {es : Edges α}
  {ds : Charges α} {perm : Finset α → Prop}
  {X Y S O D A B C W U V E H P Q L N T Z : Finset α}

def Billed (es : Edges α) (ds : Charges α) (D : Finset α) :=
  (∃ d ∈ ds, d.1 = D) ∨ ∃ e ∈ es, {e.1,e.2} = D

theorem Billed.face {d : Finset α × ℕ} (h : d ∈ ds) : Billed es ds d.1 :=
  .inl ⟨d,h,rfl⟩

theorem Billed.edge {e : α × α} (h : e ∈ es) : Billed es ds {e.1,e.2} :=
  .inr ⟨e,h,rfl⟩

theorem cost_congr_pair
    (h : ∀ d ∈ ds, fee d.1 X X + fee d.1 Y Y = fee d.1 U U + fee d.1 V V) :
    cost ds X X + cost ds Y Y = cost ds U U + cost ds V V := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨D,w⟩ := d
    have hh : fee D X X + fee D Y Y = fee D U U + fee D V V :=
      h _ (List.mem_cons_self ..)
    have hmul := congrArg (fun z => (w : ℤ) * z) hh
    simp only [mul_add] at hmul
    have hrest := ih (fun d hd => h _ (List.mem_cons_of_mem _ hd))
    simp only [cost_cons]
    omega

theorem refined_congr_pair (perm : Finset α → Prop)
    (h : ∀ ⦃D⦄, Billed es ds D → fee D X X + fee D Y Y = fee D U U + fee D V V) :
    (refined ds es perm).price X + (refined ds es perm).price Y =
      (refined ds es perm).price U + (refined ds es perm).price V := by
  have hc : cost ds X X + cost ds Y Y = cost ds U U + cost ds V V :=
    cost_congr_pair (fun _ hd => h (.face hd))
  have he : edgeCode es X X + edgeCode es Y Y = edgeCode es U U + edgeCode es V V := by
    unfold edgeCode
    rw [← place_add,← place_add]
    exact place_congr 16 (fun _ hd => h (.edge hd))
  exact congrArg toLex (Prod.ext hc he)

variable [Fintype α]

def Independent (es : Edges α) (ds : Charges α) (X A B : Finset α) :=
  ∀ ⦃D⦄, Billed es ds D → ¬ Disjoint D A → ¬ Disjoint D B →
    ¬ Disjoint D X ∧ ¬ Disjoint D (X ∪ A ∪ B)ᶜ

theorem charged_between (hl : ¬ Disjoint D X) (hr : ¬ Disjoint D Yᶜ)
    (hx : X ⊆ W) (hy : W ⊆ Y) : fee D W W = 1 := by
  obtain ⟨a,ha,ha'⟩ := not_disjoint_iff.mp hl
  obtain ⟨b,hb,hb'⟩ := not_disjoint_iff.mp hr
  have hs : Split D W :=
    ⟨⟨a,ha,hx ha'⟩,b,hb,fun h => mem_compl.mp hb' (hy h)⟩
  simp [bit,hs]

theorem Independent.fee (h : Independent es ds X A B) (hd : Billed es ds D) :
    fee D (X ∪ A) (X ∪ A) + fee D (X ∪ B) (X ∪ B) =
      fee D X X + fee D (X ∪ A ∪ B) (X ∪ A ∪ B) := by
  by_cases ha : Disjoint D A
  · rw [Held.fee_add_disjoint ha ha,union_right_comm X A B,Held.fee_add_disjoint ha ha]
  by_cases hb : Disjoint D B
  · rw [Held.fee_add_disjoint hb hb,Held.fee_add_disjoint hb hb,add_comm]
  obtain ⟨hl,hr⟩ := h hd ha hb
  have hx : X ⊆ X ∪ A ∪ B := subset_union_left.trans subset_union_left
  rw [charged_between hl hr subset_union_left subset_union_left,
    charged_between hl hr subset_union_left (union_subset_union_left subset_union_left),
    charged_between hl hr Subset.rfl hx,charged_between hl hr hx Subset.rfl]

theorem Independent.price (h : Independent es ds X A B) (perm : Finset α → Prop) :
    (refined ds es perm).price (X ∪ A) + (refined ds es perm).price (X ∪ B) =
      (refined ds es perm).price X + (refined ds es perm).price (X ∪ A ∪ B) :=
  refined_congr_pair _ (fun _ hd => h.fee hd)

end Planar.Sweep
end

-- Planar.SweepHeldInsert
section
/-!
# Insertion for the weighted signed model

The left identity transfers a minimum and a passage into the held
model. The right identity and domination transfer the peak bound back.
Finally the insertion identity rules out cheap exterior additions.
-/

namespace Planar.Sweep.Held

open Finset Demand

variable {α : Type*} [DecidableEq α] {X Y S O D A B C W U V N : Finset α}
  {ds : Charges α} {es : Edges α} {p : Finset α → Prop}
  {l : List α} {s : Bool} {k : Signed}

theorem model_step (ds : Charges α) (es : Edges α) (p : Finset α → Prop)
    (hd : Disjoint S O) (hxy : X ⊆ Y) (hy : Y ⊆ S) :
    (model ds es p S O).step X Y =
      (refined ds es p).delta O S + ((refined ds es p).changeShore O).step X Y := by
  let ψ := (refined ds es p).changeShore O
  calc
    _ = ((model ds es p S O).step X Y + ψ.price S) - ψ.price S :=
      (add_sub_cancel_right ..).symm
    _ = _ := by
      unfold ψ
      rw [model_left ds es p hd hxy hy, Model.delta, add_sub_right_comm]

theorem model_min (hd : Disjoint S O)
    (hm : ((refined ds es p).changeShore O).MinOn W S W) :
    (model ds es p S O).MinOn W S W := by
  refine ⟨Subset.rfl, hm.upper, ?_⟩
  intro X hx hx'
  rw [Model.price, Model.price, model_step ds es p hd Subset.rfl hm.upper,
    model_step ds es p hd Subset.rfl hx']
  exact add_le_add le_rfl (hm.le hx hx')

theorem model_sep (hd : Disjoint S O)
    (hsep : (refined ds es p).Separates (W ∪ O) (S ∪ O)) :
    (model ds es p S O).Separates W S := by
  intro X Y hx hxy hy he
  have hx' := hxy.1.trans hy
  rw [Model.price, Model.price, model_step ds es p hd Subset.rfl hx',
    model_step ds es p hd Subset.rfl hy] at he
  have hstr : X ∪ O ⊂ Y ∪ O := by
    refine ⟨union_subset_union_left hxy.1, ?_⟩
    intro hn
    have h : (Y ∪ O) ∩ S ⊆ (X ∪ O) ∩ S := inter_subset_inter_right hn
    rw [Model.shore_inter hy hd, Model.shore_inter hx' hd] at h
    exact hxy.2 h
  exact hsep (union_subset_union_left hx) hstr (union_subset_union_left hy) (add_left_cancel he)

theorem model_reaches {b : Refined} (hd : Disjoint S O)
    (hr : ((refined ds es p).changeShore O).Reaches
      (· < (refined ds es p).reset O S b) W S) :
    (model ds es p S O).Reaches (· < b) W S := by
  apply hr.transfer (F := model ds es p S O) (fun _ h => h)
  intro X Y _ hxy hy hb
  rw [model_step ds es p hd hxy.1 hy, add_comm]
  exact lt_sub_iff_add_lt.mp hb

theorem concrete_insertion [Fintype α]
    (he : (make ds es p l s).Earlier X W S A N k)
    (hs : S ⊆ N) (hd : D ⊆ O) (hn : D ⊆ N)
    (hp : ∀ ⦃B C⦄, B ⊆ C → p C → p B) (hc : Connects es)
    (hpin : ∃ a : α, a ∈ W ∪ O ∨ a ∉ S ∪ O) (hso : Disjoint S O)
    (hm : ((refined ds es p).changeShore O).MinOn W S W)
    (hr : ((refined ds es p).changeShore O).Reaches
      (· < (refined ds es p).reset O S (ofLex k).1) W S) :
    (refined ds es p).Fixed ((refined ds es p).relative S
      ((refined ds es p).reset O S (ofLex k).1 - ((refined ds es p).changeShore O).price W))
      S (D ∪ S) := by
  let H := model ds es p S O
  let G := signed H l s
  have hH : H.Laws := model_laws ds es hp S O
  have hsep : H.Separates W S := model_sep hso (refined_separates ds p hc hpin)
  have href := signed_refines H l s
  have hm' : G.MinOn W S W := (href.minOn_iff hH hsep).mpr (model_min hso hm)
  have hr' : G.Reaches (· < k) W S := href.strict_cap (model_reaches hso hr)
  have hdom : ∀ ⦃U V⦄, W ⊆ U → U ⊆ V → V ⊆ N →
      (make ds es p l s).step U V ≤ G.step U V :=
    fun _ _ _ huv _ => lex_le (model_dom ds es p S O huv) le_rfl
  have heq : ∀ ⦃T⦄, S ⊆ T → T ⊆ N → G.price T = (make ds es p l s).price T := by
    intro T ht _
    change toLex ((model ds es p S O).step T T, siteCode l s T T) =
      toLex ((refined ds es p).step T T, siteCode l s T T)
    rw [model_right ds es p O ht Subset.rfl]
  have hfix := he.insert_identity hs hn (signed_laws hH l s) (fun _ h => h)
    hdom heq hm' hr' (refined_laws ds es hp) href (fun _ h => h)
    (fun _ _ h₁ h₂ => model_insert ds es p hso hm.upper h₁ (h₂.trans hd))
  have he' : (ofLex k).1 - H.price W =
      (refined ds es p).reset O S (ofLex k).1 - ((refined ds es p).changeShore O).price W := by
    unfold H
    rw [Model.price, model_step ds es p hso Subset.rfl hm.upper, Model.reset, sub_sub]
    rfl
  change (refined ds es p).Fixed ((refined ds es p).relative S ((ofLex k).1 - H.price W))
    S (D ∪ S) at hfix
  rwa [he'] at hfix

end Planar.Sweep.Held
end

-- Planar.SweepReadIdentity
section
/-!
# Exit data and the last projection

A demand seeing both the center and an unmarked exterior site meets
the stationary sites on both sides. Therefore every relative increment
on the unmarked exterior is unchanged on adjoining the center.
-/

namespace Planar.Sweep

open Finset Demand

variable {α : Type*} [DecidableEq α] {es : Edges α}
  {ds : Charges α} {perm : Finset α → Prop}
  {X Y S O D A B C W U V J N T Z : Finset α}

theorem cost_step_pair
    (h : ∀ d ∈ ds, fee d.1 X Y + fee d.1 A A = fee d.1 U V + fee d.1 B B) :
    cost ds X Y + cost ds A A = cost ds U V + cost ds B B := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨D,w⟩ := d
    have hh : fee D X Y + fee D A A = fee D U V + fee D B B :=
      h _ (List.mem_cons_self ..)
    have hmul := congrArg (fun z => (w : ℤ) * z) hh
    simp only [mul_add] at hmul
    have hrest := ih (fun d hd => h _ (List.mem_cons_of_mem _ hd))
    simp only [cost_cons]
    omega

theorem refined_step_pair (perm : Finset α → Prop)
    (h : ∀ ⦃D⦄, Billed es ds D → fee D X Y + fee D A A = fee D U V + fee D B B) :
    (refined ds es perm).step X Y + (refined ds es perm).price A =
      (refined ds es perm).step U V + (refined ds es perm).price B := by
  have hc : cost ds X Y + cost ds A A = cost ds U V + cost ds B B :=
    cost_step_pair (fun _ hd => h (.face hd))
  have he : edgeCode es X Y + edgeCode es A A = edgeCode es U V + edgeCode es B B := by
    unfold edgeCode
    rw [← place_add,← place_add]
    exact place_congr 16 (fun _ hd => h (.edge hd))
  exact congrArg toLex (Prod.ext hc he)

variable [Fintype α]

theorem paid_between (hl : ¬ Disjoint D X) (hr : ¬ Disjoint D Yᶜ)
    (hx : X ⊆ W) (hy : W ⊆ Y) (V : Finset α) : fee D W V = 1 := by
  obtain ⟨a,ha,ha'⟩ := not_disjoint_iff.mp hl
  obtain ⟨b,hb,hb'⟩ := not_disjoint_iff.mp hr
  have hs : Split D W :=
    ⟨⟨a,ha,hx ha'⟩,b,hb,fun h => mem_compl.mp hb' (hy h)⟩
  simp [fee, Pays, bit, hs]

theorem Independent.relative (h : Independent es ds S J B) (perm : Finset α → Prop)
    (hx : X ⊆ Y) (hy : Y ⊆ B) :
    (refined ds es perm).step (X ∪ S) (Y ∪ S) - (refined ds es perm).price S =
    (refined ds es perm).step (X ∪ (S ∪ J)) (Y ∪ (S ∪ J)) - (refined ds es perm).price (S ∪ J) := by
  apply sub_eq_sub_iff_add_eq_add.mpr
  apply refined_step_pair
  intro D hd
  rw [← union_assoc,← union_assoc]
  by_cases hj : Disjoint D J
  · rw [Held.fee_add_disjoint hj hj S S,Held.fee_add_disjoint hj hj]
  by_cases hb : Disjoint D B
  · have hy' := Disjoint.mono_right hy hb
    have hx' := Disjoint.mono_right hx hy'
    rw [union_assoc, union_assoc, union_comm X S, union_comm Y S,
      union_comm X (S ∪ J),union_comm Y (S ∪ J),
      Held.fee_add_disjoint hx' hy',Held.fee_add_disjoint hx' hy',add_comm]
  obtain ⟨hl,hr⟩ := h hd hj hb
  have hs : S ⊆ S ∪ J ∪ B := subset_union_left.trans subset_union_left
  have hs' : X ∪ S ⊆ S ∪ J ∪ B :=
    union_subset ((hx.trans hy).trans subset_union_right) hs
  rw [paid_between hl hr subset_union_right hs',paid_between hl hr subset_union_left
    (subset_union_left (s₁ := S ∪ J) (s₂ := B)),
    paid_between hl hr (subset_union_right.trans subset_union_left)
      (union_subset hs' (subset_union_right.trans subset_union_left)),
    paid_between hl hr Subset.rfl hs]

end Planar.Sweep
end

-- Planar.SweepReadFixed
section
/-!
# Relative fixedness from the exterior data

Removing the center from an exterior passage preserves its relative
prices. Only the added sites need to be tested for independence from
the center.
-/

namespace Planar.Sweep.Model

open Finset

variable {α R : Type*} [DecidableEq α] [LinearOrder R]
  [AddCommGroup R] [IsOrderedAddMonoid R]
  {F : Model α R} {S T X Y W B C D N : Finset α} {k : R}

theorem Fixed.rebase (hf : F.Fixed (F.relative W k) W (D ∪ W)) (hl : F.Laws)
    (hcost : ∀ ⦃X Y⦄, X ⊆ Y → Y ⊆ D →
      F.step (X ∪ W) (Y ∪ W) - F.price W = F.step (X ∪ S) (Y ∪ S) - F.price S) :
    F.Fixed (F.relative S k) S (D ∪ S) := by
  rintro ⟨T, ht, ⟨p,hpass,hb⟩, hlt⟩
  have hq := hpass.projected hl (f := fun X => X \ S ∪ W)
    (fun _ _ h => changes_monotone W S h)
    (fun X Y => (join_move_subset _ _ _).trans (diff_move_subset X Y S))
  rw [sdiff_eq_empty_iff_subset.mpr (Subset.rfl (s := S)), empty_union] at hq
  have hd : T \ S ⊆ D := fun _ h =>
    (mem_union.mp (ht (mem_sdiff.mp h).1)).resolve_right (mem_sdiff.mp h).2
  have hc : ∀ ⦃X Y⦄, S ⊆ X → X ⊆ Y → Y ⊆ T →
      F.step (X \ S ∪ W) (Y \ S ∪ W) - F.price W = F.step X Y - F.price S := by
    intro X Y hx hxy hy
    have hu : X \ S ⊆ Y \ S :=
      fun _ h => mem_sdiff.mpr ⟨hxy (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩
    have hv : Y \ S ⊆ T \ S :=
      fun _ h => mem_sdiff.mpr ⟨hy (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩
    rw [hcost hu (hv.trans hd),sdiff_union_of_subset hx,sdiff_union_of_subset (hx.trans hxy)]
  apply hf
  refine ⟨_,union_subset_union_left hd,⟨_,hq,?_⟩,?_⟩
  · intro e he
    obtain ⟨a,ha,_,rfl⟩ := mem_project.mp he
    obtain ⟨hx,hxy,hy,_⟩ := hpass.mem ha
    exact (hc hx hxy.1 hy).trans_lt (hb a ha)
  · exact sub_neg.mp ((hc hpass.subset Subset.rfl Subset.rfl).trans_lt (sub_neg.mpr hlt))

end Planar.Sweep.Model

namespace Planar.Sweep

open Finset Demand
variable {α : Type*} [DecidableEq α] [Fintype α]
  {es : Edges α} {ds : Charges α} {perm : Finset α → Prop}
  {S J B D : Finset α} {k : Refined}

theorem Independent.fixed (h : Independent es ds S J B) (hd : D ⊆ B)
    (hl : (refined ds es perm).Laws)
    (hf : (refined ds es perm).Fixed ((refined ds es perm).relative S k) S (D ∪ S)) :
    (refined ds es perm).Fixed ((refined ds es perm).relative (S ∪ J) k) (S ∪ J) (D ∪ (S ∪ J)) :=
  hf.rebase hl (fun _ _ h₁ h₂ => h.relative _ h₁ (h₂.trans hd))

end Planar.Sweep
end

-- Planar.SweepReadPrice
section
/-!
# The scalar compared across the auxiliary prefixes

At a child position W the adjusted price is the price at W translated
by a fixed offset. The available relative cap is precisely the difference
between the peak price and that adjusted price.
-/

namespace Planar.Sweep.Model

open Finset

variable {α R : Type*} [DecidableEq α] [AddCommGroup R]
  {F : Model α R} {S T X Y W B C D N O U : Finset α} {k : R}

def adjusted (F : Model α R) (S O U : Finset α) := F.delta O S + F.price U

theorem allowance (F : Model α R) (S O U : Finset α) (k : R) :
    F.reset O S k - F.price U = k - F.adjusted S O U := by
  rw [adjusted, reset, sub_sub]

variable [Fintype α]

theorem Symmetric.adjusted (hs : F.Symmetric) (S O U : Finset α) :
    F.adjusted S O U = F.price S - F.price (child O S) + F.price U := by
  rw [Model.adjusted, delta, child, hs]
  rfl

theorem Symmetric.start (hs : F.Symmetric) (S O : Finset α) :
    F.adjusted S O (child O S) = F.price S := by
  rw [hs.adjusted, sub_add_cancel]

theorem Symmetric.position (hs : F.Symmetric) (S O W : Finset α) :
    F.adjusted S O (child O W) =
      F.price S + (F.changeShore O).price W - (F.changeShore O).price S := by
  rw [Model.adjusted, delta, child, hs, sub_add_eq_add_sub]
  rfl

variable [LinearOrder R] [IsOrderedAddMonoid R]

omit [Fintype α] in
theorem adjusted_lt (F : Model α R) (S O : Finset α) :
    F.adjusted S O X < F.adjusted S O Y ↔ F.price X < F.price Y :=
  add_lt_add_iff_left _

omit [Fintype α] in
theorem adjusted_le (F : Model α R) (S O : Finset α) :
    F.adjusted S O X ≤ F.adjusted S O Y ↔ F.price X ≤ F.price Y :=
  add_le_add_iff_left _

theorem Supported.adjusted_le {cap : R → Prop}
    (h : F.Supported cap (Model.child O S) U) (hs : F.Symmetric) :
    F.adjusted S O U ≤ F.price S :=
  ((F.adjusted_le S O).mpr h.2.le_left).trans_eq (hs.start S O)

end Planar.Sweep.Model
end

-- Planar.DemandBridge
section
/-!
# From a refined gain to the affordable canonical departure

This specialization discharges the abstract hypotheses for the original
demands. Only connectivity, one fixed site, a full enumeration and
hereditary permission remain as assumptions.
-/

namespace Planar.Demand
open Sweep Sweep.Model

variable {α : Type*} [DecidableEq α]
  {ds : Charges α} {es : Edges α} {p : Finset α → Prop} {l : List α}
  {X Y S N T : Finset α} {q : List (Step α)}

theorem make_refines (ds : Charges α) (es : Edges α) (p : Finset α → Prop)
    (l : List α) (s : Bool) :
    (make ds es p l s).Refines (refined ds es p) (fun x => (ofLex x).1) :=
  signed_refines _ l s

theorem make_keys (ds : Charges α) (es : Edges α) (p : Finset α → Prop)
    (hl : ∀ a, a ∈ l) (s : Bool) (L N : Finset α) :
    (make ds es p l s).SeparateKeys L N := by
  intro a b _ ha _ _ hb _ he
  have hh := signed_inj (M := refined ds es p) hl s ha.1 hb.1 he
  exact Prod.ext hh.1 hh.2

theorem make_passage (ds : Charges α) (es : Edges α) (p : Finset α → Prop)
    (l : List α) (s : Bool) :
    (make ds es p l s).Passage S T q ↔ (refined ds es p).Passage S T q :=
  (make_refines ds es p l s).passage

theorem make_under (ds : Charges α) (es : Edges α) (p : Finset α → Prop)
    (l : List α) (s : Bool) (c : ℤ) :
    (make ds es p l s).Under (· < signedCap c) q ↔
      (refined ds es p).Under (· < cap c) q := by
  simp only [Under, key, signed_step_lt, refined_step_lt]

theorem make_reaches (ds : Charges α) (es : Edges α) (p : Finset α → Prop)
    (l : List α) (s : Bool) (c : ℤ) :
    (make ds es p l s).Reaches (· < signedCap c) S T ↔
      (refined ds es p).Reaches (· < cap c) S T := by
  simp only [Reaches, make_under, make_passage]

theorem price_compare (ds : Charges α) (p : Finset α → Prop) (l : List α) (s : Bool)
    (hc : Connects es) (hpin : ∃ a : α, a ∈ S ∨ a ∉ N)
    (hx : S ⊆ X) (h : X ⊆ Y) (hy : Y ⊆ N) :
    (make ds es p l s).price Y < (make ds es p l s).price X ↔
      (refined ds es p).price Y < (refined ds es p).price X :=
  (make_refines ds es p l s).save (refined_separates ds p hc hpin) hx h hy

theorem make_gain (ds : Charges α) (p : Finset α → Prop) (l : List α) (s : Bool)
    (hc : Connects es) (hpin : ∃ a : α, a ∈ S ∨ a ∉ N) (c : ℤ) :
    (make ds es p l s).Gain (· < signedCap c) S N ↔
      (refined ds es p).Gain (· < cap c) S N := by
  constructor
  · rintro ⟨Y,hy,hr,hlt⟩
    exact ⟨Y,hy,(make_reaches ds es p l s c).mp hr,
      (price_compare ds p l s hc hpin (Finset.Subset.refl S) hr.subset hy).mp hlt⟩
  · rintro ⟨Y,hy,hr,hlt⟩
    exact ⟨Y,hy,(make_reaches ds es p l s c).mpr hr,
      (price_compare ds p l s hc hpin (Finset.Subset.refl S) hr.subset hy).mpr hlt⟩

theorem canonical_gain [Fintype α] (ds : Charges α)
    (hp : ∀ ⦃B C⦄, B ⊆ C → p C → p B)
    (hl : ∀ a, a ∈ l) (s : Bool) (hc : Connects es)
    (hpin : ∃ a : α, a ∈ S ∨ a ∉ N) (c : ℤ)
    (ho : (make ds es p l s).FixedOpt S N q) :
    (refined ds es p).Gain (· < cap c) S N ↔
      ∃ U t r, q = t ++ r ∧ (make ds es p l s).LeastGain S N U t ∧
        (∀ e ∈ t, cost ds e.1 e.2 < c) ∧ (refined ds es p).Passage U N r := by
  rw [← make_gain ds p l s hc hpin c, ho.gain_iff (make_laws ds es hp l s)
    (signed_separates _ hl s S N) (make_keys ds es p hl s S N) (downward_lt _)]
  simp only [Under, key, signed_step_lt, make_passage]

end Planar.Demand
end

-- Planar.SweepReadSide
section
/-!
# Local input for the auxiliary reading lemma

A side consists of the anchor and a fixed reference through the
peak step. It applies to the held interval, the full interval and
the opposite full interval after reversal.
-/

namespace Planar.Sweep

open Finset Demand Model

variable {α : Type*} [DecidableEq α] [Fintype α] {es : Edges α}
  {ds : Charges α} {perm : Finset α → Prop} {l : List α} {s t : Bool}
  {P L N U O X S D W J Z A B C : Finset α} {p q r u v : List (Step α)}
  {e : Step α} {β : Refined}

structure ReadSide (es : Edges α) (ds : Charges α) (perm : Finset α → Prop) (P : Finset α)
    (l : List α) (s : Bool) (L N U O X : Finset α) (e : Step α) : Prop where
  hered : ∀ ⦃B C⦄, B ⊆ C → perm C → perm B
  connected : Connects es
  listed : ∀ a, a ∈ l
  nonempty : P.Nonempty
  free : N \ L ⊆ Pᶜ
  disjoint : Disjoint U O
  upper : Oᶜ ⊆ N
  reference :
    let M := make ds es perm l s
    ∃ Z p q r, M.Anchor L U e.1 Z X (M.key e) p ∧ M.FixedOpt L N (p ++ q ++ e :: r) ∧
      M.Passage U e.1 q ∧ M.Passage e.1 N (e :: r)

namespace ReadSide

variable (h : ReadSide es ds perm P l s L N U O X e)
include h

theorem lower : L ⊆ X := by
  obtain ⟨_,_,_,_,ha,_⟩ := h.reference
  exact ha.subsets.1

theorem shore : X ⊆ U := by
  obtain ⟨_,_,_,_,ha,_⟩ := h.reference
  exact ha.subsets.2.1

theorem inside : U ⊆ N :=
  fun _ ha => h.upper (mem_compl.mpr (disjoint_left.mp h.disjoint ha))

theorem keys : e.1 ⊂ e.2 := by
  obtain ⟨_,_,_,_,_,_,_,ht⟩ := h.reference
  exact (ht.mem (List.mem_cons_self ..)).2.1

theorem sep : (refined ds es perm).Separates L N := by
  obtain ⟨a,ha⟩ := h.nonempty
  apply refined_separates ds perm h.connected
  exact ⟨a,or_iff_not_imp_left.mpr fun hn hx =>
    mem_compl.mp (h.free (mem_sdiff.mpr ⟨hx,hn⟩)) ha⟩

theorem narrow : child O X ⊆ N \ L := by
  intro a ha
  have hn := notMem_union.mp (mem_compl.mp ha)
  exact mem_sdiff.mpr ⟨h.upper (mem_compl.mpr hn.2),fun hh => hn.1 (h.lower hh)⟩

theorem proper : child O X \ child O U ⊂ N \ L := by
  obtain ⟨_,_,_,_,ha,_,_,ht⟩ := h.reference
  obtain ⟨_,he,hn,_⟩ := ht.mem (List.mem_cons_self ..)
  obtain ⟨a,ha',ha''⟩ := exists_of_ssubset he
  refine ⟨sdiff_subset.trans h.narrow,?_⟩
  rw [child_diff h.shore h.disjoint]
  intro hh
  have hn' : a ∈ N \ L := mem_sdiff.mpr ⟨hn ha',
    fun hL => ha'' (ha.shore.upper (h.shore (h.lower hL)))⟩
  exact ha'' (ha.shore.upper (mem_sdiff.mp (hh hn')).1)

theorem pin : P ⊆ X ∪ O := by
  intro a ha
  by_contra hn
  exact mem_compl.mp (h.free (h.narrow (mem_compl.mpr hn))) ha

theorem bound : (ofLex ((make ds es perm l s).key e)).1 = (refined ds es perm).key e :=
  (make_refines ds es perm l s).step h.keys.1

end ReadSide

end Planar.Sweep
end

-- Planar.SweepReadPosition
section
/-!
# Supported child positions in the parent

The restored shore W has the original signed peak exclusion. Its
adjusted price lies between the original prices of the anchor and
the starting shore.
-/

namespace Planar.Sweep

open Finset Demand Model

variable {α : Type*} [DecidableEq α] [Fintype α] {es : Edges α}
  {ds : Charges α} {perm : Finset α → Prop} {l : List α} {s t : Bool}
  {P L N U O X S D W J Z A B C : Finset α} {p q r u v : List (Step α)}
  {e : Step α} {β : Refined}

structure Position (F : Model α Refined) (U O X : Finset α)
    (e : Step α) (S : Finset α) : Prop where
  bound : S ⊆ child O X
  supported : F.Supported (· < F.reset O U (F.key e)) (child O U) S

namespace ReadSide

variable (h : ReadSide es ds perm P l s L N U O X e)
include h

theorem restore (hp : Position (refined ds es perm) U O X e S) :
    let F := refined ds es perm
    let M := make ds es perm l s
    ∃ W, X ⊆ W ∧ W ⊆ U ∧ S = child O W ∧
      (F.changeShore O).MinOn W U W ∧
      (F.changeShore O).Reaches (· < F.reset O U (F.key e)) W U ∧
      M.Earlier X W U e.1 N (M.key e) ∧
      F.price X ≤ F.price W ∧ F.price W ≤ F.adjusted U O S := by
  intro F M
  obtain ⟨_,_,_,_,ha,ho,hq,ht⟩ := h.reference
  have hf := refined_laws ds es h.hered
  have hm := make_laws ds es h.hered l s
  have hr := make_refines ds es perm l s
  have hs := refined_symmetric ds es perm
  obtain ⟨W,hx,hw,hS,hmin,hreach⟩ := hp.supported.child hs hf h.shore h.disjoint hp.bound
  have hreach' : (F.changeShore O).Reaches
      (· < F.reset O U (ofLex (M.key e)).1) W U := by
    rw [h.bound]
    exact hreach
  obtain ⟨he,h₁,h₂⟩ := ha.earlier ho hq ht hm hf h.sep hr h.disjoint hx hmin hreach'
  refine ⟨W,hx,hw,hS,hmin,hreach,he,(sub_le_sub_iff_left _).mp h₂,?_⟩
  rw [h.bound] at h₁
  apply (sub_le_sub_iff_left (F.key e)).mp
  rw [← allowance,hS,child,hs.states]
  exact h₁

theorem range (hp : Position (refined ds es perm) U O X e S) :
    let F := refined ds es perm
    F.price X ≤ F.adjusted U O S ∧ F.adjusted U O S ≤ F.price U := by
  obtain ⟨_,_,_,_,_,_,_,hle,hle'⟩ := h.restore hp
  exact ⟨hle.trans hle',hp.supported.adjusted_le (refined_symmetric ds es perm).states⟩

end ReadSide

end Planar.Sweep
end

-- Planar.SweepReadBase
section
/-!
# One rebased parent for both sides

Use a cheapest state reachable on the initial side through its
anchor. The free set after this rebase contains every site outside
the two anchors. Its pressure bounds both auxiliary readings.
-/

namespace Planar.Sweep

open Finset Demand Model

variable {α : Type*} [DecidableEq α] [Fintype α] {es : Edges α}
  {ds : Charges α} {perm : Finset α → Prop} {l : List α} {s t : Bool}
  {P L N U O X S D W J Z A B C : Finset α} {p q r u v : List (Step α)}
  {e : Step α} {β : Refined}

variable {F : Model α Refined} {Y T : Finset α} {θ : Refined}

structure ReadBase (F : Model α Refined) (β : Refined) (L N X Y D : Finset α)
    (θ : Refined) : Prop where
  free : D ⊆ N \ L
  active : (X ∪ Y)ᶜ ⊆ D
  pressure : F.Pressure Dᶜ (β - θ)
  choice : θ ≤ F.price X ∨ θ ≤ F.price Y

theorem ReadBase.reverse (h : ReadBase F β L N X Y D θ) :
    ReadBase F β Nᶜ Lᶜ Y X D θ := by
  refine ⟨by rw [rev_movement]; exact h.free,?_,h.pressure,h.choice.symm⟩
  rw [union_comm]
  exact h.active

theorem ReadBase.forward (hi : F.Invariant L N β) (hl : F.Laws)
    (hr : F.Reaches (· < β) L X) (hx : X ⊆ N) (hy : Nᶜ ⊆ Y) :
    ∃ D θ, ReadBase F β L N X Y D θ := by
  obtain ⟨Z,hz⟩ := F.exists_minOn hr.subset
  have hp := hi.at_min hl hx hr hz
  refine ⟨N \ Z,F.price Z,sdiff_subset_sdiff Subset.rfl hz.lower,?_,hp,.inl hz.le_right⟩
  intro a ha
  have hh := notMem_union.mp (mem_compl.mp ha)
  exact mem_sdiff.mpr ⟨notMem_compl.mp (fun h => hh.2 (hy h)),fun h => hh.1 (hz.upper h)⟩

theorem ReadBase.backward (hi : F.Invariant Nᶜ Lᶜ β) (hl : F.Laws)
    (hr : F.Reaches (· < β) Nᶜ Y) (hy : Y ⊆ Lᶜ) (hx : L ⊆ X) :
    ∃ D θ, ReadBase F β L N X Y D θ := by
  obtain ⟨D,θ,h⟩ := ReadBase.forward hi hl hr hy (Y := X) (by rwa [compl_compl])
  exact ⟨D,θ,by simpa only [compl_compl] using h.reverse⟩

theorem ReadBase.covers (h : ReadBase F β L N X Y D θ) (ho : Y ⊆ O) :
    child O X ⊆ D :=
  (compl_subset_compl.mpr (union_subset_union_right ho)).trans h.active

theorem ReadBase.gap (_h : ReadBase F β L N X Y D θ) (hk : F.key e < β)
    (hp : θ ≤ F.adjusted U O S) :
    F.reset O U (F.key e) - F.price S < β - θ := by
  rw [allowance]
  exact ((sub_lt_sub_iff_right _).mpr hk).trans_le (sub_le_sub le_rfl hp)

theorem ReadBase.valid (h : ReadBase F β L N X Y D θ) (hk : F.key e < β)
    (hp : θ ≤ F.adjusted U O S) :
    F.Pressure Dᶜ (F.reset O U (F.key e) - F.price S) :=
  h.pressure.lower (h.gap hk hp).le

end Planar.Sweep
end

-- Planar.SweepReadLift
section
/-!
# Lifting a held passage to a full one

Adjoining the missing portion of the center leaves every projecting
meet equal to the old center. Relative steps and the relative endpoint
price therefore weakly decrease.
-/

namespace Planar.Sweep.Model

open Finset

variable {α R : Type*} [DecidableEq α] [LinearOrder R]
  [AddCommGroup R] [IsOrderedAddMonoid R] {F : Model α R}
  {I J U S T X Y W O : Finset α} {k : R}

theorem Reaches.raise (h : F.Reaches (· < k + F.price I) I S)
    (hl : F.Laws) (hm : S ∩ J = I) :
    F.Reaches (· < k + F.price J) J (S ∪ J) ∧
      F.price (S ∪ J) - F.price J ≤ F.price S - F.price I := by
  constructor
  · obtain ⟨p,hp,hb⟩ := h
    have hu : I ⊆ J := hm ▸ inter_subset_right
    have hq := hp.join hl J
    rw [union_eq_right.mpr hu] at hq
    refine ⟨_,hq,?_⟩
    intro e he
    obtain ⟨a,ha,_,rfl⟩ := mem_project.mp he
    obtain ⟨hx,hxy,hy,_⟩ := hp.mem ha
    have heq : a.1 ∩ J = I :=
      (show a.1 ∩ J ⊆ I from (inter_subset_inter_right (hxy.1.trans hy)).trans
        (subset_of_eq hm)).antisymm (subset_inter hx hu)
    have hle := hl.join hxy.1 J
    rw [heq] at hle
    have hlt := hle.trans_lt (add_lt_add_left (show F.key a < k + F.price I from hb a ha) _)
    rw [add_right_comm k] at hlt
    exact (add_lt_add_iff_right _).mp hlt
  · have hle := hl.join (X := S) (Y := S) Subset.rfl J
    rw [hm] at hle
    rw [sub_le_iff_le_add,sub_add_eq_add_sub,le_sub_iff_add_le]
    exact hle

variable [Fintype α]

theorem Reaches.restore_center (h : F.Reaches (· < F.reset O U k) (child O U) S)
    (hl : F.Laws) (hs : F.Symmetric) (ht : T ⊆ O) (hx : S ⊆ child O X) (hu : X ⊆ U) :
    ∃ V, V ⊆ child T X ∧ F.Reaches (· < F.reset T U k) (child T U) V ∧
      F.adjusted U T V ≤ F.adjusted U O S := by
  have hh : S ∩ child T U = child O U := by
    refine Subset.antisymm ?_ (subset_inter h.subset
      (compl_subset_compl.mpr (union_subset_union_right ht)))
    intro a ha
    obtain ⟨h₁,h₂⟩ := mem_inter.mp ha
    exact mem_compl.mpr (notMem_union.mpr
      ⟨(notMem_union.mp (mem_compl.mp h₂)).1,(notMem_union.mp (mem_compl.mp (hx h₁))).2⟩)
  rw [hs.reset_eq] at h
  obtain ⟨hr,hle⟩ := h.raise hl hh
  refine ⟨S ∪ child T U,union_subset
    (hx.trans (compl_subset_compl.mpr (union_subset_union_right ht)))
    (compl_subset_compl.mpr (union_subset_union_left hu)),?_,?_⟩
  · rwa [hs.reset_eq]
  · rw [hs.adjusted,hs.adjusted,sub_add_eq_add_sub,sub_add_eq_add_sub,
      add_sub_assoc,add_sub_assoc]
    exact add_le_add le_rfl hle

end Planar.Sweep.Model
end

-- Planar.SweepGlobal
section
/-!
# Global minimum of a group

The no-high-change argument keeps every improving enlargement of a
descendant group inside the next free domain. The hypothesis on the
modified passage is extensional: only its steps at or above the protected
key have to agree with the reference.
-/

namespace Planar.Sweep.Model

open Finset

variable {α R K : Type*} [DecidableEq α] [Fintype α] [LinearOrder R]
  {F : Model α R} {S T U V W X Y Z L N A B C D : Finset α}

/-- Every allowed strict improvement with a minimum endpoint belongs to
the current free domain. This property can be passed down a branch. -/
def ContainsImprovements (F : Model α R) (B D : Finset α) : Prop :=
  ∀ ⦃U⦄, B ⊂ U → F.permit U → F.Separates B U → F.MinOn B U U → U ⊆ D

omit [DecidableEq α] [Fintype α] in
theorem ContainsImprovements.root (h : ∀ U, F.permit U → U ⊆ D) :
    F.ContainsImprovements B D :=
  fun _ _ hp _ _ => h _ hp

variable [AddCommGroup R] [IsOrderedAddMonoid R]

omit [Fintype α] in
theorem MinOn.confine_upper (hu : F.MinOn B U U) (hf : F.Laws) (hsep : F.Separates B U)
    (hs : F.MinOn S A S) (hb : B ⊆ S) (ha : U ⊆ A) : U ⊆ S := by
  by_contra hn
  have hlt : F.price (S ∪ U) < F.price S :=
    hu.join_lt hf hsep hb Subset.rfl hn
  exact hlt.not_ge (hs.le subset_union_left (union_subset hs.upper ha))

theorem MinOn.confine_lower (hu : F.MinOn B U U) (hf : F.Laws) (hs : F.Symmetric)
    (hsep : F.Separates B U) (hx : F.MinOn Z X X) (hb : Disjoint B X)
    (hz : Disjoint U Z) : Disjoint U X := by
  by_contra hn
  have hlt := hu.before_group hf hs hsep (X := X) Subset.rfl hb
    (fun h => hn h.symm)
  exact hlt.not_ge (hx.le (subset_sdiff.mpr ⟨hx.lower, hz.symm⟩) sdiff_subset)

variable [LinearOrder K] [AddCommGroup K] {M : Model α K} {π : K → R}
  {p q r t : List (Step α)} {e a : Step α} {k : K}

theorem FixedOpt.no_affected (ho : M.FixedOpt L N t) (ha : M.AgreeAbove k t q)
    (hp : M.Passage L N q) (he : e ∈ q) (hl : M.Laws) (href : M.Refines F π)
    (hf : F.Laws) (hs : F.Symmetric) (hmove : F.MovementLaw)
    (hsep : F.Separates (e.2 \ e.1) U) (hb : e.2 \ e.1 ⊂ U)
    (hm : F.MinOn (e.2 \ e.1) U U) (hu : U ⊆ N \ L) (hpU : F.permit U)
    (ha' : a ∈ t) (hk : k ≤ M.key a) : ¬ Affected U a := by
  obtain ⟨p, r, rfl⟩ := List.append_of_mem he
  exact ho.no_high_change ha hp hl href hf hs hmove hsep hb hm hu
    ((href.permit _).mpr hpU) ((ha hk).mp ha') hk

/-- The selected peak and the high step entering the anchor run block any
enlargement which would leave the child domain. -/
theorem ContainsImprovements.child (h : F.ContainsImprovements (e.2 \ e.1) (N \ L))
    (ho : M.FixedOpt L N t) (hagr : M.AgreeAbove (M.key a) t q)
    (hp : M.Passage L N q) (he : e ∈ q) (ha : a ∈ t)
    (hanchor : M.Anchor L S a.1 Z X (M.key a) p) (hprefix : ∀ b ∈ p, b ∈ t)
    (hfree : e.2 \ e.1 ⊆ S \ X) (hl : M.Laws) (href : M.Refines F π)
    (hf : F.Laws) (hs : F.Symmetric) (hmove : F.MovementLaw) :
    F.ContainsImprovements (e.2 \ e.1) (S \ X) := by
  intro U hb hpU hsep hm
  have hu := h hb hpU hsep hm
  have hprotect : ∀ ⦃b⦄, b ∈ t → M.key a ≤ M.key b → ¬ Affected U b :=
    fun _ hb' hk => ho.no_affected hagr hp he hl href hf hs hmove hsep hb hm hu hpU hb' hk
  obtain ⟨v, hv⟩ := sdiff_nonempty.mpr (hp.mem he).2.1.2
  obtain ⟨hvs, hvx⟩ := mem_sdiff.mp (hfree hv)
  have hvu := hb.1 hv
  have hua : U ⊆ a.1 := by
    by_contra hn
    apply hprotect ha le_rfl
    refine ⟨fun hd => disjoint_left.mp hd ?_ hvu, hn⟩
    exact (ho.passage.mem ha).2.1.1 (hanchor.shore.upper hvs)
  have hd : Disjoint U Z := by
    obtain ⟨l, r, hp', _, _, _, hstop⟩ := hanchor.run
    rcases hstop with ⟨rfl, _⟩ | ⟨b, hb', hbz, hk⟩
    · exact (subset_sdiff.mp hu).2
    · have hbt : b ∈ t := hprefix b (by rw [hp']; exact List.mem_append_left _ hb')
      have hbx : b.1 ⊆ X := by
        apply (ho.passage.mem hbt).2.1.1.trans
        rw [hbz]
        exact hanchor.min.lower
      by_contra hn
      apply hprotect hbt (le_of_not_gt hk)
      exact ⟨fun h => hn (by rw [← hbz]; exact h.symm), fun h => hvx (hbx (h hvu))⟩
  obtain ⟨hbs, hbx⟩ := subset_sdiff.mp hfree
  exact subset_sdiff.mpr ⟨hm.confine_upper hf hsep (href.minOn hanchor.shore) hbs hua,
    hm.confine_lower hf hs hsep (href.minOn hanchor.min.to_self) hbx hd⟩

/-- At the final reference apply the interval result inside the original
domain of permissions. -/
theorem ContainsImprovements.global_min (h : F.ContainsImprovements (e.2 \ e.1) (N \ L))
    (ho : M.FixedOpt L N t) (he : e ∈ t) (hl : M.Laws) (href : M.Refines F π)
    (hf : F.Laws) (hs : F.Symmetric) (hmove : F.MovementLaw)
    (hsep : F.Separates (e.2 \ e.1) C) (hb : e.2 \ e.1 ⊂ C)
    (hpC : F.permit C) : F.price (e.2 \ e.1) < F.price C := by
  by_contra! hle
  have hlt := lt_of_le_of_ne hle (Ne.symm (hsep Subset.rfl hb Subset.rfl))
  obtain ⟨U, hm⟩ := F.exists_minOn hb.1
  have hbu : e.2 \ e.1 ⊂ U :=
    ⟨hm.lower, fun h => (hm.le_right.trans_lt hlt).ne (congrArg F.price (h.antisymm hm.lower))⟩
  have hsep' := hsep.restrict (Subset.rfl (s := e.2 \ e.1)) hm.upper
  have hpU := hf.hered hm.upper hpC
  have hu := h hbu hpU hsep' hm.to_self
  have h₁ := ho.group_min he hl href hf hs hmove hsep' hbu hu ((href.permit _).mpr hpU)
  exact h₁.not_ge hm.le_left

end Planar.Sweep.Model
end

-- Planar.SweepOccurrence
section
/-!
# Tracking a group through substitutions

A witness records a particular movement on a passage. Complementation
and the change of shore preserve that movement exactly. We can therefore
lift a single witness all the way up a branch even when intermediate
references point in opposite directions.
-/

namespace Planar.Sweep

open Finset

variable {α R K : Type*} [DecidableEq α] {S T U V W X Y Z L N A B O : Finset α}
  {p q r : List (Step α)} {e : Step α}

/-- Some proper step of the passage has the specified moving set. -/
def HasMove (p : List (Step α)) (B : Finset α) :=
  ∃ e ∈ p, e.2 \ e.1 = B

theorem HasMove.left (h : HasMove p B) (q : List (Step α)) : HasMove (p ++ q) B := by
  obtain ⟨e, he, hb⟩ := h
  exact ⟨e, List.mem_append_left _ he, hb⟩

theorem HasMove.right (h : HasMove p B) (q : List (Step α)) : HasMove (q ++ p) B := by
  obtain ⟨e, he, hb⟩ := h
  exact ⟨e, List.mem_append_right _ he, hb⟩

theorem HasMove.reverse [Fintype α] (h : HasMove p B) : HasMove (revPass p) B := by
  obtain ⟨e, he, rfl⟩ := h
  exact ⟨revStep e, revStep_mem_revPass.mpr he, rev_movement ..⟩

namespace Model

variable {M : Model α K} {cap : K → Prop}

def Carries (M : Model α K) (cap : K → Prop) (S T B : Finset α) : Prop :=
  ∃ p, M.Passage S T p ∧ M.Under cap p ∧ HasMove p B

theorem Carries.prepend (h : M.Carries cap S T B) (hr : M.Reaches cap L S) :
    M.Carries cap L T B := by
  obtain ⟨p, hp, hb, hm⟩ := h
  obtain ⟨q, hq, hc⟩ := hr
  exact ⟨_, hq.append hp, under_append.mpr ⟨hc, hb⟩, hm.right _⟩

theorem Carries.append (h : M.Carries cap S T B) (hr : M.Reaches cap T N) :
    M.Carries cap S N B := by
  obtain ⟨p, hp, hb, hm⟩ := h
  obtain ⟨q, hq, hc⟩ := hr
  exact ⟨_, hp.append hq, under_append.mpr ⟨hb, hc⟩, hm.left _⟩

theorem Carries.reaches (h : M.Carries cap S T B) : M.Reaches cap S T := by
  obtain ⟨p, hp, hb, _⟩ := h
  exact ⟨p, hp, hb⟩

theorem Carries.free (h : M.Carries cap S T B) : B ⊆ T \ S := by
  obtain ⟨p, hp, _, e, he, rfl⟩ := h
  obtain ⟨hx, _, hy, _⟩ := hp.mem he
  exact sdiff_subset_sdiff hy hx

theorem Carries.reverse [Fintype α] (h : M.Carries cap S T B) (hs : M.StepSymmetric) :
    M.Carries cap Tᶜ Sᶜ B := by
  obtain ⟨p, hp, hb, he⟩ := h
  have hr := hp.reverse
  refine ⟨_, hr.transfer (fun _ h => h), ?_, he.reverse⟩
  intro a ha
  have hx := (hr.mem ha).2.1.1
  unfold key
  rw [← hs hx]
  exact hb _ (mem_revPass.mp ha)

variable [LinearOrder K]

/-- A movement occurs in a passage to an endpoint minimizing back to the
base. We allow all substitutes between the same endpoints. -/
def Occurs (M : Model α K) (L N : Finset α) (β : K) (B : Finset α) :=
  ∃ T, T ⊆ N ∧ M.MinOn L T T ∧ M.Carries (· < β) L T B

/-- The gap pair fits inside a capped portion of the parent. -/
def Fits (M : Model α K) (L N : Finset α) (β : K) (X S : Finset α) :=
  M.Reaches (· < β) L X ∧ ∃ T, T ⊆ N ∧ M.MinOn L T T ∧ M.Reaches (· < β) S T

theorem Fits.insert {β : K} (h : M.Fits L N β X S) (hc : M.Carries (· < β) X S B) :
    M.Occurs L N β B := by
  obtain ⟨hl, T, ht, hm, hr⟩ := h
  exact ⟨T, ht, hm, (hc.prepend hl).append hr⟩

variable [LinearOrder R] {F : Model α R} {π : K → R} {k : K} {β : R}

theorem Refines.strict_carries (h : M.Refines F π) (hc : F.Carries (· < π k) S T B) :
    M.Carries (· < k) S T B := by
  obtain ⟨p, hp, hb, he⟩ := hc
  refine ⟨_, h.passage.mpr hp, ?_, he⟩
  intro a ha
  by_contra! hge
  have hle := h.mono hge
  unfold key at hle
  rw [h.step (hp.mem ha).2.1.1] at hle
  exact (hb _ ha).not_ge hle

theorem Refines.parent_carries (h : M.Refines F π) (hk : π k < β)
    (hc : M.Carries (· < k) S T B) : F.Carries (· < β) S T B := by
  obtain ⟨p, hp, hb, he⟩ := hc
  exact ⟨_, h.passage.mp hp, (h.under hp).mp
    (hb.mono (fun _ hx => (h.mono (le_of_lt hx)).trans_lt hk)), he⟩

variable [AddCommGroup K]

theorem Carries.changeShore (hc : M.Carries cap (W ∪ O) (S ∪ O) B)
    (hl : M.Laws) (hw : W ⊆ S) (hd : Disjoint S O) :
    (M.changeShore O).Carries cap W S B := by
  obtain ⟨p, hp, hb, e, he, rfl⟩ := hc
  have hq := hp.meet hl S
  rw [shore_inter hw hd, shore_inter Subset.rfl hd] at hq
  refine ⟨_, hq.transfer (fun _ h => h), ?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha, _, rfl⟩ := mem_project.mp hx
    obtain ⟨hx, hxy, hy, _⟩ := hp.mem ha
    have hx' := subset_union_right.trans hx
    unfold key Model.changeShore
    simp only [shore_on_interval hx' (hxy.1.trans hy), shore_on_interval (hx'.trans hxy.1) hy]
    exact hb _ ha
  · obtain ⟨hx, hxy, hy, _⟩ := hp.mem he
    have hmove : (e.2 ∩ S) \ (e.1 ∩ S) = e.2 \ e.1 := by
      apply Subset.antisymm (meet_move_subset ..)
      intro a ha
      obtain ⟨hay, han⟩ := mem_sdiff.mp ha
      have has := (mem_union.mp (hy hay)).resolve_right
        (fun ho => han (hx (mem_union_right _ ho)))
      exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hay, has⟩, fun h => han (mem_inter.mp h).1⟩
    refine ⟨(e.1 ∩ S, e.2 ∩ S), mem_project.mpr ⟨e, he, ?_, rfl⟩, hmove⟩
    intro heq
    have hne := sdiff_nonempty.mpr hxy.2
    rw [← hmove, heq, Finset.sdiff_self] at hne
    exact not_nonempty_empty hne

variable [IsOrderedAddMonoid K]

theorem Carries.restore (hc : (M.changeShore O).Carries (· < M.reset O S k) W S B)
    (hl : M.Laws) (hd : Disjoint S O) : M.Carries (· < k) W S B := by
  obtain ⟨p, hp, hb, he⟩ := hc
  refine ⟨_, hp.transfer (fun _ h => h), ?_, he⟩
  intro a ha
  obtain ⟨_, hxy, hy, _⟩ := hp.mem ha
  have hle := sub_le_iff_le_add.mp (hl.step_delta hd hxy.1 hy)
  rw [add_comm] at hle
  exact hle.trans_lt (lt_sub_iff_add_lt.mp (hb _ ha))

variable [Fintype α] [AddCommGroup R] [IsOrderedAddMonoid R]

/-- Lift a particular child movement onto a low passage from the anchor
to the shore in the original signed prices. -/
theorem Anchor.lift_move (ha : M.Anchor L S A Z X k p)
    (hl : M.Laws) (hf : F.Laws) (hs : F.Separates L N) (hn : A ⊆ N)
    (href : M.Refines F π) (hsym : F.StepSymmetric) (hd : Disjoint S O)
    (hc : F.Occurs (child O S) (child O X) (F.reset O S (π k)) B) :
    M.Carries (· < k) X S B := by
  obtain ⟨U, hu, hm, hc⟩ := hc
  obtain ⟨W, hx, hw, rfl, hm', _⟩ :=
    Supported.child ⟨hc.reaches, hm⟩ hsym hf ha.subsets.2.1 hd hu
  have hs' := hs.restrict (ha.subsets.1.trans hx) (ha.shore.upper.trans hn)
  have hw' := (href.minOn_iff hf hs').mpr (hf.restore_min hd hm')
  have hXW := ha.reaches.meet hl (downward_lt _) hw' hx
  have hrev := hc.reverse hsym
  simp only [child, compl_compl] at hrev
  exact (href.strict_carries ((hrev.changeShore hf hw hd).restore hf hd)).prepend hXW

end Model

end Planar.Sweep
end

-- Planar.SweepStable
section
/-!
# Two invariants of the reference recursion

Every supported position carries the pressure invariant. Every movement
on a passage to such a position retains all of its improving supersets
inside the current free domain. The proof of the second assertion lifts
one chosen occurrence at a time and leaves all high steps unchanged.
-/

namespace Planar.Sweep.Model

open Finset

variable {α R K : Type*} [DecidableEq α] [Fintype α] [LinearOrder R] [AddCommGroup R]
  {F : Model α R} {S T U V W X Y Z L N A B O C : Finset α}
  {p q r t : List (Step α)} {e : Step α} {β : R}

structure Stable (F : Model α R) (L N : Finset α) (β : R) : Prop where
  pressure : F.Invariant L N β
  groups : ∀ ⦃B⦄, F.Occurs L N β B → F.ContainsImprovements B (N \ L)

variable [IsOrderedAddMonoid R]

theorem Stable.root (hl : F.Laws) (hs : F.Symmetric)
    (ha : ∀ B, F.permit B → B ⊆ N \ L) (β : R) : F.Stable L N β :=
  ⟨invariant_root hl hs ha _, fun _ _ => ContainsImprovements.root ha⟩

variable [LinearOrder K] {M : Model α K} {π : K → R} {k : K}

theorem Anchor.substitute (ha : M.Anchor L S A Z X k p) (hr : M.Passage S N r)
    (hc : M.Carries (· < k) X S B) :
    ∃ q, M.Passage L N q ∧ HasMove q B ∧ M.AgreeAbove k (p ++ r) q := by
  obtain ⟨a, b, rfl, ha, _, hb⟩ := ha.split
  obtain ⟨c, hpass, hlow, hm⟩ := hc
  exact ⟨a ++ c ++ r, (ha.append hpass).append hr, (hm.right _).left _,
    ((AgreeAbove.refl M k a).append (AgreeAbove.low hb hlow)).append (.refl ..)⟩

variable [AddCommGroup K] [IsOrderedAddMonoid K]

/-- Passing to a child preserves both invariants. The parent data can
come from either orientation of the same capped reference. -/
theorem Anchor.child_stable (ha : M.Anchor L S e.1 Z X (M.key e) p)
    (ho : M.FixedOpt L N (p ++ q ++ e :: r))
    (hq : M.Passage S e.1 q) (ht : M.Passage e.1 N (e :: r))
    (hl : M.Laws) (hf : F.Laws) (hs : F.Separates L N) (href : M.Refines F π)
    (hsym : F.StepSymmetric) (hmove : F.MovementLaw)
    (hd : Disjoint S O) (hk : π (M.key e) < β)
    (hparent : (F.Stable L N β ∧ F.Fits L N β X S) ∨
      (F.Stable Nᶜ Lᶜ β ∧ F.Fits Nᶜ Lᶜ β Sᶜ Xᶜ)) :
    F.Stable (child O S) (child O X) (F.reset O S (π (M.key e))) := by
  constructor
  · apply ha.child_invariant ho hq ht hl hf hs href hsym hd hk
    exact hparent.imp (fun h => ⟨h.1.pressure, h.2.1⟩) (fun h => ⟨h.1.pressure, h.2.1⟩)
  intro B hB
  have hc := ha.lift_move hl hf hs ht.subset href hsym hd hB
  have hfree := hc.free
  have hc' := href.parent_carries hk hc
  have h : F.ContainsImprovements B (N \ L) := by
    rcases hparent with ⟨hp, ht⟩ | ⟨hp, ht⟩
    · exact hp.groups (ht.insert hc')
    · have h' := hp.groups (ht.insert (hc'.reverse hsym))
      rwa [rev_movement] at h'
  rw [child_diff ha.subsets.2.1 hd]
  obtain ⟨w, hw, ⟨a, haw, rfl⟩, hagr⟩ := ha.substitute (hq.append ht) hc
  rw [List.append_assoc] at ho
  have he : e ∈ p ++ (q ++ e :: r) :=
    List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_self ..))
  exact h.child ho hagr hw haw he ha (fun _ hb => List.mem_append_left _ hb)
    hfree hl href hf hsym.states hmove

/-- A movement of the capped initialSegment is globally minimal among all its
originally permitted supersets. -/
theorem Stable.group_min (hi : F.Stable L N β)
    (ho : M.FixedOpt L N (p ++ q)) (hc : M.GainChain N ((· < β) ∘ π) L T p)
    (he : e ∈ p) (hl : M.Laws) (hf : F.Laws)
    (hs : F.Separates L N) (href : M.Refines F π) (hsym : F.Symmetric)
    (hmove : F.MovementLaw) (hsep : F.Separates (e.2 \ e.1) C)
    (hb : e.2 \ e.1 ⊂ C) (hpC : F.permit C) :
    F.price (e.2 \ e.1) < F.price C := by
  have hsup := href.supported (hc.supported hl (href.separates hs))
  have hocc : F.Occurs L N β (e.2 \ e.1) :=
    ⟨T, hc.upper ho.passage.subset, hsup.2,
      ⟨p, href.passage.mp hc.passage, (href.under hc.passage).mp hc.under, ⟨_, he, rfl⟩⟩⟩
  exact (hi.groups hocc).global_min ho (List.mem_append_left _ he) hl href hf hsym hmove hsep hb hpC

end Planar.Sweep.Model
end

-- Planar.SweepFits
section
/-!
# Both anchors stay in the capped portion

For a forward crossing this follows from the order of its gaps. For the
reverse orientation the end of the capped initialSegment is fixed outward below
the peak. The anchor cannot be earlier than this fixed position.
-/

namespace Planar.Sweep.Model

open Finset

variable {α R K : Type*} [DecidableEq α] [LinearOrder R] [LinearOrder K]
  {F : Model α R} {M : Model α K} {π : K → R}
  {S T U V W X Y Z L N A B O C : Finset α}
  {p q r t c d : List (Step α)} {β : R} {k : K}

theorem Refines.gap (h : M.Refines F π) (hg : M.Gap S T p U) : F.Gap S T p U := by
  obtain ⟨q, r, rfl, hq, hr⟩ := hg
  exact ⟨_, _, rfl, h.passage.mp hq, h.passage.mp hr⟩

theorem Fixed.weaken {cap cap' : K → Prop} (hf : M.Fixed cap S N)
    (hc : ∀ k, cap' k → cap k) : M.Fixed cap' S N := by
  rintro ⟨T, ht, hr, hlt⟩
  exact hf ⟨T, ht, hr.weaken hc, hlt⟩

theorem Fits.of_gaps (ht : T ⊆ N) (hm : F.MinOn L T T) (hb : F.Under (· < β) c)
    (hx : F.Gap L T c X) (hs : F.Gap L T c S) : F.Fits L N β X S := by
  obtain ⟨a, b, hab, ha, _⟩ := hx
  obtain ⟨u, v, huv, _, hv⟩ := hs
  have ha' := (under_append.mp (hab ▸ hb : F.Under (· < β) (a ++ b))).1
  have hv' := (under_append.mp (huv ▸ hb : F.Under (· < β) (u ++ v))).2
  exact ⟨⟨_, ha, ha'⟩, T, ht, hm, ⟨_, hv, hv'⟩⟩

variable [AddCommGroup K] [IsOrderedAddMonoid K]

theorem GainChain.fits (hc : M.GainChain N ((· < β) ∘ π) L T c)
    (ht : T ⊆ N) (hl : M.Laws) (hsep : M.Separates L N) (href : M.Refines F π)
    (hx : M.Gap L T c X) (hs : M.Gap L T c S) : F.Fits L N β X S :=
  Fits.of_gaps ht (href.minOn (hc.supported hl hsep).2)
    ((href.under hc.passage).mp hc.under) (href.gap hx) (href.gap hs)

variable [Fintype α]

omit [AddCommGroup K] [IsOrderedAddMonoid K] in
theorem Refines.symmetric_reverse (h : M.Refines F π) (hsym : F.StepSymmetric) :
    M.reverse.Refines F π :=
  ⟨h.permit, h.mono, fun _ _ hxy => (h.step (compl_subset_compl.mpr hxy)).trans (hsym hxy)⟩

omit [AddCommGroup K] [IsOrderedAddMonoid K] in
theorem Anchor.gap (ha : M.Anchor L S A Z X k p) : M.Gap L S p X := by
  obtain ⟨_, _, he, hl, hr, _⟩ := ha.split
  exact ⟨_, _, he, hl, hr⟩

theorem Anchor.fits_forward (ha : M.Anchor L S A Z X k p)
    (hr : M.Passage S N r) (hfull : p ++ r = c ++ d)
    (hc : M.GainChain N ((· < β) ∘ π) L T c) (hd : M.Passage T N d)
    (hs : M.Gap L T c S) (hl : M.Laws) (hsep : M.Separates L N)
    (href : M.Refines F π) : F.Fits L N β X S := by
  have hx := ha.gap.append hr
  rw [hfull] at hx
  exact hc.fits hd.subset hl hsep href
    (hx.before hc.passage hd (ha.subsets.2.1.trans hs.subsets.2)) hs

theorem Anchor.fits_reverse (ha : M.Anchor L S A Z X k p)
    (hr : M.Passage S N r) (hfull : revPass (p ++ r) = c ++ d)
    (hc : M.reverse.GainChain Lᶜ ((· < β) ∘ π) Nᶜ T c) (hd : M.reverse.Passage T Lᶜ d)
    (hs : M.reverse.Gap Nᶜ T c Sᶜ) (hl : M.Laws) (hsep : M.Separates L N)
    (href : M.Refines F π) (hsym : F.StepSymmetric)
    (han : A ⊆ N) (hstop : M.reverse.Fixed ((· < β) ∘ π) T Lᶜ) (hk : π k < β) :
    F.Fits Nᶜ Lᶜ β Sᶜ Xᶜ := by
  have ht := (hc.passage.finish.append hd).reverse
  rw [← hfull, revPass_revPass, reverse_reverse, compl_compl, compl_compl] at ht
  have hp : M.Passage L S p := by
    obtain ⟨a,b,rfl,h₁,h₂,_⟩ := ha.split
    exact h₁.append h₂
  have ht' := ht.before hp hr (sub_of_sub_compl hs.subsets.2)
  have hf : M.reverse.Fixed (· < k) Tᶜᶜ Lᶜ := by
    rw [compl_compl]
    exact hstop.weaken (fun _ hx => (href.mono (le_of_lt hx)).trans_lt hk)
  have hpx := ha.not_before_fixed ht' hf (hsep.restrict Subset.rfl han)
  have hxt : Xᶜ ⊆ T := by
    simpa only [compl_compl] using compl_subset_compl.mpr hpx
  have hx := (ha.gap.append hr).reverse
  rw [hfull] at hx
  exact hc.fits hd.subset hl.reverse hsep.reverse (href.symmetric_reverse hsym) hs
    (hx.before hc.passage hd hxt)

end Planar.Sweep.Model
end

-- Planar.SweepReference
section
/-!
# Canonical references with a cap

Singleton permission suffices for feasibility. There is a unique capped
reference, and a gain exists exactly when its supported initialSegment advances.
Both the reference and the initialSegment are mathematical witnesses, independent
of a particular method for computing them.
-/

namespace Planar.Sweep.Model

open Finset

variable {α R K : Type*} [DecidableEq α] {M : Model α K}
  {S T U V W X Y Z L N A B O C : Finset α}
  {p q r t c d : List (Step α)} {cap : K → Prop}

theorem singleton_passage (M : Model α K) (S : Finset α)
    (hd : Disjoint S B) (hp : ∀ a ∈ B, M.permit {a}) :
    ∃ p, M.Passage S (S ∪ B) p := by
  induction B using Finset.induction_on with
  | empty =>
    rw [union_empty]
    exact ⟨_, .nil _⟩
  | @insert a b ha ih =>
    obtain ⟨p, hp'⟩ := ih (hd.mono_right (subset_insert ..))
      (fun x hx => hp _ (mem_insert_of_mem hx))
    have has : a ∉ S := fun h => disjoint_left.mp hd h (mem_insert_self ..)
    have h₁ : S ∪ b ⊂ S ∪ insert a b := by
      exact ⟨union_subset_union_right (subset_insert ..), fun h =>
        (notMem_union.mpr ⟨has,ha⟩) (h (mem_union_right _ (mem_insert_self ..)))⟩
    have h₂ : (S ∪ insert a b) \ (S ∪ b) = {a} := by
      ext x
      by_cases h : x = a
      · subst x; simp [ha,has]
      · simp [h]
        exact fun hx hn => hx.resolve_left hn
    exact ⟨_, hp'.append (.single h₁ (by rw [h₂]; exact hp _ (mem_insert_self ..)))⟩

theorem exists_passage (M : Model α K) (hs : S ⊆ T)
    (hp : ∀ a ∈ T \ S, M.permit {a}) : ∃ p, M.Passage S T p := by
  have h := M.singleton_passage S disjoint_sdiff_self_right hp
  rwa [union_sdiff_of_subset hs] at h

theorem Passage.empty_of_same (hp : M.Passage S S p) : p = [] :=
  List.length_eq_zero_iff.mp (by have := hp.length_le; omega)

theorem Passage.prefix_unique (hp : M.Passage S T p) (hq : M.Passage S T q)
    (he : p ++ r = q ++ t) : p = q ∧ r = t := by
  rcases List.append_eq_append_iff.mp he with ⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩
  · obtain ⟨U, hp', ha⟩ := hq.split
    have := hp.endpoint hp'
    subst U
    simp [ha.empty_of_same]
  · obtain ⟨U, hq', ha⟩ := hp.split
    have := hq.endpoint hq'
    subst U
    simp [ha.empty_of_same]

variable [LinearOrder K]

structure Capped (M : Model α K) (cap : K → Prop) (L N T : Finset α)
    (c d : List (Step α)) : Prop where
  optimum : M.FixedOpt L N (c ++ d)
  chain : M.GainChain N cap L T c
  rest : M.FixedOpt T N d
  fixed : M.Fixed cap T N

theorem exists_reference (M : Model α K) (hs : S ⊆ T)
    (hp : ∀ a ∈ T \ S, M.permit {a}) : ∃ p, M.FixedOpt S T p := by
  obtain ⟨_, hp⟩ := M.exists_passage hs hp
  exact hp.exists_fixedOpt

variable [AddCommGroup K] [IsOrderedAddMonoid K]

theorem exists_capped (M : Model α K) (hn : L ⊆ N)
    (hp : ∀ a ∈ N \ L, M.permit {a}) (hl : M.Laws) (hs : M.Separates L N)
    (hk : M.SeparateKeys L N) (hc : Downward cap) :
    ∃ T c d, M.Capped cap L N T c d := by
  obtain ⟨p, ho⟩ := M.exists_reference hn hp
  obtain ⟨T, c, d, rfl, h₁, h₂, _, h₃⟩ := ho.capped_prefix hl hs hk hc
  exact ⟨T,c,d,ho,h₁,h₂,h₃⟩

theorem Capped.supported (h : M.Capped cap L N T c d) (hl : M.Laws)
    (hs : M.Separates L N) : M.Supported cap L T :=
  h.chain.supported hl hs

theorem Capped.unique (h : M.Capped cap L N T c d) (h' : M.Capped cap L N U p q)
    (hl : M.Laws) (hs : M.Separates L N) (hk : M.SeparateKeys L N)
    (hc : Downward cap) : T = U ∧ c = p ∧ d = q := by
  have ht := h.supported hl hs
  have hu := h'.supported hl hs
  have htn := h.rest.passage.subset
  have hun := h'.rest.passage.subset
  have he := (hu.largest h'.fixed hl hc hs hun ht htn).antisymm
    (ht.largest h.fixed hl hc hs htn hu hun)
  subst U
  exact ⟨rfl, h.chain.passage.prefix_unique h'.chain.passage
    (h.optimum.unique h'.optimum hk).2⟩

theorem Capped.gain_iff (h : M.Capped cap L N T c d) (hl : M.Laws)
    (hs : M.Separates L N) (hc : Downward cap) : M.Gain cap L N ↔ L ⊂ T := by
  have hm := h.supported hl hs
  have ht := h.rest.passage.subset
  constructor
  · rintro ⟨W, hw, hr, hlt⟩
    have hle := hm.best_reachable h.fixed hl hc hs ht hr hw
    exact ⟨hm.1.subset, fun h => (hle.trans_lt hlt).ne (congrArg M.price (h.antisymm hm.1.subset))⟩
  · intro hlt
    exact ⟨T, ht, hm.1, hm.2.lt_of_ssubset (hs.restrict Subset.rfl ht) Subset.rfl hlt⟩

theorem Capped.nonempty_iff (h : M.Capped cap L N T c d) (hl : M.Laws)
    (hs : M.Separates L N) (hc : Downward cap) : M.Gain cap L N ↔ c ≠ [] := by
  rw [h.gain_iff hl hs hc]
  have hp := h.chain.passage
  constructor
  · intro hlt he
    subst c
    cases hp
    exact hlt.2 Subset.rfl
  · intro hn
    refine ⟨hp.subset, fun ht => hn ?_⟩
    have := hp.subset.antisymm ht
    subst T
    exact hp.empty_of_same

theorem Capped.refined_gain [LinearOrder R] {F : Model α R} {π : K → R}
    {b : R → Prop} (h : M.Capped (b ∘ π) L N T c d)
    (href : M.Refines F π) (hl : M.Laws) (hs : F.Separates L N) (hc : Downward b) :
    F.Gain b L N ↔ c ≠ [] := by
  rw [← href.gain hs]
  exact h.nonempty_iff hl (href.separates hs) (href.downward hc)

end Planar.Sweep.Model
end

-- Planar.SweepReadRun
section
/-!
# Prefixes of a child reference

Each initialSegment retains the rest of the original capped reference as
a witness, so every departure inside it is still an admissible
recursive request.
-/

namespace Planar.Sweep

open Finset Demand Model

variable {α : Type*} [DecidableEq α] [Fintype α] {es : Edges α}
  {ds : Charges α} {perm : Finset α → Prop} {l : List α} {s t : Bool}
  {P L N U O X S D W J Z A B C : Finset α} {p q r u v : List (Step α)}
  {e : Step α} {β : Refined}

abbrev auxTest (F : Model α Refined) (U O : Finset α) (e : Step α) : Signed → Prop :=
  (· < F.reset O U (F.key e)) ∘ (fun k => (ofLex k).1)

abbrev Run (es : Edges α) (ds : Charges α) (perm : Finset α → Prop) (l : List α)
    (t : Bool) (U O X : Finset α) (e : Step α) (S : Finset α) (p q : List (Step α)) :=
  (make ds es perm l t).Capped (auxTest (refined ds es perm) U O e)
    (child O U) (child O X) S p q

structure Portion (es : Edges α) (ds : Charges α) (perm : Finset α → Prop) (l : List α)
    (t : Bool) (U O X : Finset α) (e : Step α) (S : Finset α) (p : List (Step α)) : Prop where
  chain : (make ds es perm l t).GainChain (child O X) (auxTest (refined ds es perm) U O e)
    (child O U) S p
  rest : ∃ T q r, Run es ds perm l t U O X e T (p ++ q) r

theorem Model.Capped.portion (h : Run es ds perm l t U O X e S p q) :
    Portion es ds perm l t U O X e S p :=
  ⟨h.chain,S,[],q,by rwa [List.append_nil]⟩

namespace ReadSide

variable (h : ReadSide es ds perm P l s L N U O X e)
include h

theorem start : child O U ⊆ child O X :=
  compl_subset_compl.mpr (union_subset_union_left h.shore)

theorem sep_child : (refined ds es perm).Separates (child O U) (child O X) := by
  obtain ⟨a,ha⟩ := h.nonempty
  exact refined_separates ds perm h.connected ⟨a,.inr fun hh =>
    mem_compl.mp (h.free (h.narrow hh)) ha⟩

theorem run (t : Bool) (hs : ∀ a ∈ Pᶜ, perm {a}) :
    ∃ S p q, Run es ds perm l t U O X e S p q := by
  have href := make_refines ds es perm l t
  exact (make ds es perm l t).exists_capped h.start
    (fun a ha => hs a (h.free (h.proper.1 ha)))
    (make_laws ds es h.hered l t) (href.separates h.sep_child) (make_keys ds es perm h.listed t _ _)
    (href.downward (downward_lt _))

theorem position (hp : Portion es ds perm l t U O X e S p) :
    Position (refined ds es perm) U O X e S := by
  have href := make_refines ds es perm l t
  exact ⟨hp.chain.upper h.start,href.supported (hp.chain.supported
    (make_laws ds es h.hered l t) (href.separates h.sep_child))⟩

theorem fixed_child (hp : Run es ds perm l t U O X e S p q) :
    let F := refined ds es perm
    F.Fixed (· < F.reset O U (F.key e)) S (child O X) := by
  intro F hg
  exact hp.fixed (((make_refines ds es perm l t).gain
    (h.sep_child.restrict hp.chain.passage.subset Subset.rfl)).mpr hg)

end ReadSide

theorem Portion.optimum (hp : Portion es ds perm l t U O X e S p) :
    (make ds es perm l t).FixedOpt (child O U) S p := by
  obtain ⟨_,q,r,hc⟩ := hp.rest
  have ho := hc.optimum
  rw [List.append_assoc] at ho
  obtain ⟨T,ht,hr⟩ := ho.passage.split
  have := ht.endpoint hp.chain.passage
  subst T
  exact ho.initialSegment ht hr

end Planar.Sweep
end

-- Planar.SweepReadThreshold
section
/-!
# First crossing of an auxiliary threshold

Stop after the first whole departure whose end satisfies the strict
threshold. Every earlier state, including the interior of a departure,
fails the test by the first-saving property.
-/

namespace Planar.Sweep.Model

open Finset

variable {α R J : Type*} [DecidableEq α] [Preorder R] [LinearOrder J]
  {M : Model α J} {π : J → R}
  {S T U X Y W B C D N : Finset α} {p q : List (Step α)} {θ : R} {cap : J → Prop}

theorem GainChain.truncate (h : M.GainChain N cap S T p)
    (hπ : Monotone π) (ht : π (M.price T) < θ) :
    ∃ U q r, p = q ++ r ∧ M.GainChain N cap S U q ∧ M.GainChain N cap U T r ∧
      π (M.price U) < θ ∧ ∀ a ∈ q, ¬ π (M.price a.1) < θ := by
  induction h with
  | nil => exact ⟨_,[],[],rfl,.nil _,.nil _,ht,fun _ ha => (List.not_mem_nil ha).elim⟩
  | @cons s u t p q hg hb hr ih =>
    by_cases hlt : π (M.price s) < θ
    · exact ⟨s,[],_,rfl,.nil _,.cons hg hb hr,hlt,fun _ ha => (List.not_mem_nil ha).elim⟩
    obtain ⟨W,a,b,he,h₁,h₂,hw,ha⟩ := ih ht
    refine ⟨W,p ++ a,b,by rw [he,List.append_assoc],.cons hg hb h₁,h₂,hw,?_⟩
    intro e he'
    rcases List.mem_append.mp he' with h | h
    · exact fun h' => hlt ((hπ (hg.departure.first _ h)).trans_lt h')
    · exact ha _ h

theorem GainChain.first_threshold [AddCommGroup J] [IsOrderedAddMonoid J]
    (h : M.GainChain N cap S T p)
    (hπ : Monotone π) (hs : S ⊆ N) (ht : π (M.price T) < θ)
    (hl : M.Laws) (hsep : M.Separates S N) (hk : M.SeparateKeys S N) :
    ∃ U q r, p = q ++ r ∧ M.GainChain N cap S U q ∧ M.GainChain N cap U T r ∧
      M.Sorted S N (fun X => π (M.price X) < θ) U q ∧
      ∀ a ∈ q, ¬ π (M.price a.1) < θ := by
  obtain ⟨U,q,r,he,h₁,h₂,hu,ha⟩ := h.truncate hπ ht
  exact ⟨U,q,r,he,h₁,h₂,h₁.threshold hπ hs hu ha hl hsep hk,ha⟩

end Planar.Sweep.Model
end

-- Planar.SweepReadRelease
section
/-!
# Release and the other terminal price

The terminal full price is no higher than the price of any held
position. Opposite readings stop at the first lower adjusted price.
-/

namespace Planar.Sweep

open Finset Demand Model

variable {α : Type*} [DecidableEq α] [Fintype α] {es : Edges α}
  {ds : Charges α} {perm : Finset α → Prop} {l : List α} {s t : Bool}
  {P L N U O X S D W J Z A B C : Finset α} {p q r u v : List (Step α)}
  {e : Step α} {β : Refined}

namespace ReadSide

variable (h : ReadSide es ds perm P l s L N U O X e)
include h

theorem release (hr : Run es ds perm l t U O X e S p q)
    (hot : O ⊆ D) (hw : Position (refined ds es perm) U D X e W) :
    (refined ds es perm).adjusted U O S ≤ (refined ds es perm).adjusted U D W := by
  have hl := refined_laws ds es h.hered
  have hs := (refined_symmetric ds es perm).states
  obtain ⟨V,hv,hreach,hprice⟩ :=
    hw.supported.1.restore_center hl hs hot hw.bound h.shore
  have hpos := h.position hr.portion
  have hh := hpos.supported.best_reachable (h.fixed_child hr) hl
    (downward_lt _) h.sep_child hpos.bound hreach hv
  exact (((refined ds es perm).adjusted_le U O).mpr hh).trans hprice

theorem threshold (hr : Run es ds perm l t U O X e S p q)
    (hlt : (refined ds es perm).adjusted U O S < β) :
    let F := refined ds es perm
    let M := make ds es perm l t
    ∃ W u, Portion es ds perm l t U O X e W u ∧
      M.Sorted (child O U) (child O X) (fun A => F.adjusted U O A < β) W u ∧
      ∀ a ∈ u, β ≤ F.adjusted U O a.1 := by
  intro F M
  let π := fun k : Signed => F.delta O U + (ofLex k).1
  have href := make_refines ds es perm l t
  have hπ : Monotone π := fun _ _ hle => add_le_add le_rfl (href.mono hle)
  have he (A : Finset α) : π (M.price A) = F.adjusted U O A := by
    exact congrArg (F.delta O U + ·) (href.price A)
  obtain ⟨W,a,b,heq,h₁,_,hs,ha⟩ := hr.chain.first_threshold hπ h.start
    ((he S).trans_lt hlt) (make_laws ds es h.hered l t)
    (href.separates h.sep_child) (make_keys ds es perm h.listed t _ _)
  subst p
  refine ⟨W,a,⟨h₁,S,b,q,hr⟩,?_,?_⟩
  · have hh : (fun A => π (M.price A) < β) = (fun A => F.adjusted U O A < β) := by
      funext A
      rw [he]
    rw [← hh]
    exact hs
  · intro a ha'
    rw [← he]
    exact le_of_not_gt (ha a ha')

end ReadSide

end Planar.Sweep
end

-- Planar.SweepReadParity
section
/-!
# Parity of sums of two ordinary coordinates

A sum of two cut digits determines whether the two cuts agree at
an edge. On a connected graph this determines the symmetric difference
of the two shores once its bit at one site is fixed.
-/

namespace Planar.Sweep

open Finset Demand

variable {α : Type*} [DecidableEq α] {es : Edges α}
  {ds : Charges α} {perm : Finset α → Prop}
  {X Y S O D A B C W U V J N T Z : Finset α}

private theorem transpose_iff {p q r s : Prop} :
    ((p ↔ q) ↔ (r ↔ s)) ↔ ((p ↔ r) ↔ (q ↔ s)) := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> by_cases hs : s <;>
    simp [hp,hq,hr,hs]

theorem edge_agree_iff (a b : α) (X Y : Finset α) :
    edgeFee X X (a,b) = edgeFee Y Y (a,b) ↔
      ((a ∈ X ↔ a ∈ Y) ↔ (b ∈ X ↔ b ∈ Y)) := by
  simp only [edgeFee, fee_state, bit_eq, split_pair, not_iff_not]
  exact transpose_iff

theorem edge_sum_digit (X Y : Finset α) (e : α × α) :
    0 ≤ edgeFee X X e + edgeFee Y Y e ∧ edgeFee X X e + edgeFee Y Y e < 16 := by
  have := edgeFee_digit X X e
  have := edgeFee_digit Y Y e
  omega

theorem edge_sum_propagates (hc : Connects es)
    (h : (refined ds es perm).price X + (refined ds es perm).price Y =
      (refined ds es perm).price U + (refined ds es perm).price V) (a b : α) :
    ((a ∈ X ↔ a ∈ Y) ↔ (a ∈ U ↔ a ∈ V)) ↔
      ((b ∈ X ↔ b ∈ Y) ↔ (b ∈ U ↔ b ∈ V)) := by
  have he : edgeCode es X X + edgeCode es Y Y = edgeCode es U U + edgeCode es V V :=
    congrArg (fun z => (ofLex z).2) h
  unfold edgeCode at he
  rw [← place_add,← place_add] at he
  have hf := place_inj (r := 16) (l := es) (by decide)
    (fun e _ => edge_sum_digit X Y e) (fun e _ => edge_sum_digit U V e) he
  apply hc (fun i => (i ∈ X ↔ i ∈ Y) ↔ (i ∈ U ↔ i ∈ V)) _ a b
  rintro ⟨i,j⟩ hij
  apply transpose_iff.mpr
  rw [← edge_agree_iff,← edge_agree_iff]
  change edgeFee X X (i,j) = edgeFee Y Y (i,j) ↔ edgeFee U U (i,j) = edgeFee V V (i,j)
  have h₀ := hf (i,j) hij
  have h₁ := edgeFee_digit X X (i,j)
  have h₂ := edgeFee_digit Y Y (i,j)
  have h₃ := edgeFee_digit U U (i,j)
  have h₄ := edgeFee_digit V V (i,j)
  omega

end Planar.Sweep
end

-- Planar.SweepReadDistinct
section
/-!
# Cross-side allowances are distinct

A center site has different bits in each pair of compared shores.
A pinned site has different bits in exactly one of the pairs.
These two observations exclude equality in the ordinary digits alone.
-/

namespace Planar.Sweep

open Finset Demand Model

variable {α : Type*} [DecidableEq α] {es : Edges α}
  {ds : Charges α} {perm : Finset α → Prop}
  {X Y S O D A B C W U V J N T Z P : Finset α}

theorem distinct_sum (hc : Connects es) (h₁ : ∃ a : α, a ∈ B ∧ a ∈ C ∧ a ∉ U ∧ a ∉ T)
    (h₂ : ∃ b : α, b ∉ B ∧ b ∉ C ∧ ¬ (b ∈ U ↔ b ∈ T)) :
    (refined ds es perm).price U + (refined ds es perm).price B ≠
      (refined ds es perm).price T + (refined ds es perm).price C := by
  intro he
  obtain ⟨a,ha,hb,hu,ht⟩ := h₁
  obtain ⟨b,hb',hc',hn⟩ := h₂
  have hh := edge_sum_propagates hc he a b
  simp [ha,hb,hu,ht,hb',hc'] at hh
  exact hn (not_iff_not.mp hh)

variable [Fintype α]

theorem distinct_positions (hc : Connects es) (hJ : J.Nonempty)
    (hu : Disjoint U J) (ht : Disjoint T J) (h₀ : Disjoint U T)
    (hp : P.Nonempty) (hp' : P ⊆ U ∪ T)
    (hb : J ⊆ B) (hb' : B ⊆ Pᶜ) (hc₁ : J ⊆ C) (hc₂ : C ⊆ Pᶜ) :
    (refined ds es perm).price U + (refined ds es perm).price B ≠
      (refined ds es perm).price T + (refined ds es perm).price C := by
  apply distinct_sum hc
  · obtain ⟨x,hx⟩ := hJ
    exact ⟨x,hb hx,hc₁ hx,disjoint_right.mp hu hx,disjoint_right.mp ht hx⟩
  · obtain ⟨x,hx⟩ := hp
    refine ⟨x,fun h => mem_compl.mp (hb' h) hx,fun h => mem_compl.mp (hc₂ h) hx,?_⟩
    intro he
    rcases mem_union.mp (hp' hx) with h | h
    · exact disjoint_left.mp h₀ h (he.mp h)
    · exact disjoint_left.mp h₀ (he.mpr h) h

theorem distinct_adjusted (hc : Connects es) (hu : Disjoint U T)
    (hJ : (child T U).Nonempty) (hp : P.Nonempty) (hp' : P ⊆ U ∪ T)
    (hb : child T U ⊆ B) (hb' : B ⊆ Pᶜ)
    (hc₁ : child U T ⊆ C) (hc₂ : C ⊆ Pᶜ) :
    (refined ds es perm).adjusted U T B ≠ (refined ds es perm).adjusted T U C := by
  have h₁ : Disjoint U (child T U) :=
    disjoint_left.mpr fun _ h h' => mem_compl.mp h' (mem_union_left _ h)
  have h₂ : Disjoint T (child T U) :=
    disjoint_left.mpr fun _ h h' => mem_compl.mp h' (mem_union_right _ h)
  have h₃ : child U T = child T U := by rw [child, child, union_comm]
  rw [h₃] at hc₁
  intro he
  have hs : (refined ds es perm).Symmetric := (refined_symmetric ds es perm).states
  rw [hs.adjusted,hs.adjusted,h₃,sub_add_eq_add_sub,sub_add_eq_add_sub] at he
  have h := congrArg (· + (refined ds es perm).price (child T U)) he
  rw [sub_add_cancel,sub_add_cancel] at h
  exact distinct_positions hc hJ h₁ h₂ hu hp hp' hb hb' hc₁ hc₂ h

theorem distinct_held (hc : Connects es) (hu : Disjoint U T) (ht : T ⊆ O)
    (hJ : (child O U).Nonempty) (hp : P.Nonempty) (hp' : P ⊆ U ∪ T)
    (hb : child O U ⊆ B) (hb' : B ⊆ Pᶜ) :
    (refined ds es perm).adjusted U O B ≠ (refined ds es perm).price T := by
  have h₁ : Disjoint U (child O U) :=
    disjoint_left.mpr fun _ h h' => mem_compl.mp h' (mem_union_left _ h)
  have h₂ : Disjoint T (child O U) :=
    disjoint_left.mpr fun _ h h' => mem_compl.mp h' (mem_union_right _ (ht h))
  intro he
  have hs : (refined ds es perm).Symmetric := (refined_symmetric ds es perm).states
  rw [hs.adjusted,sub_add_eq_add_sub] at he
  exact distinct_positions hc hJ h₁ h₂ hu hp hp' hb hb' Subset.rfl (hb.trans hb')
    (sub_eq_iff_eq_add.mp he)

end Planar.Sweep
end
