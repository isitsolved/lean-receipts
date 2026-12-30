import RPolyDefs
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Field

/-! Extrema of the one-dimensional slices occur on the supporting lines. -/
noncomputable section
namespace BinaryHan.Two

open Set
open scoped Topology

set_option maxHeartbeats 700000

theorem insideA_iff {i : Row} {y u : ℝ} : Inside (faceA i) y u ↔ InA i u y := by
  norm_num [Inside, faceA, List.forall_mem_cons, Face.val, unitR, InA, Span]
  constructor <;> intro h <;> repeat' apply And.intro
  all_goals linarith

theorem insideB_iff {i : Row} {z t : ℝ} : Inside (faceB i) z t ↔ InB i t z := by
  norm_num [Inside, faceB, List.forall_mem_cons, Face.val, unitR, InB, Span]
  constructor <;> intro h <;> repeat' apply And.intro
  all_goals linarith

private theorem closed_slice (l : List Face) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    IsClosed {x | Inside l (f x) (g x)} := by
  induction l with
  | nil => simp [Inside]
  | cons a l ih =>
    simp only [Inside, List.forall_mem_cons] at ih ⊢
    have ha : Continuous (fun x => a.val (f x) (g x)) :=
      (continuous_const.mul hf).add (continuous_const.mul hg)
    exact (isClosed_le continuous_const ha).inter ih

private theorem open_strict (l : List Face) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    IsOpen {x | ∀ a ∈ l, unitR a.d < a.val (f x) (g x)} := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.forall_mem_cons]
    have ha : Continuous (fun x => a.val (f x) (g x)) :=
      (continuous_const.mul hf).add (continuous_const.mul hg)
    exact (isOpen_lt continuous_const ha).inter ih

private theorem extremes {l : List Face} {f g : ℝ → ℝ} {x a b : ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (h : Inside l (f x) (g x))
    (bound : ∀ w, Inside l (f w) (g w) → w ∈ Icc a b) :
    ∃ u v, Rim l (f u) (g u) ∧ Rim l (f v) (g v) ∧ u ≤ x ∧ x ≤ v := by
  let K := {w | Inside l (f w) (g w)}
  have hc : IsCompact K :=
    isCompact_Icc.of_isClosed_subset (closed_slice l hf hg) (fun {w} hw => bound w hw)
  have hint (w : ℝ) (hw : w ∈ K) (he : ¬ Rim l (f w) (g w)) :
      ∃ p q, p < w ∧ w < q ∧ p ∈ K ∧ q ∈ K := by
    have ho := open_strict l hf hg
    have hs : ∀ c ∈ l, unitR c.d < c.val (f w) (g w) := by
      intro c hc'
      exact lt_of_le_of_ne (hw c hc') (fun e => he ⟨hw,c,hc',e⟩)
    have hm : K ∈ 𝓝 w :=
      Filter.mem_of_superset (ho.mem_nhds hs) (fun _ hv c hcl => le_of_lt (hv c hcl))
    obtain ⟨p,q,⟨hp,hq⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hm
    obtain ⟨p',l₁,l₂⟩ := exists_between hp
    obtain ⟨q',h₁,h₂⟩ := exists_between hq
    exact ⟨p',q',l₂,h₁,hsub ⟨l₁,l₂.trans hq⟩,hsub ⟨hp.trans h₁,h₂⟩⟩
  obtain ⟨u,hu⟩ := hc.exists_isLeast ⟨x,h⟩
  obtain ⟨v,hv⟩ := hc.exists_isGreatest ⟨x,h⟩
  refine ⟨u,v,?_,?_,hu.2 h,hv.2 h⟩
  · by_contra he
    obtain ⟨p,_,hpu,_,hp,_⟩ := hint u hu.1 he
    exact (hu.2 hp).not_gt hpu
  · by_contra he
    obtain ⟨_,q,_,hvq,_,hq⟩ := hint v hv.1 he
    exact (hv.2 hq).not_gt hvq

private theorem span_icc {a b : ℤ} {x : ℝ} (h : Span a b x) :
    x ∈ Icc (unitR a) (unitR b) := by
  unfold Span at h
  unfold unitR
  constructor <;> linarith

theorem rimA {i : Row} {y u : ℝ} (h : InA i u y) :
    ∃ a b, Rim (faceA i) y a ∧ Rim (faceA i) y b ∧ a ≤ u ∧ u ≤ b := by
  exact extremes (f := fun _ => y) (g := id) (x := u) (a := unitR i.ul) (b := unitR i.uh)
    continuous_const continuous_id (insideA_iff.mpr h)
    (fun _ hv => span_icc (insideA_iff.mp hv).1)

theorem rimB {i : Row} {z t : ℝ} (hz : -2 < unitR i.zl) (h : InB i t z) :
    ∃ a b c d, Rim (faceB i) a b ∧ Rim (faceB i) c d ∧ b*(a+2) = t*(z+2) ∧
      d*(c+2) = t*(z+2) ∧ a ≤ z ∧ z ≤ c := by
  let g : ℝ → ℝ := fun x => t*(z+2)/(max x (unitR i.zl)+2)
  have hg : Continuous g := by
    refine continuous_const.div ((continuous_id.max continuous_const).add continuous_const) ?_
    intro x
    change max x (unitR i.zl) + 2 ≠ 0
    linarith [le_max_right x (unitR i.zl)]
  have hz' := (span_icc h.2.2.1).1
  have he : g z = t := by
    unfold g
    rw [max_eq_left hz']
    exact mul_div_cancel_right₀ _ (by linarith)
  have hi : Inside (faceB i) z (g z) := he.symm ▸ insideB_iff.mpr h
  have bd : ∀ x, Inside (faceB i) x (g x) → x ∈ Icc (unitR i.zl) (unitR i.zh) :=
    fun _ hx => span_icc (insideB_iff.mp hx).2.2.1
  have eq (x : ℝ) (hx : Rim (faceB i) x (g x)) : g x*(x+2)=t*(z+2) := by
    have hl := (bd x hx.1).1
    unfold g
    rw [max_eq_left hl]
    exact div_mul_cancel₀ _ (by linarith)
  obtain ⟨a,c,ha,hc,hl,hr⟩ := extremes (x := z) continuous_id hg hi bd
  exact ⟨a,g a,c,g c,ha,hc,eq a ha,eq c hc,hl,hr⟩

end BinaryHan.Two
