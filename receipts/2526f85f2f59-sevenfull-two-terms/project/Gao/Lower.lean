import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The diagonal and the first contact parameter

Here `F q` denotes a function *including* its continuous endpoint values.
The minimum defining `B` in the paper is taken on the closed interval.
The strict inequality being classified is on the open interval.
-/

open Set Filter
open scoped Topology

namespace Gao

noncomputable def lowerMin (F : ℝ → ℝ → ℝ) (q : ℝ) : ℝ :=
  sInf ((fun s => F q s - s) '' Icc 0 1)

variable {F : ℝ → ℝ → ℝ} {q b d : ℝ} {T : Set ℝ}

/-- Compactness gives attainment and bounds for the minimum. -/
theorem lowerMin_attained (hc : ContinuousOn (F q) (Icc 0 1)) :
    ∃ s ∈ Icc (0 : ℝ) 1, lowerMin F q = F q s - s ∧
      ∀ t ∈ Icc (0 : ℝ) 1, F q s - s ≤ F q t - t :=
  isCompact_Icc.exists_sInf_image_eq_and_le (nonempty_Icc.mpr zero_le_one)
    (hc.sub continuousOn_id)

theorem lowerMin_le (hc : ContinuousOn (F q) (Icc 0 1)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    lowerMin F q ≤ F q s - s := by
  obtain ⟨t, _, ht, hmin⟩ := lowerMin_attained hc
  exact ht.trans_le (hmin s hs)

theorem lowerMin_pos_iff (hc : ContinuousOn (F q) (Icc 0 1)) :
    0 < lowerMin F q ↔ ∀ s ∈ Icc (0 : ℝ) 1, s < F q s := by
  constructor
  · exact fun h _ hs => sub_pos.mp (h.trans_le (lowerMin_le hc hs))
  · intro h
    obtain ⟨s, hs, he, _⟩ := lowerMin_attained hc
    exact he.symm ▸ sub_pos.mpr (h s hs)

/-- Restrict both variables to subtypes before applying the theorem on
continuous minima. No regularity outside the indicated rectangle is needed. -/
theorem lowerMin_continuousOn
    (hc : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (T ×ˢ Icc 0 1)) :
    ContinuousOn (lowerMin F) T := by
  let g : T → Icc (0 : ℝ) 1 → ℝ := fun x s => F x s - s
  have hg : Continuous (fun p : T × Icc (0 : ℝ) 1 => g p.1 p.2) := by
    have hmap : Continuous (fun p : T × Icc (0 : ℝ) 1 => (p.1.val, p.2.val)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)
    exact (hc.comp_continuous hmap (fun p => ⟨p.1.property, p.2.property⟩)).sub
      (continuous_subtype_val.comp continuous_snd)
  have he : T.restrict (lowerMin F) = fun x => sInf (g x '' univ) := by
    funext x
    change sInf ((fun s => F x s - s) '' Icc 0 1) = _
    apply congrArg sInf
    ext y
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨⟨s, hs⟩, mem_univ _, rfl⟩
    · rintro ⟨s, _, rfl⟩
      exact ⟨s, s.property, rfl⟩
  rw [continuousOn_iff_continuous_restrict, he]
  exact isCompact_univ.continuous_sInf (f := g) hg

/-- If the parameter dependence is strictly decreasing at all points,
including the endpoints, the minimum is also strictly decreasing. -/
theorem lowerMin_strictAntiOn
    (hc : ∀ x ∈ T, ContinuousOn (F x) (Icc 0 1))
    (ha : ∀ s ∈ Icc (0 : ℝ) 1, StrictAntiOn (fun x => F x s) T) :
    StrictAntiOn (lowerMin F) T := by
  intro x hx y hy hxy
  obtain ⟨s, hs, he, _⟩ := lowerMin_attained (hc x hx)
  exact (lowerMin_le (hc y hy) hs).trans_lt
    ((sub_lt_sub_right (ha s hs hx hy hxy) s).trans_eq he.symm)

/-- A contact at the left endpoint with derivative below one already
forces a strictly negative minimum, attained or bettered in the interval. -/
theorem lowerMin_neg_of_deriv (hc : ContinuousOn (F b) (Icc 0 1))
    (hb0 : F b 0 = 0) (hbd : HasDerivAt (F b) d 0) (hd : d < 1) :
    lowerMin F b < 0 := by
  have hslope := (hasDerivAt_iff_tendsto_slope_left_right.mp hbd).2.eventually_lt_const hd
  obtain ⟨s, hs, hlt⟩ := ((eventually_mem_set.mpr
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one))).and hslope).exists
  rw [slope_def_field, hb0, sub_zero, sub_zero, div_lt_iff₀ hs.1, one_mul] at hlt
  exact (lowerMin_le hc (Ioo_subset_Icc_self hs)).trans_lt (sub_neg.mpr hlt)

/-- At an interior contact, the derivative equals the slope of the diagonal.
Strict convexity rules out a second contact, even without a derivative test
at the second point. -/
theorem diagonal_contact {f : ℝ → ℝ} {s : ℝ}
    (hcv : StrictConvexOn ℝ (Ioo 0 1) f) (hdiff : DifferentiableOn ℝ f (Ioo 0 1))
    (hge : ∀ t ∈ Icc (0 : ℝ) 1, t ≤ f t) (hs : s ∈ Ioo (0 : ℝ) 1) (he : f s = s) :
    deriv f s = 1 ∧ ∀ t ∈ Ioo (0 : ℝ) 1, f t = t → t = s := by
  constructor
  · have hmin : IsMinOn (fun t => f t - t) (Icc 0 1) s := by
      intro t ht
      change f s - s ≤ f t - t
      rw [he, sub_self]
      exact sub_nonneg.mpr (hge t ht)
    have hl := hmin.isLocalMin (Icc_mem_nhds hs.1 hs.2)
    have hf := (hdiff s hs).differentiableAt (isOpen_Ioo.mem_nhds hs)
    exact sub_eq_zero.mp (hl.hasDerivAt_eq_zero (hf.hasDerivAt.sub (hasDerivAt_id' s)))
  · intro t ht het
    by_contra hne
    have hp : 0 < (1 / 2 : ℝ) := by norm_num
    have hu : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    have hlt := hcv.2 ht hs hne hp hp hu
    rw [het, he] at hlt
    exact (not_lt_of_ge (hge _ (Ioo_subset_Icc_self (hcv.1 ht hs hp.le hp.le hu)))) hlt

/-- From the sign at parameter one and the derivative test at `b`, obtain
the lower threshold, the unique tangency and the full open parameter range.
Only interior strict decrease in the parameter is needed for this version. -/
theorem lower_threshold
    (hb : 1 < b)
    (hc : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Icc 1 b ×ˢ Icc 0 1))
    (hanti : ∀ s ∈ Ioo (0 : ℝ) 1, StrictAntiOn (fun q => F q s) (Ioi 0))
    (h1 : ∀ s ∈ Icc (0 : ℝ) 1, s < F 1 s)
    (hb0 : F b 0 = 0) (hbd : HasDerivAt (F b) d 0) (hd : d < 1)
    (hend : ∀ q ∈ Ioo 1 b, 0 < F q 0 ∧ 1 < F q 1)
    (hcv : ∀ q ∈ Ioo 1 b, StrictConvexOn ℝ (Ioo 0 1) (F q))
    (hdiff : ∀ q ∈ Ioo 1 b, DifferentiableOn ℝ (F q) (Ioo 0 1)) :
    ∃ L ∈ Ioo 1 b, lowerMin F L = 0 ∧
      (∀ s ∈ Icc (0 : ℝ) 1, s ≤ F L s) ∧
      (∃! s, s ∈ Ioo (0 : ℝ) 1 ∧ F L s = s ∧ deriv (F L) s = 1) ∧
      (∀ q > 0, (∀ s ∈ Ioo (0 : ℝ) 1, s < F q s) ↔ q < L) := by
  have hslice : ∀ x ∈ Icc 1 b, ContinuousOn (F x) (Icc 0 1) := by
    intro x hx
    exact hc.comp (Continuous.prodMk_right x).continuousOn (fun _ hs => ⟨hx, hs⟩)
  have hpos := (lowerMin_pos_iff (hslice 1 (left_mem_Icc.mpr hb.le))).mpr h1
  have hneg := lowerMin_neg_of_deriv (hslice b (right_mem_Icc.mpr hb.le)) hb0 hbd hd
  obtain ⟨L, hL, hzero⟩ := intermediate_value_Ioo' hb.le (lowerMin_continuousOn hc) ⟨hneg, hpos⟩
  have hLc := hslice L (Ioo_subset_Icc_self hL)
  have hLp : 0 < L := zero_lt_one.trans hL.1
  have hge : ∀ s ∈ Icc (0 : ℝ) 1, s ≤ F L s :=
    fun _ hs => sub_nonneg.mp (hzero.symm.trans_le (lowerMin_le hLc hs))
  obtain ⟨s, hs, he, _⟩ := lowerMin_attained hLc
  have heq := sub_eq_zero.mp (he.symm.trans hzero)
  have hi : s ∈ Ioo (0 : ℝ) 1 := by
    rcases hs.1.eq_or_lt with h | h
    · subst s
      exact ((hend L hL).1.ne' heq).elim
    rcases hs.2.eq_or_lt with h' | h'
    · subst s
      exact ((hend L hL).2.ne' heq).elim
    exact ⟨h, h'⟩
  obtain ⟨hder, huniq⟩ := diagonal_contact (hcv L hL) (hdiff L hL) hge hi heq
  refine ⟨L, hL, hzero, hge, ⟨s, ⟨hi, heq, hder⟩, fun t ht => huniq t ht.1 ht.2.1⟩, ?_⟩
  intro q hq
  constructor
  · intro h
    by_contra! hLq
    have hle : F q s ≤ F L s := (hanti s hi).antitoneOn hLp hq hLq
    exact (h s hi).not_ge (hle.trans_eq heq)
  · intro hqL t ht
    exact (hge t (Ioo_subset_Icc_self ht)).trans_lt (hanti t ht hq hLp hqL)

end Gao
