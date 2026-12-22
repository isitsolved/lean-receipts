import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Tactic
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section
/-!
# Level crossings for complex polynomial tests

The level crossings bound the complexity of the clipped polynomial tests.
Constants may depend on the clipping height and resolution, never on the
coefficients. Real levels are encoded by conjugating the coefficients.
-/

namespace LocalisationII

def clip (L u : ℝ) : ℝ := max (-L) (min u L)

def cap (L : ℝ) (z : ℂ) : ℂ := ⟨clip L z.re, clip L z.im⟩

def val (p : ℂ[X]) (x : ℝ) : ℂ := p.eval (x : ℂ)

theorem val_cont (p : ℂ[X]) : Continuous (val p) :=
  p.continuous.comp Complex.continuous_ofReal

theorem cap_cont (L : ℝ) : Continuous (cap L) := by
  have e : cap L = fun z : ℂ => (clip L z.re : ℂ) + (clip L z.im : ℂ)*Complex.I := by
    funext z
    apply Complex.ext <;> simp [cap]
  rw [e]
  unfold clip
  fun_prop

theorem clip_le {L : ℝ} (hL : 0 ≤ L) (u : ℝ) : |clip L u| ≤ L :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

theorem cap_le {L : ℝ} (hL : 0 ≤ L) (z : ℂ) : ‖cap L z‖ ≤ 2 * L := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [two_mul]
  exact add_le_add (clip_le hL _) (clip_le hL _)

theorem cap_eq {L : ℝ} {z : ℂ} (hz : ‖z‖ ≤ L) : cap L z = z := by
  have c (u : ℝ) (hu : |u| ≤ ‖z‖) : clip L u = u := by
    obtain ⟨a,b⟩ := abs_le.mp (hu.trans hz)
    exact (congrArg (max (-L)) (min_eq_left b)).trans (max_eq_right a)
  exact Complex.ext (c _ (Complex.abs_re_le_norm z)) (c _ (Complex.abs_im_le_norm z))

private def level (p : ℂ[X]) (a : ℝ) : ℂ[X] :=
  p + p.map (starRingEnd ℂ) - C ((2*a : ℝ) : ℂ)

private theorem level_deg (p : ℂ[X]) (a : ℝ) : (level p a).natDegree ≤ p.natDegree :=
  (natDegree_sub_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le le_rfl natDegree_map_le)) (by rw [natDegree_C]; exact Nat.zero_le _))

private theorem level_root (p : ℂ[X]) (a x : ℝ) :
    (level p a).IsRoot (x : ℂ) ↔ (val p x).re = a := by
  have e := eval_map_apply (p := p) (starRingEnd ℂ) (x : ℂ)
  rw [Complex.conj_ofReal] at e
  rw [IsRoot.def, level, eval_sub, eval_C, eval_add, e, Complex.add_conj, sub_eq_zero,
    Complex.ofReal_inj]
  simp [val]

private def marks (p : ℂ[X]) (F : Finset ℝ) : Finset ℝ :=
  F.biUnion fun a => (level p a).roots.toFinset.image Complex.re

private theorem marks_card (p : ℂ[X]) (F : Finset ℝ) :
    (marks p F).card ≤ F.card * p.natDegree :=
  Finset.card_biUnion_le_card_mul _ _ _ fun a _ =>
    Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans
      ((card_roots' _).trans (level_deg p a)))

private theorem crossed {p : ℂ[X]} {F : Finset ℝ} {a x y L : ℝ} (ha : a ∈ F)
    (hx : clip L (val p x).re < a) (hy : a < clip L (val p y).re) :
    ∃ z ∈ marks p F, z ∈ uIcc x y := by
  obtain ⟨l, lx⟩ := max_lt_iff.mp hx
  obtain ⟨ry, r⟩ := lt_min_iff.mp ((lt_max_iff.mp hy).resolve_left (not_lt.mpr l.le))
  have rx := (min_lt_iff.mp lx).resolve_right (not_lt.mpr r.le)
  have hn : level p a ≠ 0 := by
    intro h
    apply rx.ne
    rw [← level_root, h]
    simp
  have hc := Complex.continuous_re.comp (val_cont p)
  obtain ⟨z, hz, he⟩ := intermediate_value_uIcc (a := x) (b := y) hc.continuousOn
    (show a ∈ uIcc (val p x).re (val p y).re from
      mem_uIcc.mpr (Or.inl ⟨rx.le, ry.le⟩))
  refine ⟨z, Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨(z : ℂ), ?_, rfl⟩⟩, hz⟩
  exact Multiset.mem_toFinset.mpr ((mem_roots hn).mpr ((level_root p a z).mpr he))

private theorem real_marks {L d : ℝ} (hL : 0 ≤ L) (hd : 0 < d) :
    ∃ K : ℕ, ∀ p : ℂ[X], ∃ S : Finset ℝ, S.card ≤ K * p.natDegree ∧
      ∀ x y : ℝ, d ≤ |clip L (val p x).re - clip L (val p y).re| →
        ∃ z ∈ S, z ∈ uIcc x y := by
  obtain ⟨T, _, hf, hcov⟩ := (isCompact_Icc (a := -L) (b := L)).finite_cover_balls
    (show 0 < d/4 by positivity)
  refine ⟨hf.toFinset.card, fun p => ⟨marks p hf.toFinset, marks_card _ _, ?_⟩⟩
  have step (x y : ℝ) (h : clip L (val p x).re + d ≤ clip L (val p y).re) :
      ∃ z ∈ marks p hf.toFinset, z ∈ uIcc x y := by
    let u := clip L (val p x).re
    let v := clip L (val p y).re
    change u + d ≤ v at h
    have hu : -L ≤ u ∧ u ≤ L := abs_le.mp (clip_le hL _)
    have hv : -L ≤ v ∧ v ≤ L := abs_le.mp (clip_le hL _)
    obtain ⟨a, ha, hnear⟩ := mem_iUnion₂.mp
      (hcov (show (u+v)/2 ∈ Icc (-L) L from ⟨by linarith, by linarith⟩))
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hnear
    exact crossed (hf.mem_toFinset.mpr ha) (show u < a by linarith)
      (show a < v by linarith)
  intro x y h
  rcases le_total (clip L (val p x).re) (clip L (val p y).re) with hxy | hyx
  · rw [abs_of_nonpos (sub_nonpos.mpr hxy)] at h
    exact step x y (by linarith)
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)] at h
    rw [uIcc_comm]
    exact step y x (by linarith)

/-- One finite set detects every large change, for all endpoint pairs at once. -/
theorem crossing_count {L d : ℝ} (hL : 0 ≤ L) (hd : 0 < d) :
    ∃ K : ℕ, ∀ p : ℂ[X], ∃ S : Finset ℝ, S.card ≤ K * p.natDegree ∧
      ∀ x y : ℝ, d ≤ ‖cap L (val p x) - cap L (val p y)‖ →
        ∃ z ∈ S, z ∈ uIcc x y := by
  obtain ⟨k, hk⟩ := real_marks hL (show 0 < d/2 by positivity)
  refine ⟨k+k, fun p => ?_⟩
  let q := C (-Complex.I) * p
  have hq : q.natDegree ≤ p.natDegree := by
    exact (natDegree_mul_le ..).trans (by rw [natDegree_C, zero_add])
  have hei (x : ℝ) : (val q x).re = (val p x).im := by simp [val, q, Complex.mul_re]
  obtain ⟨A, ha, hA⟩ := hk p
  obtain ⟨B, hb, hB⟩ := hk q
  refine ⟨A ∪ B, ?_, ?_⟩
  · rw [add_mul]
    exact (Finset.card_union_le A B).trans
      (add_le_add ha (hb.trans (Nat.mul_le_mul_left _ hq)))
  intro x y h
  have hh := h.trans (Complex.norm_le_abs_re_add_abs_im _)
  simp only [Complex.sub_re, Complex.sub_im, cap] at hh
  by_cases hu : d/2 ≤ |clip L (val p x).re - clip L (val p y).re|
  · obtain ⟨z, hz, hzx⟩ := hA x y hu
    exact ⟨z, Finset.mem_union.mpr (Or.inl hz), hzx⟩
  · obtain ⟨z, hz, hzx⟩ := hB x y (by rw [hei, hei]; linarith)
    exact ⟨z, Finset.mem_union.mpr (Or.inr hz), hzx⟩

/-- Intervals of radius |s| around the detected crossings. -/
def bad (S : Finset ℝ) (s : ℝ) : Set ℝ := ⋃ z ∈ S, Icc (z-|s|) (z+|s|)

theorem bad_meas (S : Finset ℝ) (s : ℝ) : MeasurableSet (bad S s) :=
  S.measurableSet_biUnion fun _ _ => measurableSet_Icc

theorem bad_size (S : Finset ℝ) (s : ℝ) :
    volume (bad S s) ≤ ENNReal.ofReal (S.card * (2 * |s|)) := by
  apply (measure_biUnion_finset_le S (fun z => Icc (z-|s|) (z+|s|))).trans
  simp only [Real.volume_Icc, show ∀ z : ℝ, z + |s| - (z - |s|) = 2 * |s| by intro z; ring,
    Finset.sum_const, ← nsmul_eq_mul, ENNReal.ofReal_nsmul]
  exact le_rfl

theorem bad_of_between {S : Finset ℝ} {x s : ℝ}
    (h : ∃ z ∈ S, z ∈ uIcc x (x+s)) : x ∈ bad S s := by
  obtain ⟨z, hz, hu⟩ := h
  refine mem_iUnion₂.mpr ⟨z, hz, ?_⟩
  have h₁ := le_abs_self s
  have h₂ := neg_le_abs s
  rcases mem_uIcc.mp hu with h | h <;> constructor <;> linarith

end LocalisationII
