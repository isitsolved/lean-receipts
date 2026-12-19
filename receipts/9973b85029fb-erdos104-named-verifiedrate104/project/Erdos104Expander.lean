import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite, nonrecursive dense expander extraction for labelled record tables. -/

namespace Erdos104Expander
open Finset

variable {V E : Type} [DecidableEq V] [DecidableEq E]

def internal (edges : Finset E) (support : E → Finset V) (W : Finset V) : Finset E :=
  edges.filter (fun e => support e ⊆ W)

def across (edges : Finset E) (support : E → Finset V) (U W : Finset V) : Finset E :=
  internal edges support (U ∪ W) \ (internal edges support U ∪ internal edges support W)

def degree (edges : Finset E) (support : E → Finset V) (W : Finset V) (v : V) : ℕ :=
  ((internal edges support W).filter (fun e => v ∈ support e)).card

omit [DecidableEq E] in
private theorem internal_mono (edges : Finset E) (support : E → Finset V)
    {U W : Finset V} (h : U ⊆ W) :
    internal edges support U ⊆ internal edges support W := by
  intro e he
  exact mem_filter.mpr ⟨(mem_filter.mp he).1,(mem_filter.mp he).2.trans h⟩

omit [DecidableEq E] in
private theorem internal_disjoint (edges : Finset E) (support : E → Finset V)
    (ne : ∀ e ∈ edges, (support e).Nonempty) {U W : Finset V} (h : Disjoint U W) :
    Disjoint (internal edges support U) (internal edges support W) := by
  rw [Finset.disjoint_left]
  intro e he hf
  obtain ⟨v,hv⟩ := ne e (mem_filter.mp he).1
  exact Finset.disjoint_left.mp h ((mem_filter.mp he).2 hv) ((mem_filter.mp hf).2 hv)

private theorem card_across (edges : Finset E) (support : E → Finset V)
    (ne : ∀ e ∈ edges, (support e).Nonempty) {U W : Finset V} (h : Disjoint U W) :
    (across edges support U W).card +
      (internal edges support U).card + (internal edges support W).card =
        (internal edges support (U ∪ W)).card := by
  have hin : internal edges support U ∪ internal edges support W ⊆
      internal edges support (U ∪ W) := union_subset (internal_mono edges support subset_union_left)
    (internal_mono edges support subset_union_right)
  have hh := card_sdiff_add_card_eq_card hin
  rw [card_union_of_disjoint (internal_disjoint edges support ne h)] at hh
  simpa only [across, Nat.add_assoc] using hh

private noncomputable def value (edges : Finset E) (support : E → Finset V) (γ : ℝ) (W : Finset V) : ℝ :=
  (internal edges support W).card - γ * (W.card : ℝ)^2 / 2

private noncomputable def score (edges : Finset E) (support : E → Finset V) (γ : ℝ) (W : Finset V) : ℝ :=
  value edges support γ W / (W.card : ℝ)

private theorem singleton_degree_lb (edges : Finset E) (support : E → Finset V)
    {W : Finset V} {v : V} (hv : v ∈ W) :
    (across edges support {v} (W.erase v)).card ≤ degree edges support W v := by
  apply card_le_card
  intro e he
  have hunion : {v} ∪ W.erase v = W := by
    ext a
    simp only [mem_union, mem_singleton, mem_erase]
    exact ⟨fun ha => ha.elim (fun h => h.symm ▸ hv) And.right,
      fun ha => or_iff_not_imp_left.mpr (fun h => ⟨h,ha⟩)⟩
  rw [across, hunion, mem_sdiff] at he
  refine mem_filter.mpr ⟨he.1,?_⟩
  by_contra hn
  apply he.2
  apply mem_union_right
  refine mem_filter.mpr ⟨(mem_filter.mp he.1).1,?_⟩
  intro a ha
  exact mem_erase.mpr ⟨fun h => hn (h ▸ ha), (mem_filter.mp he.1).2 ha⟩

/-- Preserve the literal induced record set, with no new edges or changes to edge labels. -/
theorem extract (edges : Finset E) (support : E → Finset V)
    (ne : ∀ e ∈ edges, (support e).Nonempty) (B : Finset V) (hB : B.Nonempty)
    (γ : ℝ) (hγ : 0 < γ)
    (dense : γ * (B.card : ℝ)^2 ≤ (internal edges support B).card) :
    ∃ W : Finset V, W ⊆ B ∧ W.Nonempty ∧
      (γ * B.card / 2) * W.card ≤ (internal edges support W).card ∧
      (∀ U Z : Finset V, Disjoint U Z → U ∪ Z = W →
        γ * U.card * Z.card ≤ (across edges support U Z).card) ∧
      (∀ v ∈ W, γ * ((W.erase v).card : ℝ) ≤ degree edges support W v) := by
  classical
  let candidates : Finset (Finset V) := B.powerset.erase ∅
  have hBm : B ∈ candidates := by
    exact mem_erase.mpr ⟨hB.ne_empty, mem_powerset.mpr (Subset.refl _)⟩
  obtain ⟨W,hW,hmax⟩ := exists_max_image candidates (score edges support γ) ⟨B,hBm⟩
  have hpW := mem_erase.mp hW
  have hWB : W ⊆ B := mem_powerset.mp hpW.2
  have hnW : W.Nonempty := nonempty_iff_ne_empty.mpr hpW.1
  have hpos (A : Finset V) (hA : A.Nonempty) : (0 : ℝ) < A.card := by
    exact_mod_cast card_pos.mpr hA
  have hBs : γ * B.card / 2 ≤ score edges support γ B := by
    apply (le_div_iff₀ (hpos B hB)).mpr
    unfold value
    linarith [dense]
  have hWlower := hBs.trans (hmax B hBm)
  have hWvalue : (γ * B.card / 2) * W.card ≤ value edges support γ W :=
    (le_div_iff₀ (hpos W hnW)).mp hWlower
  have hWdens : (γ * B.card / 2) * W.card ≤ (internal edges support W).card := by
    unfold value at hWvalue
    linarith [div_nonneg (mul_nonneg (le_of_lt hγ) (sq_nonneg (W.card : ℝ))) (by norm_num : (0:ℝ) ≤ 2)]
  have hcut (U Z : Finset V) (hd : Disjoint U Z) (hu : U ∪ Z = W) :
      γ * U.card * Z.card ≤ (across edges support U Z).card := by
    by_cases hU : U.Nonempty
    · by_cases hZ : Z.Nonempty
      · have hUk : U ∈ candidates := mem_erase.mpr ⟨hU.ne_empty,
          mem_powerset.mpr (subset_union_left.trans (hu ▸ hWB))⟩
        have hZk : Z ∈ candidates := mem_erase.mpr ⟨hZ.ne_empty,
          mem_powerset.mpr (subset_union_right.trans (hu ▸ hWB))⟩
        have hscoreA (A : Finset V) (hA : A.Nonempty) (hAk : A ∈ candidates) :
            value edges support γ A ≤ score edges support γ W * A.card :=
          (div_le_iff₀ (hpos A hA)).mp (hmax _ hAk)
        have hvU := hscoreA U hU hUk
        have hvZ := hscoreA Z hZ hZk
        have hmul : score edges support γ W * ↑W.card = value edges support γ W := by
          exact div_mul_cancel₀ _ (ne_of_gt (hpos W hnW))
        have hn : (W.card : ℝ) = (U.card : ℝ) + (Z.card : ℝ) := by
          exact_mod_cast (hu ▸ card_union_of_disjoint hd)
        have hc : ((across edges support U Z).card : ℝ) +
            (internal edges support U).card + (internal edges support Z).card =
            (internal edges support W).card := by
          exact_mod_cast (hu ▸ card_across edges support ne hd)
        have hv : value edges support γ U + value edges support γ Z ≤ value edges support γ W := by
          rw [← hmul, hn, mul_add]
          exact add_le_add hvU hvZ
        unfold value at hv
        rw [hn] at hv
        nlinarith only [hv,hc]
      · simp [Finset.not_nonempty_iff_eq_empty.mp hZ]
    · simp [Finset.not_nonempty_iff_eq_empty.mp hU]
  refine ⟨W,hWB,hnW,hWdens,hcut,?_⟩
  intro v hv
  have hd : Disjoint ({v} : Finset V) (W.erase v) := by simp
  have hu : ({v} : Finset V) ∪ W.erase v = W := by simp [Finset.insert_erase hv]
  have hd' := hcut {v} (W.erase v) hd hu
  have hsub : ((across edges support {v} (W.erase v)).card : ℝ) ≤ degree edges support W v := by
    exact_mod_cast singleton_degree_lb edges support hv
  have hh : γ * ((W.erase v).card : ℝ) ≤ (across edges support {v} (W.erase v)).card := by
    simpa using hd'
  exact hh.trans hsub

end Erdos104Expander
