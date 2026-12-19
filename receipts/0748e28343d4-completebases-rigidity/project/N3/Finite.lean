import N3.Algebraic
import N3.Secants

/-!
# Finiteness of the normalized solution set in every fixed dimension
-/
noncomputable section
namespace N3
open Matrix
open scoped Matrix.Norms.Elementwise

variable {I D : Type} [Fintype D] [DecidableEq D] [Fintype I]

def solutions (r s : I) (e : D) : Set (I → Mat D) :=
  {B | IsMUB B ∧ Normal B r s e}

private theorem all_closed {α J : Type} [TopologicalSpace α] {p : α → J → Prop}
    (hp : ∀ j, IsClosed {x | p x j}) : IsClosed {x | ∀ j, p x j} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter hp

private theorem imp_closed {α : Type} [TopologicalSpace α] {p : Prop} {q : α → Prop}
    (hq : IsClosed {x | q x}) : IsClosed {x | p → q x} := by
  by_cases h : p
  · simpa only [h, true_implies] using hq
  · simp [h]

private theorem and_closed {α : Type} [TopologicalSpace α] {p q : α → Prop}
    (hp : IsClosed {x | p x}) (hq : IsClosed {x | q x}) :
    IsClosed {x | p x ∧ q x} := hp.inter hq

omit [Fintype I] in
theorem closed_solutions (r s : I) (e : D) (hrs : r ≠ s) :
    IsClosed (solutions r s e) := by
  have he : solutions r s e = {B : I → Mat D |
      (∀ i, (B i)ᴴ * B i = 1) ∧
      (∀ i j, ∀ _ : i ≠ j, ∀ a b,
        Complex.normSq (((B i)ᴴ * B j) a b) = (Fintype.card D : ℝ)⁻¹) ∧
      B r = 1 ∧
      (∀ i, ∀ _ : r ≠ i, ∀ b, B i e b = (root (Fintype.card D))⁻¹) ∧
      ∀ a, B s a e = (root (Fintype.card D))⁻¹} := by
    ext B
    exact ⟨fun ⟨hb,hn⟩ => ⟨fun i => mem_unitaryGroup_iff'.mp (hb.unitary i),
      hb.unbiased, hn.first, hn.row, hn.column⟩,
      fun ⟨hu,hc,hr,ha,hb⟩ => ⟨⟨fun i => mem_unitaryGroup_iff'.mpr (hu i), hc⟩,
        ⟨hrs,hr,ha,hb⟩⟩⟩
  rw [he]
  refine and_closed (all_closed fun i =>
    isClosed_eq ((continuous_apply i).matrix_conjTranspose.mul (continuous_apply i)) continuous_const) ?_
  refine and_closed (all_closed fun i => all_closed fun j => ?_) ?_
  · refine imp_closed (all_closed fun a => all_closed fun b => isClosed_eq ?_ continuous_const)
    exact Complex.continuous_normSq.comp
      (((continuous_apply i).matrix_conjTranspose.mul (continuous_apply j)).matrix_elem a b)
  refine and_closed (isClosed_eq (continuous_apply r) continuous_const) (and_closed ?_ ?_)
  · refine all_closed fun i => ?_
    exact imp_closed (all_closed fun b => isClosed_eq ((continuous_apply i).matrix_elem e b) continuous_const)
  · exact all_closed fun a => isClosed_eq ((continuous_apply s).matrix_elem a e) continuous_const

theorem compact_solutions (r s : I) (e : D) (hrs : r ≠ s) :
    IsCompact (solutions r s e) := by
  refine (isCompact_closedBall (0 : I → Mat D) 1).of_isClosed_subset
    (closed_solutions r s e hrs) ?_
  rintro B ⟨hb, hn⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Matrix.norm_le_iff zero_le_one]
  intro a b
  by_cases he : r = i
  · subst i
    rw [hn.first, one_apply]
    split <;> simp
  have hle := hb.unbiased r i he a b
  rw [hn.first, conjTranspose_one, Matrix.one_mul, ← Complex.sq_norm] at hle
  have hd : 1 ≤ (Fintype.card D : ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card D from Fintype.card_pos_iff.mpr ⟨e⟩)
  nlinarith [inv_le_one_of_one_le₀ hd]

omit [Fintype I] [Fintype D] [DecidableEq D] in
theorem continuous_atoms : Continuous (atoms (I := I) (D := D)) := by
  refine continuous_pi fun i => continuous_pi fun a => continuous_matrix fun j k => ?_
  exact ((continuous_apply i).matrix_elem j a).mul ((continuous_apply i).matrix_elem k a).star

theorem finite_solutions (r s : I) (e : D) (hrs : r ≠ s)
    (hc : Fintype.card I = Fintype.card D + 1) :
    (solutions r s e).Finite := by
  have : Nonempty D := ⟨e⟩
  have hf : (atoms '' solutions r s e).Finite := by
    apply finite_frames ((compact_solutions r s e hrs).image continuous_atoms) _ hrs e
    · rintro _ ⟨B, ⟨_,hn⟩, rfl⟩ _ ⟨C, ⟨_,hm⟩, rfl⟩
      funext a
      rw [hn.standard, hm.standard]
    · rintro _ ⟨B, ⟨_,hn⟩, rfl⟩ _ ⟨C, ⟨_,hm⟩, rfl⟩
      have eq : (B s).col e = (C s).col e := by
        funext a
        exact (hn.column a).trans (hm.column a).symm
      rw [atoms, atoms, eq]
    · rintro _ ⟨_, ⟨hb,_⟩, rfl⟩
      exact hb.frame hc
  apply hf.of_finite_image
  rintro B ⟨_,hn⟩ C ⟨_,hm⟩ he
  funext i
  by_cases hi : r = i
  · subst i
    rw [hn.first, hm.first]
  ext a b
  rw [hn.recover i hi, hm.recover i hi, he]

end N3
