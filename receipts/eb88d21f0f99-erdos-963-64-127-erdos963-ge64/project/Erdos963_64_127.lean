import RealReduction
import TwoAdicInduction

open Finset

namespace Erdos963

/-- Every finite set of at least 64 real numbers contains a 6-element subset
    whose 64 subset sums (including the empty subset) are all distinct. -/
theorem Erdos963_ge64 (A : Finset ℝ) (hcard : 64 ≤ A.card) :
    ∃ B : Finset ℝ, B ⊆ A ∧ B.card = 6 ∧
      (∀ S T : Finset ℝ, S ⊆ B → T ⊆ B → S.sum id = T.sum id → S = T) := by
  classical
  obtain ⟨A₁, hA₁sub, hA₁card, hne0, hinj⟩ := real_abs_extract A hcard
  obtain ⟨φ, hφ_inj, hφ_pos, hreflect⟩ := real_to_pos_nat A₁ hne0 hinj
  let N := A₁.image φ
  have hNcard : 32 ≤ N.card := by
    rw [card_image_of_injOn hφ_inj, hA₁card]
  have hNpos : ∀ n ∈ N, 0 < n := by
    intro n hn
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hn
    exact hφ_pos x hx
  obtain ⟨B_nat, hBnat_sub, hBnat_card, hBnat_dissoc⟩ := nat_ge32 N hNcard hNpos
  let B := A₁.filter (fun x => φ x ∈ B_nat)
  have hB_img : B.image φ = B_nat := by
    ext n
    simp only [B, mem_image, mem_filter]
    constructor
    · rintro ⟨x, ⟨_, hx⟩, rfl⟩; exact hx
    · intro hn
      obtain ⟨x, hxA₁, rfl⟩ := mem_image.mp (hBnat_sub hn)
      exact ⟨x, ⟨hxA₁, hn⟩, rfl⟩
  have hB_sub_A₁ : B ⊆ A₁ := filter_subset _ A₁
  have hB_card : B.card = 6 := by
    have hinjB : Set.InjOn φ (B : Set ℝ) := hφ_inj.mono (by exact_mod_cast hB_sub_A₁)
    rw [← card_image_of_injOn hinjB, hB_img, hBnat_card]
  refine ⟨B, Subset.trans hB_sub_A₁ hA₁sub, hB_card, ?_⟩
  exact hreflect B hB_sub_A₁ (hB_img.symm ▸ hBnat_dissoc)

/-- Erdős Problem #963 for 64 ≤ |A| ≤ 127:
    Every finite set A of real numbers with 64 ≤ A.card ≤ 127 contains a 6-element subset B
    whose 64 subset sums are all distinct. -/
theorem Erdos963_64_127 (A : Finset ℝ) (hlo : 64 ≤ A.card) (_hhi : A.card ≤ 127) :
    ∃ B : Finset ℝ, B ⊆ A ∧ B.card = 6 ∧
      (∀ S T : Finset ℝ, S ⊆ B → T ⊆ B → S.sum id = T.sum id → S = T) :=
  Erdos963_ge64 A hlo

#print axioms Erdos963_ge64
#print axioms Erdos963_64_127
end Erdos963
