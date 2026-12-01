import GridArithmetic

namespace ReciprocalGrid
open Finset

def harmonic (A : Finset ℕ) : ℚ := ∑ n ∈ A, (n : ℚ)⁻¹

def fiber (B : Finset ℕ) (z : ℚ) : Finset (Finset ℕ) :=
  B.powerset.filter (fun A => harmonic A = z)

@[simp] theorem mem_fiber {A B : Finset ℕ} {z : ℚ} :
    A ∈ fiber B z ↔ A ⊆ B ∧ harmonic A = z := by simp [fiber]

theorem append_mass {A F : Finset ℕ} (h : Disjoint A F) :
    harmonic (A ∪ F) = harmonic A + harmonic F := Finset.sum_union h

theorem recover_bulk {A B F : Finset ℕ} (ha : A ⊆ B) (hf : Disjoint B F) :
    (A ∪ F) ∩ B = A := by
  ext n
  simp only [mem_inter, mem_union]
  constructor
  · rintro ⟨hu, hb⟩
    exact hu.elim id fun hn => False.elim (Finset.disjoint_left.mp hf hb hn)
  · intro hn
    exact ⟨Or.inl hn, ha hn⟩

theorem append_fiber_card {B F : Finset ℕ} {z : ℚ} (hf : Disjoint B F) :
    (fiber B z).card ≤ (fiber (B ∪ F) (z + harmonic F)).card := by
  apply Finset.card_le_card_of_injOn (fun A => A ∪ F)
  · intro A hA
    obtain ⟨ha, hz⟩ := mem_fiber.mp hA
    apply mem_fiber.mpr
    exact ⟨Finset.union_subset_union_left ha, (append_mass (Finset.disjoint_left.mpr fun _ h h' => Finset.disjoint_left.mp hf (ha h) h')).trans (by rw [hz])⟩
  · intro A hA A' hA' he
    simpa only [recover_bulk (mem_fiber.mp hA).1 hf, recover_bulk (mem_fiber.mp hA').1 hf] using congrArg (fun S : Finset ℕ => S ∩ B) he

end ReciprocalGrid
