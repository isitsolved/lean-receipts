import Mathlib

namespace QuarticGreedy

def seeds : Finset ℕ := {1,3,5,7,9,11,13,17,19,21,23,27}

def Root (x : ℕ) : Prop := ∃ u ∈ seeds, ∃ k : ℕ, x=u*2^k

def Rep (x : ℕ) : Prop := ∃ s : Finset ℕ, (∀ r ∈ s, Root r) ∧ ∑ r ∈ s, r^4 = x

def SmallRep (x : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ r ∈ s, Root r ∧ r < x) ∧ ∑ r ∈ s, r^4 = x^4

/-- Residues used to ensure that the base-sixteen carry is representable. -/
def Core (m : ℕ) : Prop := 3 ≤ m%16 ∧ m%16 ≤ 6

theorem seed_odd {u : ℕ} (h : u ∈ seeds) : u%2=1 := by
  revert u
  decide +revert

theorem root_pos {r : ℕ} (h : Root r) : 0 < r := by
  obtain ⟨u,hu,k,rfl⟩ := h
  have h1 := seed_odd hu
  have : 0 < u := by omega
  positivity

theorem seed_root {u : ℕ} (hu : u ∈ seeds) : Root u := ⟨u,hu,0,by simp⟩

theorem double_root {r : ℕ} (h : Root r) : Root (2*r) := by
  obtain ⟨u,hu,k,rfl⟩ := h
  exact ⟨u,hu,k+1,by rw [pow_succ]; ring⟩

theorem root_odd_seed {r : ℕ} (h : Root r) (ho : r%2=1) : r ∈ seeds := by
  obtain ⟨u,hu,k,rfl⟩ := h
  cases k with
  | zero => simpa using hu
  | succ k => rw [pow_succ,← Nat.mul_assoc] at ho; omega

theorem halve_root {r : ℕ} (h : Root (2*r)) : Root r := by
  obtain ⟨u,hu,k,he⟩ := h
  cases k with
  | zero => simp only [pow_zero,mul_one] at he; have := seed_odd hu; omega
  | succ k =>
    refine ⟨u,hu,k,?_⟩
    rw [pow_succ,← Nat.mul_assoc] at he
    omega

end QuarticGreedy
