import Reduction

open Finset
namespace H17Proof

abbrev Class := Fin 32

def representative (i : Class) : ℤ := 2 * (i.val : ℤ) + 1

def multiplicity (A : Finset ℕ) (u : ℤ) (i : Class) :=
  (bucket A u (representative i)).card

lemma rep_injective : Function.Injective representative := by
  intro i j h
  apply Fin.ext
  unfold representative at h
  omega

lemma rep_exists (r : ℤ) (lo : 1 ≤ r) (hi : r ≤ 63) (odd : r % 2 = 1) :
    ∃ i : Class, representative i = r := by
  let i : Class := ⟨((r - 1) / 2).toNat, by omega⟩
  exact ⟨i, by unfold representative; dsimp [i]; omega⟩

lemma positive_iff_support {A : Finset ℕ} {u : ℤ} (i : Class) :
    0 < multiplicity A u i ↔ representative i ∈ support A u := by
  have range : representative i % 128 = representative i :=
    Int.emod_eq_of_lt (by unfold representative; omega) (by unfold representative; omega)
  rw [multiplicity, card_pos]
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨m,e⟩ := mem_filter.mp hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp m
    exact mem_image.mpr ⟨a,ha,e.trans range⟩
  · intro h
    obtain ⟨a,ha,e⟩ := mem_image.mp h
    exact ⟨liftOdd u a, mem_filter.mpr ⟨mem_image_of_mem _ ha,e.trans range.symm⟩⟩

def occupied (m : Class → ℕ) : Finset Class := univ.filter fun i => 0 < m i

lemma occupied_image {A : Finset ℕ} {u : ℤ} (h : Constraints A u) :
    (occupied (multiplicity A u)).image representative = support A u := by
  ext r
  constructor
  · intro hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    exact (positive_iff_support i).mp (mem_filter.mp hi).2
  · intro hr
    obtain ⟨l,b,o⟩ := h.rangeH r hr
    obtain ⟨i,rfl⟩ := rep_exists r l b o
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(positive_iff_support i).mpr hr⟩,rfl⟩

structure Admissible (m : Class → ℕ) : Prop where
  total : (∑ i, m i) = 17
  minSupport : 4 ≤ (occupied m).card
  maxSupport : (occupied m).card ≤ 17
  anchor : 0 < m 0
  largest : ∀ i, m i ≤ m 0
  cap : m 0 ≤ 8
  wideCap : 6 ≤ (occupied m).card → m 0 ≤ 4

lemma toAdmissible {A : Finset ℕ} {u : ℤ} (h : Constraints A u) :
    Admissible (multiplicity A u) := by
  have him := occupied_image h
  have hc : (occupied (multiplicity A u)).card = (support A u).card := by
    rw [← him,card_image_of_injective _ rep_injective]
  refine ⟨?_,by rw [hc]; exact h.sizes.1,by rw [hc]; exact h.sizes.2,?_,?_,h.cap,?_⟩
  · rw [← h.count,← him,sum_image rep_injective.injOn]
    exact (sum_subset (subset_univ (occupied _)) (by
      intro i _ hi
      simpa [occupied] using hi)).symm
  · exact (positive_iff_support 0).mpr h.anchor
  · intro i
    by_cases p : 0 < multiplicity A u i
    · exact (h.maxAtOne _ ((positive_iff_support i).mp p)).2
    · omega
  · intro p
    exact h.wideCap (hc ▸ p)

abbrev Requirement := List (Class × ℕ)

def asProfile (p : Requirement) : Profile :=
  p.map fun (i,n) => (representative i,n)

def Meets (m : Class → ℕ) (p : Requirement) :=
  ∀ x ∈ p, x.2 ≤ m x.1

lemma present_of_meets {A : Finset ℕ} {u : ℤ} {p : Requirement}
    (h : Meets (multiplicity A u) p) : Present A u (asProfile p) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  exact h x hx

#print axioms toAdmissible
end H17Proof
