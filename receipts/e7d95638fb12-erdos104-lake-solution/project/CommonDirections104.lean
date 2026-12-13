import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic

namespace Erdos104M0
open Finset
variable {K M I J : Type*} [Field K] [Infinite K] [AddCommGroup M] [Module K M]

/-- Avoid finitely many proper linear equations over an infinite field.
The directions are selected within the original parameter space. -/
theorem avoid (s : Finset I) (f : I → M →ₗ[K] K)
    (h : ∀ i ∈ s, ∃ x, f i x ≠ 0) :
    ∃ x, ∀ i ∈ s, f i x ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, by simp⟩
  | @insert i s his ih =>
    obtain ⟨x,hx⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    obtain ⟨y,hy⟩ := h i (mem_insert_self _ _)
    let forbidden := (insert i s).image (fun j => -(f j x)/(f j y))
    obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset forbidden
    refine ⟨x+t • y, ?_⟩
    intro j hj hn
    have eq : f j x + t * f j y = 0 := by simpa using hn
    by_cases hjy : f j y = 0
    · have hji : j ≠ i := fun e => hy (e ▸ hjy)
      have hj' := (mem_insert.mp hj).resolve_left hji
      exact hx j hj' (by simpa [hjy] using eq)
    · have ht' : t = -(f j x)/(f j y) := by
        apply (eq_div_iff hjy).mpr
        calc
          _ = (f j x + t * f j y) - f j x := by ring
          _ = _ := by rw [eq,zero_sub]
      apply ht
      rw [ht']
      exact mem_image.mpr ⟨j,hj,rfl⟩

/-- Two common directions preserve rank two for every listed pair. The first
direction also detects every listed chord derivative. The kernel witnesses
are local witnesses of rank two, not common directions assumed in advance. -/
theorem common_directions (s : Finset I) (t : Finset J)
    (A B : I → M →ₗ[K] K) (C : J → M →ₗ[K] K)
    (ha : ∀ i ∈ s, ∃ x, A i x ≠ 0)
    (hc : ∀ j ∈ t, ∃ x, C j x ≠ 0)
    (hr : ∀ i ∈ s, ∃ x, A i x = 0 ∧ B i x ≠ 0) :
    ∃ v w, (∀ j ∈ t, C j v ≠ 0) ∧
      ∀ i ∈ s, A i v * B i w - B i v * A i w ≠ 0 := by
  classical
  let U : Finset (I ⊕ J) := s.disjSum t
  let F : I ⊕ J → M →ₗ[K] K := Sum.elim A C
  have hu (i : I ⊕ J) (hi : i ∈ U) : ∃ x, F i x ≠ 0 := by
    cases i with
    | inl i => exact ha i (by simpa [U,mem_disjSum] using hi)
    | inr i => exact hc i (by simpa [U,mem_disjSum] using hi)
  obtain ⟨v,hv⟩ := avoid U F hu
  let G (i : I) : M →ₗ[K] K := A i v • B i - B i v • A i
  have hg (i : I) (hi : i ∈ s) : ∃ w, G i w ≠ 0 := by
    obtain ⟨z,hz,hb⟩ := hr i hi
    refine ⟨z,?_⟩
    have hA : A i v ≠ 0 := hv (.inl i) (by simpa [U,mem_disjSum] using hi)
    simpa [G,hz] using mul_ne_zero hA hb
  obtain ⟨w,hw⟩ := avoid s G hg
  refine ⟨v,w,fun j hj => hv (.inr j) (by simpa [U,mem_disjSum] using hj),?_⟩
  intro i hi
  simpa [G] using hw i hi

#print axioms avoid
#print axioms common_directions
end Erdos104M0

namespace Erdos104M0
open Finset
variable {K M I J : Type*} [Field K] [Infinite K] [AddCommGroup M] [Module K M]

omit [Infinite K] in
theorem pair_witness (A B : M →ₗ[K] K) (v w : M)
    (h : A v * B w - B v * A w ≠ 0) :
    (∃ x, A x ≠ 0) ∧ ∃ x, A x = 0 ∧ B x ≠ 0 := by
  constructor
  · by_cases hv : A v = 0
    · refine ⟨w,?_⟩
      intro hw
      apply h
      simp [hv,hw]
    · exact ⟨v,hv⟩
  · refine ⟨A v • w - A w • v, ?_,?_⟩
    · simp only [map_sub, map_smul, smul_eq_mul]
      ring
    · simp only [map_sub,map_smul,smul_eq_mul]
      convert h using 1
      ring

theorem from_local_directions (s : Finset I) (t : Finset J)
    (A B : I → M →ₗ[K] K) (C : J → M →ₗ[K] K)
    (hc : ∀ j ∈ t, ∃ x, C j x ≠ 0)
    (hr : ∀ i ∈ s, ∃ v w, A i v * B i w - B i v * A i w ≠ 0) :
    ∃ v w, (∀ j ∈ t, C j v ≠ 0) ∧
      ∀ i ∈ s, A i v * B i w - B i v * A i w ≠ 0 := by
  have h (i : I) (hi : i ∈ s) : (∃ x, A i x ≠ 0) ∧ ∃ x, A i x = 0 ∧ B i x ≠ 0 := by
    obtain ⟨v,w,hw⟩ := hr i hi
    exact pair_witness (A i) (B i) v w hw
  exact common_directions s t A B C (fun i hi => (h i hi).1) hc (fun i hi => (h i hi).2)

#print axioms from_local_directions
end Erdos104M0
