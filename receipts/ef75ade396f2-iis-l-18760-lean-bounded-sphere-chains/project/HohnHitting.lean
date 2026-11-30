import Mathlib.Tactic
import Mathlib.RingTheory.Noetherian.Basic

namespace HohnChains

abbrev FrameSpace := Fin 4 → ℚ

/-- A finite prefix already decides whether a rational subspace meets every frame. -/
theorem finite_prefix_tests_frames (F : ℕ → Fin 4 → FrameSpace) :
    ∃ N : ℕ, ∀ U : Submodule ℚ FrameSpace,
      (∀ i<N, ∃ t, F i t ∈ U) → ∀ i, ∃ t, F i t ∈ U := by
  classical
  suffices H : ∀ T : Submodule ℚ FrameSpace, ∃ N : ℕ,
      ∀ U : Submodule ℚ FrameSpace, T ≤ U →
        (∀ i<N, ∃ t, F i t ∈ U) → ∀ i, ∃ t, F i t ∈ U by
    obtain ⟨N,h⟩ := H ⊥
    exact ⟨N, fun U => h U bot_le⟩
  intro T
  induction T using WellFoundedGT.induction with
  | ind T ih =>
    by_cases good : ∀ i, ∃ t, F i t ∈ T
    · refine ⟨0, fun U hU _ i => ?_⟩
      obtain ⟨t,ht⟩ := good i
      exact ⟨t,hU ht⟩
    push_neg at good
    obtain ⟨j,hj⟩ := good
    let W (t : Fin 4) := T ⊔ Submodule.span ℚ {F j t}
    have strict (t : Fin 4) : T < W t := by
      apply lt_of_le_of_ne le_sup_left
      intro he
      apply hj t
      rw [he]
      exact (le_sup_right : Submodule.span ℚ {F j t} ≤ W t)
        (Submodule.subset_span (Set.mem_singleton _))
    choose bound hbound using fun t => ih (W t) (strict t)
    let N := max (j+1) (Finset.univ.sup bound)
    refine ⟨N, fun U hTU hp => ?_⟩
    obtain ⟨t,ht⟩ := hp j (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _))
    have hWU : W t ≤ U := sup_le hTU (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ht))
    apply hbound t U hWU
    exact fun i hi => hp i (hi.trans_le ((Finset.le_sup (s := Finset.univ) (f := bound)
      (Finset.mem_univ t)).trans (le_max_right _ _)))

theorem finite_hitting_subspace (F : ℕ → Fin 4 → FrameSpace) :
    ∃ N : ℕ, ∀ s : Fin N → Fin 4, ∃ U : Submodule ℚ FrameSpace,
      U ≤ Submodule.span ℚ (Set.range fun i : Fin N => F (i:ℕ) (s i)) ∧
        ∀ j : ℕ, ∃ t : Fin 4, F j t ∈ U := by
  obtain ⟨N, hp⟩ := finite_prefix_tests_frames F
  refine ⟨N, fun s => ⟨_, le_rfl, hp _ ?_⟩⟩
  intro i hi
  exact ⟨s ⟨i,hi⟩, Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩⟩

#print axioms finite_hitting_subspace

end HohnChains
