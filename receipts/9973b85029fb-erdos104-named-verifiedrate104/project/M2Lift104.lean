import M2Tuple104
import M0Automatic104
import Mathlib.Order.Filter.Ultrafilter.Defs

/-!
# One replacement for all rows (draft)

The analytic input here is M0Automatic104.from_tuple. We use only its
one common zero-ideal specialization. Positive origin/rank conditions
are not smuggled in. No claim that the old tuple is generic.
-/
namespace Erdos104.M2
open Filter Erdos104M0.RealLift
open scoped Classical
noncomputable section

variable {q : Key}

theorem specialize_eqns (U : Ultrafilter ℕ) (f : ℕ→Raw104 q)
    (ok : ∀ j, Equations q (f j)) (y : Raw104 q)
    (hy : ∀ p, ZeroAt y p ↔ ZeroAt (tuple U f) p) : Equations q y := by
  have same (p : Params104 q) : MvPolynomial.aeval y p = 0 ↔
      ∀ᶠ j in (U : Filter ℕ), MvPolynomial.aeval (f j) p = 0 :=
    (hy p).trans (zero_tuple U f p)
  refine ⟨?_,?_,?_⟩
  · intro i k ne hz
    obtain ⟨j,e⟩ := ((same _).mp hz).exists
    exact (ok j).1 i k ne e
  · intro a b ne hz
    obtain ⟨j,e⟩ := ((same _).mp hz).exists
    exact (ok j).2.1 a b ne e
  · intro e i mem
    have r : MvPolynomial.aeval y (square (.inl i) (.inr e) - 1) = 0 := by
      apply (same _).mpr
      apply Eventually.of_forall
      intro j
      rw [map_sub,map_one,(ok j).2.2 e i mem,sub_self]
    rwa [map_sub,map_one,sub_eq_zero] at r

theorem lift_pair {v : Fin 2→ℝ} (h : AlgebraicIndependent ℚ v) :
    AlgebraicIndependent ℚ (fun i => (v i : ℂ)) := by
  rw [algebraicIndependent_iff] at h ⊢
  intro p hp
  exact h p ((same_zero Complex.ofRealHom v p).mp hp)

/-- Each fixed nonzero rational test is eventually missed at every
ordered row. The proof uses no countable intersection of U-large sets. -/
theorem replace_from_stage (seq : ℕ→TwoPoly) (onto : Function.Surjective seq) :
    Replacement (avoid seq) := by
  intro q h _ _ all
  have data (j : ℕ) : ∃ X C, Backing q (accept (avoid seq) j) X C := all j
  choose X C rep using data
  let f := fun j : ℕ => pack104 q (X j) (C j)
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have le : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨j,special⟩ := (from_tuple U f).exists
  obtain ⟨_,_,_,_,t₁,_,_,_,_,y,_,_,_,_,_,_,_,hy⟩ :=
    special Set.univ isOpen_univ (Set.mem_univ (f j))
  have eqn : Equations q (y t₁) :=
    specialize_eqns U f (fun k => equations_pack (rep k)) _ hy
  refine ⟨atX (y t₁),atC (y t₁),read_real h eqn ?_⟩
  intro e
  apply lift_pair
  apply surviving_shape U f (pair h e) (y t₁) hy
  intro g hg
  obtain ⟨k,rfl⟩ := onto g
  have ev : ∀ᶠ l in (U : Filter ℕ), k ≤ l := (eventually_ge_atTop k).filter_mono le
  apply ev.mono
  intro l hl
  change MvPolynomial.aeval
    (fun i => MvPolynomial.aeval (pack104 q (X l) (C l)) (pair h e i)) (seq k) ≠ 0
  rw [pack_pair]
  exact ((rep l).rows e.val (mem_edges.mp e.property)).2.2.2 k hl hg

theorem from_budget (bad : ¬ Extract.target)
    (seq : ℕ→TwoPoly) (onto : Function.Surjective seq) (b : Budget (avoid seq)) :
    ∃ γ : ℝ, 0<γ ∧ ∃ p : Fin 3, ∃ W : ℕ→Finset ℕ, ∃ K : ℕ→Finset (Row ℕ),
      ∃ c : ℕ→ℕ→Fin 3, ∃ X : ℕ → Coords104, ∃ C : ℕ → Ctr104,
      (∀ n : ℕ, γ*(n:ℝ)/2 ≤ (W n).card) ∧
      (∃ N : ℕ, ∀ n : ℕ, N≤n → Window γ (W n) (K n) (c n) (X n) (C n)) ∧
      (∀ r : Fin 3, r≠p → ∀ d : ℕ, ∀ ε : ℝ, 0<ε →
        ∃ N : ℕ, ∀ n : ℕ,N≤n → Anchor.Scarce (W n) (X n) (fun i => c n i=r) d ε) :=
  extract_windows bad (avoid seq) b (avoid_mono seq) (replace_from_stage seq onto)

end
end Erdos104.M2
