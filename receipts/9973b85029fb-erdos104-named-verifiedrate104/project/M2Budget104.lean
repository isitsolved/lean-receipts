import M2Lift104
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-!
# From a uniform single chord-zero count to the simultaneous budget

DRAFT. SingleBound is an explicit mathematical INPUT awaiting replay
of ChordBudget104 together with its PolyD interface. No full build is
claimed here. Polynomial tests are rational, but the incidence bound
uses complex coefficients. All degree choices precede n.
-/
namespace Erdos104.M2
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4.QE.Concrete
open Erdos104M0.RealLift
open scoped Classical
noncomputable section

def pairValue (g : TwoPoly) (z : Pt ℂ) := MvPolynomial.aeval ![z.1,z.2] g

theorem pair_degree (g : TwoPoly) : ∃ d : ℕ, T4.Plane d (pairValue g) := by
  apply MvPolynomial.induction_on g
  · intro a
    refine ⟨0,?_⟩
    unfold pairValue
    simp only [MvPolynomial.aeval_C]
    exact T4.Plane.const _
  · intro a b ha hb
    obtain ⟨d,h⟩ := ha
    obtain ⟨k,l⟩ := hb
    refine ⟨max d k,?_⟩
    unfold pairValue
    simp only [map_add]
    exact (T4.QE.upPlane h (Nat.le_max_left d k)).add
      (T4.QE.upPlane l (Nat.le_max_right d k))
  · intro a i ha
    obtain ⟨d,h⟩ := ha
    refine ⟨d+1,?_⟩
    unfold pairValue
    simp only [map_mul,MvPolynomial.aeval_X]
    have hi : i=0 ∨ i=1 := (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) i
    rcases hi with rfl|rfl
    · exact h.mul T4.Plane.x
    · exact h.mul T4.Plane.y

theorem pair_nonzero {g : TwoPoly} (hg : g≠0) : ∃ z, pairValue g z ≠ 0 := by
  by_contra h
  apply hg
  let u := algebraMap ℚ ℂ
  apply MvPolynomial.map_injective u u.injective
  rw [map_zero]
  apply MvPolynomial.funext
  intro x
  rw [MvPolynomial.eval_map,map_zero]
  have eq : ![x 0,x 1] = x := by
    funext i
    have hi : i=0 ∨ i=1 := (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) i
    rcases hi with rfl|rfl <;> rfl
  have z : pairValue g (x 0,x 1) = 0 :=
    Classical.byContradiction (fun v => h ⟨(x 0,x 1),v⟩)
  change MvPolynomial.aeval ![x 0,x 1] g = 0 at z
  rw [eq] at z
  exact z

theorem plane_chord (p q : Point104) :
    A0.chord (plane p) (plane q) = ((dist p q ^ 2 : ℝ) : ℂ) := by
  let E := Complex.orthonormalBasisOneI.repr.symm
  change (E p-E q)*(starRingEnd ℂ (E p)-starRingEnd ℂ (E q))=_
  rw [←map_sub (starRingEnd ℂ),Complex.mul_conj,Complex.normSq_eq_norm_sq,←dist_eq_norm,
    E.isometry.dist_eq p q]

theorem plane_zero (g : TwoPoly) (x y z : Point104) :
    pairValue g (A0.chord (plane x) (plane y),A0.chord (plane x) (plane z)) = 0 ↔
      MvPolynomial.aeval (shapeAt x y z) g = 0 := by
  rw [plane_chord,plane_chord]
  have eq : ![((dist x y ^ 2 : ℝ) : ℂ),((dist x z ^ 2 : ℝ) : ℂ)] =
      Complex.ofRealHom ∘ shapeAt x y z := by
    funext i
    have hi : i=0 ∨ i=1 := (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) i
    rcases hi with rfl|rfl <;> rfl
  change MvPolynomial.aeval ![((dist x y ^ 2 : ℝ) : ℂ),((dist x z ^ 2 : ℝ) : ℂ)] g = 0 ↔ _
  rw [eq]
  exact same_zero Complex.ofRealHom (shapeAt x y z) g

/-- The only unreplayed incidence input in this adapter. -/
def SingleBound : Prop :=
  ∀ d D : ℕ, 0 < D → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ P : Finset Point104, P.card = n →
    ∀ H : P→P→P→Prop, ∀ J : Realization ℂ H,
    T4.QE.Table J slice n → ∀ f : Pt ℂ→ℂ, T4.Plane d f → (∃ z, f z ≠ 0) →
    ∀ e : Finset (Row P), e ⊆ Sweep.records H →
    (∀ t∈e, f (A0.chord (J.p t.1) (J.q t.2.1),A0.chord (J.p t.1) (J.r t.2.2)) = 0) →
      D*e.card ≤ 2*n^2

theorem simultaneous (sb : SingleBound) (seq : ℕ→TwoPoly) : Budget (avoid seq) := by
  classical
  intro D₀ hd j
  let I := (Finset.range (j+1)).filter (fun i => seq i ≠ 0)
  let G := I.prod seq
  have nz : G ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ h => (Finset.mem_filter.mp h).2)
  obtain ⟨d,deg⟩ := pair_degree G
  obtain ⟨N,bound⟩ := sb d (4*D₀) (Nat.mul_pos (by decide) hd)
  refine ⟨N,?_⟩
  intro n hn P cp H J tb a
  let L := Sweep.records H
  let E := L.filter (fun t => MvPolynomial.aeval (shapeAt t.1.val t.2.1.val t.2.2.val) G = 0)
  have bad : (4*D₀)*E.card ≤ 2*n^2 := by
    apply bound n hn P cp H J tb (pairValue G) deg (pair_nonzero nz) E (Finset.filter_subset _ _)
    intro t ht
    rw [a.1,a.2.1,a.2.2.1]
    exact (plane_zero _ _ _ _).mpr (Finset.mem_filter.mp ht).2
  refine ⟨L \ E,Finset.sdiff_subset,?_,?_⟩
  · have sub : L \ (L \ E) ⊆ E := by
      intro t ht
      obtain ⟨hl,hs⟩ := Finset.mem_sdiff.mp ht
      exact Classical.byContradiction (fun he => hs (Finset.mem_sdiff.mpr ⟨hl,he⟩))
    have b := (Nat.mul_le_mul_left (4*D₀) (Finset.card_le_card sub)).trans bad
    change (2*D₀)*(L \ (L \ E)).card ≤ n^2
    rw [Nat.mul_assoc] at b ⊢
    omega
  · intro t ht i hij hi he
    obtain ⟨hl,hn⟩ := Finset.mem_sdiff.mp ht
    apply hn
    refine Finset.mem_filter.mpr ⟨hl,?_⟩
    unfold G
    rw [map_prod]
    exact Finset.prod_eq_zero
      (show i ∈ I from Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hij),hi⟩) he

theorem from_chord (bad : ¬ Extract.target) (sb : SingleBound) :
    ∃ γ : ℝ, 0<γ ∧ ∃ p : Fin 3, ∃ W : ℕ→Finset ℕ, ∃ K : ℕ→Finset (Row ℕ),
      ∃ c : ℕ→ℕ→Fin 3, ∃ X : ℕ → Coords104, ∃ C : ℕ → Ctr104,
      (∀ n : ℕ, γ*(n:ℝ)/2 ≤ (W n).card) ∧
      (∃ N : ℕ, ∀ n : ℕ, N≤n → Window γ (W n) (K n) (c n) (X n) (C n)) ∧
      (∀ r : Fin 3, r≠p → ∀ d : ℕ, ∀ ε : ℝ, 0<ε →
        ∃ N : ℕ, ∀ n : ℕ,N≤n → Anchor.Scarce (W n) (X n) (fun i => c n i=r) d ε) := by
  obtain ⟨seq,onto⟩ := tests_countable
  exact from_budget bad seq onto (simultaneous sb seq)

end
end Erdos104.M2
