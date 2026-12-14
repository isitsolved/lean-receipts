import SupportGroup8Labels
import RieszOrder8Selected

/-! §7. Construct the set of labels as the zero set of the first row.
Compatibility with reduction follows from lifting through a single ring. -/
noncomputable section
open Polynomial Trinomial.LabelSupport Trinomial.RowDerivative
namespace Trinomial.FiniteApplication
variable {p H E L N k u b Q : ℕ} {s : ℤ} {A B A₁ B₁ : ℤ[X]}
  {K F : Type*} [Field K] [Field F]

theorem root_reduction_of_lifts {R : Type*} [CommRing R] (v : AddValuation F (WithTop ℚ))
    (ι : R →+* F) (π : R →+* K) (hι : Function.Injective ι)
    (hπ : ∀ a, π a ≠ 0 → v (ι a) = 0) (hs : s=1 ∨ s= -1) (hL : 0 < L)
    {ρ : F → K} (h : ∀ t, t^L = -(s:F) → ∃ a, ι a = t ∧ π a = ρ t) :
    RootReduction v L s ρ := by
  intro t ht
  obtain ⟨a,hιa,hπa⟩ := h t ht
  have hi : (t⁻¹)^L = -(s:F) := by rw [inv_pow,ht];rcases hs with rfl|rfl <;> simp
  obtain ⟨b,hιb,hπb⟩ := h _ hi
  have ha : a^L = -(s:R) := hι (by rw [map_pow,hιa,ht,map_neg,map_intCast])
  have ht0 : t ≠ 0 := by
    intro hz
    rw [hz,zero_pow hL.ne'] at ht
    rcases hs with rfl|rfl <;> norm_num at ht
  have hab : a*b = 1 := hι (by rw [map_mul,hιa,hιb,mul_inv_cancel₀ ht0,map_one])
  refine ⟨?_,?_,?_⟩
  · rw [← hπa,← map_pow,ha,map_neg,map_intCast]
  · apply eq_inv_of_mul_eq_one_right
    rw [← hπa,← hπb,← map_mul,hab,map_one]
  · intro P hP
    have he := hπ (P.eval₂ (Int.castRingHom R) a)
    rw [hom_eval₂,hom_eval₂,RingHom.ext_int (π.comp _) (Int.castRingHom K),
      RingHom.ext_int (ι.comp _) (Int.castRingHom F),hπa,hιa] at he
    exact he hP

def rowLabels (L E u : ℕ) (s : ℤ) (A : ℤ[X]) (φ : ZMod Q →+* K) (ρ : F → K) :
    Finset F := by
  classical
  exact (X^L + C (s:F)).roots.toFinset.filter
    (fun t => (row Q E u 0 A).eval₂ φ (ρ t) = 0)

lemma mem_rowLabels (φ : ZMod Q →+* K) (ρ : F → K) (hL : 0 < L) {t : F} :
    t ∈ rowLabels L E u s A φ ρ ↔
      t^L = -(s:F) ∧ (row Q E u 0 A).eval₂ φ (ρ t) = 0 := by
  classical
  have hn := (monic_X_pow_add_C (s:F) hL.ne').ne_zero
  rw [rowLabels,Finset.mem_filter,Multiset.mem_toFinset,mem_roots hn,IsRoot.def,eval_add,
    eval_pow,eval_X,eval_C,add_eq_zero_iff_eq_neg]

theorem RowPair.rowLabel_values [DecidableEq F] {ρ : F → K}
    (v : AddValuation F (WithTop ℚ)) (hr : (p,s,N,k) ∈ remaining)
    (f : RowPair p s N k A B L E H u b) (g : TransformedFactors A s L E (p^H) A₁ B₁)
    (φ : ZMod (p^H) →+* K) (hv : v p = 1) (hρ : RootReduction v L s ρ) :
    LabelValues v (signedU L s A₁ B₁) L H (-(s:F)) (rowLabels L E u s A φ ρ) := by
  have hL : 0 < L := f.count.symm ▸ Nat.add_pos_left f.first b
  apply f.label_values v hr g φ hv hρ
  intro ζ hζ
  rw [mem_rowLabels φ ρ hL,and_iff_right hζ]

lemma RowPair.selected_of_smaller (hr : (p,s,N,k) ∈ remaining)
    (f : RowPair p s N k A B L E H u b) (hs : B.natDegree ≤ A.natDegree+1) :
    Selected p s N k A B L E H u := by
  have hdeg : E ≤ B.natDegree := by
    rw [f.degB]
    exact (Nat.le_mul_of_pos_right E f.second).trans (Nat.le_succ _)
  have hsum : A.natDegree + B.natDegree = N+1 := by
    rw [f.degA,f.degB,f.splitN,f.count,mul_comm (u+b),mul_add,add_assoc]
  exact ⟨⟨f.left,f.unit,f.right,f.splitN,f.splitk,f.first,
    by rw [f.count]; exact Nat.lt_add_of_pos_right f.second,hdeg,(f.congruences hr).2⟩,
    by omega,hs⟩

#print axioms root_reduction_of_lifts
#print axioms RowPair.rowLabel_values
#print axioms RowPair.selected_of_smaller
end Trinomial.FiniteApplication
