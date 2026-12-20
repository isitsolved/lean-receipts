import B26.ColorOrbit

/-! Partial particle–hole complementation at the third color.
The lower right entry has been set to one. Keeping the off-diagonal
variables is sufficient for the homogeneous weight spaces. -/
namespace B26.Color
open Finset B26.Fock MvPolynomial
open scoped ComplexConjugate
noncomputable section
variable {R : Type} [CommRing R]

def pivot (A : Mat R) : Mat R := fun i j =>
  if i = 2 then (if j = 2 then 1 else - A 2 j)
  else if j = 2 then A i 2 else A i j - A i 2 * A 2 j

set_option maxHeartbeats 1200000 in
lemma pivot_minor (A : Mat R) (hA : A 2 2 = 1) (a b c d e f : Bool) :
    minor (pivot A) (occupancy a b c) (occupancy d e f) =
      (if c then (if f then 1 else -1) else 1) *
      minor A (occupancy a b (!f)) (occupancy d e (!c)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    simp [minor, occupancy, top, pair, first, second, pivot, hA] <;> ring

variable {ι : Type} [LinearOrder ι] [Fintype ι]

lemma outside_prod (c f : Finset ι) :
    outside c f = ∏ i, if i ∈ c then (if i ∈ f then 1 else (-1 : ℂ)) else 1 := by
  rw [← prod_filter]
  simp [outside]

lemma pivot_block (D : ℂ →+* R) (A : Mat R) (hA : A 2 2 = 1)
    (a b c d e f : Finset ι) :
    block (pivot A) (a,b,c) (d,e,f) =
      D (outside c f) * block A (a,b,fᶜ) (d,e,cᶜ) := by
  rw [block, block, outside_prod, map_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  unfold site
  rw [pivot_minor A hA]
  by_cases hc : i ∈ c <;> by_cases hf : i ∈ f <;> simp [hc, hf]

lemma pivot_entry (D : ℂ →+* R) (A : Mat R) (hA : A 2 2 = 1)
    (x y : State ι) {z : State ι} {n : ℕ} (hz : Degree n z)
    (a b c d e f : Finset ι) :
    entry D (pivot A) x y z (a,b,c) (d,e,f) =
      entry D A x y (holes z) (a,b,fᶜ) (d,e,cᶜ) := by
  unfold entry
  rw [pivot_block D A hA, ← mul_assoc, ← map_mul]
  by_cases h : block A (a,b,fᶜ) (d,e,cᶜ) = 0
  · rw [h, mul_zero, mul_zero]
  by_cases hc : c.card = n
  · by_cases hf : f.card = n
    · have hh (i : ι) : bit i a + bit i b + bit i c = bit i d + bit i e + bit i f := by
        have e0 := block_balance A a b fᶜ d e cᶜ h i
        by_cases hc' : i ∈ c <;> by_cases hf' : i ∈ f <;>
          simp only [bit, mem_compl, hc', hf'] at e0 ⊢ <;> simp at e0 ⊢ <;> omega
      have hs := cross_sign a b c d e f hh (hc.trans hf.symm)
      congr 2
      simp only [amp, holes, compl_compl, map_mul, conj_shuffle, conj_sign, starRingEnd_self_apply]
      calc
        _ = (shuffle a b c * shuffle d e f * outside c f) *
            (conj (x a) * conj (y b) * conj (z c) * x d * y e * z f) := by ring
        _ = _ := by rw [hs]; ring
    · simp [amp, holes, hz f hf]
  · simp [amp, holes, hz c hc]

def crossIndex (ι : Type) [LinearOrder ι] [Fintype ι] :
    (Config ι × Config ι) ≃ (Config ι × Config ι) where
  toFun u := ((u.1.1,u.1.2.1,u.2.2.2ᶜ),(u.2.1,u.2.2.1,u.1.2.2ᶜ))
  invFun u := ((u.1.1,u.1.2.1,u.2.2.2ᶜ),(u.2.1,u.2.2.1,u.1.2.2ᶜ))
  left_inv u := by simp
  right_inv u := by simp

theorem cross_orbit (D : ℂ →+* R) (A : Mat R) (hA : A 2 2 = 1)
    (x y : State ι) {z : State ι} {n : ℕ} (hz : Degree n z) :
    atMat D (pivot A) (orbit x y z) = atMat D A (orbit x y (holes z)) := by
  rw [at_orbit_prod, at_orbit_prod]
  apply Fintype.sum_equiv (crossIndex ι)
  rintro ⟨⟨a,b,c⟩,⟨d,e,f⟩⟩
  exact pivot_entry D A hA x y hz a b c d e f

end
end B26.Color
