import B26.ColorStationary
import B26.ColorSwap

/-! Merging colors two and three. The associated matrix sends the two
exterior factors to their signed exterior product and then applies the
adjoint. All signs are accounted for in ordered determinant coordinates. -/
namespace B26.Color
open Finset B26.Fock
open scoped ComplexConjugate
noncomputable section

def link : Mat ℂ := fun i j =>
  if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then 0 else 1)

set_option maxHeartbeats 600000 in
lemma link_minor (a b c d e f : Bool) :
    minor link (occupancy a b c) (occupancy d e f) =
      if (a = true ↔ d = true) ∧ (b = true → c ≠ true) ∧ (e = true → f ≠ true) ∧
        (b = true ∨ c = true ↔ e = true ∨ f = true) then 1 else 0 := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    simp [minor, occupancy, top, pair, first, second, link]

variable {ι : Type} [LinearOrder ι] [Fintype ι]

lemma block_link (a b c d e f : Finset ι) :
    block link (a,b,c) (d,e,f) =
      if a = d ∧ Disjoint b c ∧ Disjoint e f ∧ b ∪ c = e ∪ f then 1 else 0 := by
  simp only [block, site, link_minor, decide_eq_true_eq, Fintype.prod_ite_zero,
    prod_const_one, forall_and, Ne]
  simp only [Finset.ext_iff, disjoint_left, mem_union]

omit [Fintype ι] in
lemma sign_union (a : Finset ι) {b c : Finset ι} (h : Disjoint b c) :
    sign a b * sign a c = sign a (b ∪ c) := by
  have e : (b ∪ c) \ b = c := by
    ext i
    simp only [mem_sdiff, mem_union]
    have : i ∈ b → i ∉ c := fun hi => disjoint_left.mp h hi
    tauto
  rw [sign,sign,sign,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have eq := phase_join i (show b ⊆ b ∪ c from subset_union_left)
  rwa [e] at eq

lemma combine_same (a s : Finset ι) (x y z : State ι) :
    (∑ e, ∑ f, if Disjoint e f ∧ s = e ∪ f then amp x y z (a,e,f) else 0) =
      sign a s * x a * wedge y z s := by
  rw [wedge, mul_sum]
  have aux (e : Finset ι) (he : e ⊆ s) :
      (∑ f, if Disjoint e f ∧ s = e ∪ f then amp x y z (a,e,f) else 0) =
      sign a s * x a * (sign e (s \ e) * y e * z (s \ e)) := by
    rw [sum_eq_single_of_mem (s \ e) (mem_univ _)]
    · have hd : Disjoint e (s \ e) := disjoint_sdiff
      have hu := union_sdiff_of_subset he
      rw [if_pos ⟨hd, hu.symm⟩, amp, shuffle]
      dsimp only
      rw [sign_union a hd, hu]
      ring
    · intro f _ hf
      refine if_neg fun h => hf ?_
      rw [h.2]
      ext i
      simp only [mem_sdiff, mem_union]
      have : i ∈ e → i ∉ f := fun hi => disjoint_left.mp h.1 hi
      tauto
  rw [← sum_subset (subset_univ s.powerset) (f := fun e =>
    ∑ f, if Disjoint e f ∧ s = e ∪ f then amp x y z (a,e,f) else 0) (by
      intro e _ he
      exact sum_eq_zero fun f _ => if_neg fun h => he (mem_powerset.mpr
        (by rw [h.2]; exact subset_union_left)))]
  exact sum_congr rfl fun e he => aux e (mem_powerset.mp he)

def merged (x y z : State ι) : Vector ι := fun u =>
  shuffle u.1 u.2.1 u.2.2 * x u.1 * cut (wedge y z) u.2.1 u.2.2

theorem act_link (x y z : State ι) : act link (amp x y z) = merged x y z := by
  funext u
  rcases u with ⟨a,b,c⟩
  simp only [act, Fintype.sum_prod_type, block_link, ite_mul, one_mul, zero_mul]
  rw [sum_eq_single_of_mem a (mem_univ _)]
  · by_cases hd : Disjoint b c
    · simp only [hd, true_and]
      rw [combine_same, merged, cut]
      dsimp only
      rw [if_pos hd, shuffle, sign_union a hd]
      calc
        _ = sign b c * sign b c * (sign a (b ∪ c) * x a * wedge y z (b ∪ c)) := by
          rw [sign_sq, one_mul]
        _ = _ := by ring
    · simp [merged, cut, hd]
  · intro d _ hd
    simp [Ne.symm hd]

lemma dot_merged (x y z a b c : State ι) :
    dot (amp x y z) (merged a b c) = innerC x a * innerC (wedge y z) (wedge b c) := by
  rw [← inner_leftCut]
  simp only [dot, Fintype.sum_prod_type, amp, merged, innerC, leftCut, map_mul,
    conj_shuffle, sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  calc
    _ = shuffle i j k * shuffle i j k *
          ((conj (x i) * a i) * (conj (y j) * (conj (z k) * cut (wedge b c) j k))) := by ring
    _ = _ := by rw [shuffle_sq, one_mul]

theorem evaluate_link (x y z : State ι) :
    evaluate link (orbit x y z) = (Fock.sq x : ℂ) * Fock.sq (wedge y z) := by
  rw [evaluate_orbit, act_link, dot_merged, innerC_self, innerC_self]

end
end B26.Color
