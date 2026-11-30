import SignedCounting
import Mathlib.Data.BitVec

namespace SignedExample

abbrev Mask := BitVec 8
instance maskFintype : Fintype Mask := Fintype.ofEquiv (Fin (2^8)) (BitVec.equivFin (m:=8)).toEquiv.symm

def decodeMask (m : Mask) : Finset V := Finset.univ.filter fun i => m.getLsbD i.val

@[simp] theorem mem_decodeMask (m : Mask) (i : V) : i∈decodeMask m ↔ m.getLsbD i.val = true := by
  simp [decodeMask]

theorem decode_inj : Function.Injective decodeMask := by
  intro a b hab
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have eq : (⟨i,hi⟩ : V)∈decodeMask a ↔ (⟨i,hi⟩ : V)∈decodeMask b := by rw [hab]
  simpa using eq

noncomputable def maskEquiv : Mask ≃ Finset V := Equiv.ofBijective decodeMask
  ((Fintype.bijective_iff_injective_and_card _).2 ⟨decode_inj,by rw [Fintype.card_congr BitVec.equivFin.toEquiv]; simp [V]⟩)

@[simp] theorem decode_zero : decodeMask 0=∅ := by ext i; simp

@[simp] theorem decode_inter (x y : Mask) : decodeMask (x &&& y) = decodeMask x ∩ decodeMask y := by
  ext i; simp

@[simp] theorem decode_diff (x y : Mask) : decodeMask (x &&& ~~~y) = decodeMask x \ decodeMask y := by
  ext i; simp [i.isLt]

private theorem maskSubset (x y : Mask) : decodeMask x ⊆ decodeMask y ↔ (x &&& y) = x := by
  rw [←Finset.inter_eq_left,←decode_inter,decode_inj.eq_iff]

private theorem maskNonempty (x : Mask) : (decodeMask x).Nonempty ↔ x≠0 := by
  simp only [Finset.nonempty_iff_ne_empty,←decode_zero,decode_inj.ne_iff]

/-- The numerical recurrence is a sum over submasks of the current vertex set. -/
theorem mask_transition (s : Signing) (g : Finset V → ℕ) (w a : Mask → ℕ)
    (hw : ∀ x, pairChoices s (decodeMask x) = w x)
    (ha : ∀ x, g (decodeMask x) = a x) (m : Mask) :
    transition s g (decodeMask m) =
    ∑ t : Mask, if t≠0 ∧ t &&& m=t then w t * a (m &&& ~~~t) else 0 := by
  let U := decodeMask m
  let B := U.powerset.filter Finset.Nonempty
  let F (T : Finset V) := pairChoices s T * g (U\T)
  change (∑ T ∈ B, F T) = _
  have e : (∑ T : Finset V, if T∈B then F T else 0) = ∑ T ∈ B, F T := by
    rw [←Finset.sum_filter]; simp
  rw [←e, ←maskEquiv.sum_comp]
  apply Finset.sum_congr rfl
  intro t _
  change (if decodeMask t∈B then F (decodeMask t) else 0) = _
  simp only [B,U,Finset.mem_filter,Finset.mem_powerset,maskNonempty,maskSubset]
  by_cases h : t ≠ 0 ∧ t &&& m=t
  · have h' : t &&& m=t ∧ t ≠ 0 := ⟨h.2,h.1⟩
    simp only [if_pos h,if_pos h',F,U,←decode_diff,hw,ha]
  · have h' : ¬(t &&& m=t ∧ t ≠ 0) := fun h' => h ⟨h'.2,h'.1⟩
    simp only [if_neg h,if_neg h']

end SignedExample
