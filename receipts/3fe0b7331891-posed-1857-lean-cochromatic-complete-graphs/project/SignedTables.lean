import SignedExpansion
import SignedSubmasks
import SignedWeights

/-! Exact finite differences of the coloring count on all 256 vertex subsets.
The checked rows store unsigned 32-bit values in the order of their subset masks. -/
namespace SignedExample
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem firstE_r0 (m : Mask) : (transition first)^[0] (base false) (decodeMask m) = packedEntry firstE0 m := by
  have chk : ∀ i : Fin 256, base false (decodeMask (BitVec.ofFin i)) = packedEntry firstE0 (BitVec.ofFin i) := by decide +kernel
  exact chk m.toFin
private theorem firstE_r1 (m : Mask) : (transition first)^[1] (base false) (decodeMask m) = packedEntry firstE1 m := by
  change (transition first)^[0+1] (base false) (decodeMask m) = _
  rw [Function.iterate_succ_apply',fast_transition _ _ _ _ first_weights firstE_r0]
  apply subRow_sound
  intro chunk
  fin_cases chunk <;> rfl
private theorem firstE_r2 (m : Mask) : (transition first)^[2] (base false) (decodeMask m) = packedEntry firstE2 m := by
  change (transition first)^[1+1] (base false) (decodeMask m) = _
  rw [Function.iterate_succ_apply',fast_transition _ _ _ _ first_weights firstE_r1]
  apply subRow_sound
  intro chunk
  fin_cases chunk <;> rfl
private theorem firstE_r3 (m : Mask) : (transition first)^[3] (base false) (decodeMask m) = packedEntry firstE3 m := by
  change (transition first)^[2+1] (base false) (decodeMask m) = _
  rw [Function.iterate_succ_apply',fast_transition _ _ _ _ first_weights firstE_r2]
  apply subRow_sound
  intro chunk
  fin_cases chunk <;> rfl
private theorem firstE_r4 (m : Mask) : (transition first)^[4] (base false) (decodeMask m) = packedEntry firstE4 m := by
  change (transition first)^[3+1] (base false) (decodeMask m) = _
  rw [Function.iterate_succ_apply',fast_transition _ _ _ _ first_weights firstE_r3]
  apply subRow_sound
  intro chunk
  fin_cases chunk <;> rfl
private theorem firstE_r5 (m : Mask) : (transition first)^[5] (base false) (decodeMask m) = packedEntry firstE5 m := by
  change (transition first)^[4+1] (base false) (decodeMask m) = _
  rw [Function.iterate_succ_apply',fast_transition _ _ _ _ first_weights firstE_r4]
  apply subRow_sound
  intro chunk
  fin_cases chunk <;> rfl
private theorem firstE_r6 (m : Mask) : (transition first)^[6] (base false) (decodeMask m) = packedEntry firstE6 m := by
  change (transition first)^[5+1] (base false) (decodeMask m) = _
  rw [Function.iterate_succ_apply',fast_transition _ _ _ _ first_weights firstE_r5]
  apply subRow_sound
  intro chunk
  fin_cases chunk <;> rfl
private theorem firstE_r7 (m : Mask) : (transition first)^[7] (base false) (decodeMask m) = packedEntry firstE7 m := by
  change (transition first)^[6+1] (base false) (decodeMask m) = _
  rw [Function.iterate_succ_apply',fast_transition _ _ _ _ first_weights firstE_r6]
  apply subRow_sound
  intro chunk
  fin_cases chunk <;> rfl
private theorem firstE_r8 (m : Mask) : (transition first)^[8] (base false) (decodeMask m) = packedEntry firstE8 m := by
  change (transition first)^[7+1] (base false) (decodeMask m) = _
  rw [Function.iterate_succ_apply',fast_transition _ _ _ _ first_weights firstE_r7]
  apply subRow_sound
  intro chunk
  fin_cases chunk <;> rfl
private theorem firstO_r0 (m : Mask) : (transition first)^[0] (base true) (decodeMask m) = packedEntry firstO0 m := by
  have chk : ∀ i : Fin 256, base true (decodeMask (BitVec.ofFin i)) = packedEntry firstO0 (BitVec.ofFin i) := by decide +kernel
  exact chk m.toFin
private theorem firstO_r1 (m : Mask) : (transition first)^[1] (base true) (decodeMask m) = packedEntry firstO1 m := by
  change (transition first)^[0+1] (base true) (decodeMask m) = _
  rw [Function.iterate_succ_apply',fast_transition _ _ _ _ first_weights firstO_r0]
  apply subRow_sound
  intro chunk
  fin_cases chunk <;> rfl
private theorem firstO_r2 (m : Mask) : (transition first)^[2] (base true) (decodeMask m) = packedEntry firstO2 m := by
  change (transition first)^[1+1] (base true) (decodeMask m) = _
  rw [Function.iterate_succ_apply',fast_transition _ _ _ _ first_weights firstO_r1]
  apply subRow_sound
  intro chunk
  fin_cases chunk <;> rfl
private theorem firstO_r3 (m : Mask) : (transition first)^[3] (base true) (decodeMask m) = packedEntry firstO3 m := by
  change (transition first)^[2+1] (base true) (decodeMask m) = _
  rw [Function.iterate_succ_apply',fast_transition _ _ _ _ first_weights firstO_r2]
  apply subRow_sound
  intro chunk
  fin_cases chunk <;> rfl
private theorem firstO_r4 (m : Mask) : (transition first)^[4] (base true) (decodeMask m) = packedEntry firstO4 m := by
  change (transition first)^[3+1] (base true) (decodeMask m) = _
  rw [Function.iterate_succ_apply',fast_transition _ _ _ _ first_weights firstO_r3]
  apply subRow_sound
  intro chunk
  fin_cases chunk <;> rfl
private theorem firstO_r5 (m : Mask) : (transition first)^[5] (base true) (decodeMask m) = packedEntry firstO5 m := by
  change (transition first)^[4+1] (base true) (decodeMask m) = _
  rw [Function.iterate_succ_apply',fast_transition _ _ _ _ first_weights firstO_r4]
  apply subRow_sound
  intro chunk
  fin_cases chunk <;> rfl
private theorem firstO_r6 (m : Mask) : (transition first)^[6] (base true) (decodeMask m) = packedEntry firstO6 m := by
  change (transition first)^[5+1] (base true) (decodeMask m) = _
  rw [Function.iterate_succ_apply',fast_transition _ _ _ _ first_weights firstO_r5]
  apply subRow_sound
  intro chunk
  fin_cases chunk <;> rfl
private theorem firstO_r7 (m : Mask) : (transition first)^[7] (base true) (decodeMask m) = packedEntry firstO7 m := by
  change (transition first)^[6+1] (base true) (decodeMask m) = _
  rw [Function.iterate_succ_apply',fast_transition _ _ _ _ first_weights firstO_r6]
  apply subRow_sound
  intro chunk
  fin_cases chunk <;> rfl
private theorem firstO_r8 (m : Mask) : (transition first)^[8] (base true) (decodeMask m) = packedEntry firstO8 m := by
  change (transition first)^[7+1] (base true) (decodeMask m) = _
  rw [Function.iterate_succ_apply',fast_transition _ _ _ _ first_weights firstO_r7]
  apply subRow_sound
  intro chunk
  fin_cases chunk <;> rfl
private theorem secondE_r0 (m : Mask) : (transition second)^[0] (base false) (decodeMask m) = packedEntry secondE0 m := by
  have chk : ∀ i : Fin 256, base false (decodeMask (BitVec.ofFin i)) = packedEntry secondE0 (BitVec.ofFin i) := by decide +kernel
  exact chk m.toFin
private theorem secondE_r1 (m : Mask) : (transition second)^[1] (base false) (decodeMask m) = packedEntry secondE1 m := by
  change (transition second)^[0+1] (base false) (decodeMask m) = _
  rw [Function.iterate_succ_apply',fast_transition _ _ _ _ second_weights secondE_r0]
  apply subRow_sound
  intro chunk
  fin_cases chunk <;> rfl
private theorem secondE_r2 (m : Mask) : (transition second)^[2] (base false) (decodeMask m) = packedEntry secondE2 m := by
  change (transition second)^[1+1] (base false) (decodeMask m) = _
  rw [Function.iterate_succ_apply',fast_transition _ _ _ _ second_weights secondE_r1]
  apply subRow_sound
  intro chunk
  fin_cases chunk <;> rfl
private theorem secondE_r3 (m : Mask) : (transition second)^[3] (base false) (decodeMask m) = packedEntry secondE3 m := by
  change (transition second)^[2+1] (base false) (decodeMask m) = _
  rw [Function.iterate_succ_apply',fast_transition _ _ _ _ second_weights secondE_r2]
  apply subRow_sound
  intro chunk
  fin_cases chunk <;> rfl
private theorem secondE_r4 (m : Mask) : (transition second)^[4] (base false) (decodeMask m) = packedEntry secondE4 m := by
  change (transition second)^[3+1] (base false) (decodeMask m) = _
  rw [Function.iterate_succ_apply',fast_transition _ _ _ _ second_weights secondE_r3]
  apply subRow_sound
  intro chunk
  fin_cases chunk <;> rfl
private theorem secondE_r5 (m : Mask) : (transition second)^[5] (base false) (decodeMask m) = packedEntry secondE5 m := by
  change (transition second)^[4+1] (base false) (decodeMask m) = _
  rw [Function.iterate_succ_apply',fast_transition _ _ _ _ second_weights secondE_r4]
  apply subRow_sound
  intro chunk
  fin_cases chunk <;> rfl
private theorem secondE_r6 (m : Mask) : (transition second)^[6] (base false) (decodeMask m) = packedEntry secondE6 m := by
  change (transition second)^[5+1] (base false) (decodeMask m) = _
  rw [Function.iterate_succ_apply',fast_transition _ _ _ _ second_weights secondE_r5]
  apply subRow_sound
  intro chunk
  fin_cases chunk <;> rfl
private theorem secondE_r7 (m : Mask) : (transition second)^[7] (base false) (decodeMask m) = packedEntry secondE7 m := by
  change (transition second)^[6+1] (base false) (decodeMask m) = _
  rw [Function.iterate_succ_apply',fast_transition _ _ _ _ second_weights secondE_r6]
  apply subRow_sound
  intro chunk
  fin_cases chunk <;> rfl
private theorem secondE_r8 (m : Mask) : (transition second)^[8] (base false) (decodeMask m) = packedEntry secondE8 m := by
  change (transition second)^[7+1] (base false) (decodeMask m) = _
  rw [Function.iterate_succ_apply',fast_transition _ _ _ _ second_weights secondE_r7]
  apply subRow_sound
  intro chunk
  fin_cases chunk <;> rfl
private theorem secondO_r0 (m : Mask) : (transition second)^[0] (base true) (decodeMask m) = packedEntry secondO0 m := by
  have chk : ∀ i : Fin 256, base true (decodeMask (BitVec.ofFin i)) = packedEntry secondO0 (BitVec.ofFin i) := by decide +kernel
  exact chk m.toFin
private theorem secondO_r1 (m : Mask) : (transition second)^[1] (base true) (decodeMask m) = packedEntry secondO1 m := by
  change (transition second)^[0+1] (base true) (decodeMask m) = _
  rw [Function.iterate_succ_apply',fast_transition _ _ _ _ second_weights secondO_r0]
  apply subRow_sound
  intro chunk
  fin_cases chunk <;> rfl
private theorem secondO_r2 (m : Mask) : (transition second)^[2] (base true) (decodeMask m) = packedEntry secondO2 m := by
  change (transition second)^[1+1] (base true) (decodeMask m) = _
  rw [Function.iterate_succ_apply',fast_transition _ _ _ _ second_weights secondO_r1]
  apply subRow_sound
  intro chunk
  fin_cases chunk <;> rfl
private theorem secondO_r3 (m : Mask) : (transition second)^[3] (base true) (decodeMask m) = packedEntry secondO3 m := by
  change (transition second)^[2+1] (base true) (decodeMask m) = _
  rw [Function.iterate_succ_apply',fast_transition _ _ _ _ second_weights secondO_r2]
  apply subRow_sound
  intro chunk
  fin_cases chunk <;> rfl
private theorem secondO_r4 (m : Mask) : (transition second)^[4] (base true) (decodeMask m) = packedEntry secondO4 m := by
  change (transition second)^[3+1] (base true) (decodeMask m) = _
  rw [Function.iterate_succ_apply',fast_transition _ _ _ _ second_weights secondO_r3]
  apply subRow_sound
  intro chunk
  fin_cases chunk <;> rfl
private theorem secondO_r5 (m : Mask) : (transition second)^[5] (base true) (decodeMask m) = packedEntry secondO5 m := by
  change (transition second)^[4+1] (base true) (decodeMask m) = _
  rw [Function.iterate_succ_apply',fast_transition _ _ _ _ second_weights secondO_r4]
  apply subRow_sound
  intro chunk
  fin_cases chunk <;> rfl
private theorem secondO_r6 (m : Mask) : (transition second)^[6] (base true) (decodeMask m) = packedEntry secondO6 m := by
  change (transition second)^[5+1] (base true) (decodeMask m) = _
  rw [Function.iterate_succ_apply',fast_transition _ _ _ _ second_weights secondO_r5]
  apply subRow_sound
  intro chunk
  fin_cases chunk <;> rfl
private theorem secondO_r7 (m : Mask) : (transition second)^[7] (base true) (decodeMask m) = packedEntry secondO7 m := by
  change (transition second)^[6+1] (base true) (decodeMask m) = _
  rw [Function.iterate_succ_apply',fast_transition _ _ _ _ second_weights secondO_r6]
  apply subRow_sound
  intro chunk
  fin_cases chunk <;> rfl
private theorem secondO_r8 (m : Mask) : (transition second)^[8] (base true) (decodeMask m) = packedEntry secondO8 m := by
  change (transition second)^[7+1] (base true) (decodeMask m) = _
  rw [Function.iterate_succ_apply',fast_transition _ _ _ _ second_weights secondO_r7]
  apply subRow_sound
  intro chunk
  fin_cases chunk <;> rfl
theorem signed_counts_equal (odd : Bool) (m : ℕ) : count first odd m .univ = count second odd m .univ := by
  apply equal_all_sizes
  intro j hj
  have hu : decodeMask 255 = Finset.univ := by decide +kernel
  have : j≤8 := by simpa using hj
  rw [←hu]
  cases odd <;> interval_cases j <;>
    simp only [firstE_r0,firstE_r1,firstE_r2,firstE_r3,firstE_r4,firstE_r5,firstE_r6,firstE_r7,firstE_r8,firstO_r0,firstO_r1,firstO_r2,firstO_r3,firstO_r4,firstO_r5,firstO_r6,firstO_r7,firstO_r8,secondE_r0,secondE_r1,secondE_r2,secondE_r3,secondE_r4,secondE_r5,secondE_r6,secondE_r7,secondE_r8,secondO_r0,secondO_r1,secondO_r2,secondO_r3,secondO_r4,secondO_r5,secondO_r6,secondO_r7,secondO_r8] <;> rfl

#print axioms signed_counts_equal
end SignedExample
