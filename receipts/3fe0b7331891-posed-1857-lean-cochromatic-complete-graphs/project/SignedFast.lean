import SignedData

namespace SignedExample

def sumUntil (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sumUntil f n + f n

theorem sumUntil_eq (f : ℕ → ℕ) (n : ℕ) : sumUntil f n = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp [sumUntil]
  | succ n ih => simp [sumUntil,ih,Finset.sum_range_succ]

def fastStep (w row : ℕ) (m : Mask) : ℕ := sumUntil (fun i =>
  let t := BitVec.ofNat 8 i
  if t≠0 ∧ t &&& m=t then packedEntry w t * packedEntry row (m &&& ~~~t) else 0) 256

theorem fast_transition (s : Signing) (g : Finset V → ℕ) (w row : ℕ)
    (hw : ∀ x, pairChoices s (decodeMask x)=packedEntry w x)
    (ha : ∀ x, g (decodeMask x)=packedEntry row x) (m : Mask) :
    transition s g (decodeMask m) = fastStep w row m := by
  rw [mask_transition s g (packedEntry w) (packedEntry row) hw ha, fastStep, sumUntil_eq]
  let E := (BitVec.equivFin (m:=8)).toEquiv
  rw [←E.symm.sum_comp]
  rw [←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  have eq : BitVec.ofNat 8 i.val = E.symm i := by
    apply BitVec.eq_of_toNat_eq; change i.val % 256=i.val; exact Nat.mod_eq_of_lt i.isLt
  simp only [eq]

end SignedExample
