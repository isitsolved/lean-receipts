import Mathlib

namespace Menage

/-- A permutation avoiding the two cyclic offsets 0 and k, as in A354408. -/
def Avoids {n : ℕ} (k : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i, σ i ≠ i ∧ (σ i).val ≠ (i.val + k) % n

instance {n k : ℕ} (σ : Equiv.Perm (Fin n)) : Decidable (Avoids k σ) :=
  inferInstanceAs (Decidable (∀ i, σ i ≠ i ∧ (σ i).val ≠ (i.val+k)%n))

def T (n k : ℕ) := Fintype.card {σ : Equiv.Perm (Fin n) // Avoids k σ}

def U (n : ℕ) := T n 1

theorem U_zero : U 0 = 1 := by decide
theorem U_two : U 2 = 0 := by decide
theorem U_three : U 3 = 1 := by decide

/-- Introduce a new first position. Send it to the old first value, and send
the old first position to the new value. Other positions retain their images. -/
private def insertFirst {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n+1)) :=
  Equiv.Perm.decomposeFin.symm ((σ 0).succ, σ)

private theorem insertFirst_avoids {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {σ : Equiv.Perm (Fin n)} (hσ : Avoids 1 σ) : Avoids 1 (insertFirst σ) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [insertFirst, Equiv.Perm.decomposeFin_symm_apply_zero]
    have hz := (hσ 0).1
    have hpos : 0 < (σ 0).val := by
      by_contra! h
      exact hz (Fin.ext (by simpa using h))
    simp [Fin.succ_ne_zero, Nat.mod_eq_of_lt (show 1<n+1 by omega), hpos.ne']
  · rw [insertFirst, Equiv.Perm.decomposeFin_symm_apply_succ]
    by_cases hj : j = 0
    · subst j
      rw [Equiv.swap_apply_right]
      refine ⟨by simp, ?_⟩
      simp only [Fin.val_zero, Fin.val_succ]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · have hsj : (σ j).succ ≠ (σ 0).succ :=
        fun h => hj (σ.injective (Fin.succ_injective _ h))
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hsj]
      refine ⟨fun h => (hσ j).1 (Fin.succ_injective _ h), ?_⟩
      have hjn := j.isLt
      by_cases hlast : j.val+1=n
      · simp [Fin.val_succ, hlast]
      · have hsmall : j.val+1<n := by omega
        have hz := (hσ j).2
        rw [Nat.mod_eq_of_lt hsmall] at hz
        simp only [Fin.val_succ]
        rw [Nat.mod_eq_of_lt (by omega)]
        omega

theorem U_mono_step {n : ℕ} (hn : 2≤n) : U n ≤ U (n+1) := by
  letI : NeZero n := ⟨by omega⟩
  apply Fintype.card_le_of_injective
    (fun σ : {σ : Equiv.Perm (Fin n) // Avoids 1 σ} =>
      (⟨insertFirst σ.1, insertFirst_avoids hn σ.2⟩ :
        {σ : Equiv.Perm (Fin (n+1)) // Avoids 1 σ}))
  intro a b hab
  apply Subtype.ext
  exact congrArg Prod.snd (Equiv.Perm.decomposeFin.symm.injective (congrArg Subtype.val hab))

theorem U_mono {a b : ℕ} (ha : 2≤a) (h : a≤b) : U a ≤ U b := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b h ih => exact le_trans ih (U_mono_step (by omega))

theorem U_pos {n : ℕ} (hn : 3≤n) : 0<U n := by
  have h := U_mono (show 2≤3 by decide) hn
  rw [U_three] at h
  omega

end Menage
