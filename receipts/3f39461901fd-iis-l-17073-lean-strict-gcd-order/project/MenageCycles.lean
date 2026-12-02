import MenageBasic

namespace Menage

/-- On the product board, the cyclic displacement increments the first
coordinate and leaves the cycle label fixed. -/
def next {m d : ℕ} (i : Fin m × Fin d) := (finRotate m i.1, i.2)

def ProductAvoids {d m : ℕ} (σ : Equiv.Perm (Fin m × Fin d)) : Prop :=
  ∀ i, σ i ≠ i ∧ σ i ≠ next i

instance {d m : ℕ} (σ : Equiv.Perm (Fin m × Fin d)) : Decidable (ProductAvoids σ) :=
  inferInstanceAs (Decidable (∀ i, σ i ≠ i ∧ σ i ≠ next i))

def productCount (d m : ℕ) :=
  Fintype.card {σ : Equiv.Perm (Fin m × Fin d) // ProductAvoids σ}

private noncomputable def multIndex {m t : ℕ} [NeZero m] (h : m.Coprime t) :
    Equiv.Perm (Fin m) :=
  let f : Fin m → Fin m := fun i => ⟨(i.val*t)%m, Nat.mod_lt _ (NeZero.pos m)⟩
  have hi : Function.Injective f := fun i j e => by
    have he : (i.val*t) ≡ (j.val*t) [MOD m] := congrArg Fin.val e
    exact Fin.ext (by simpa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt]
      using he.cancel_right_of_coprime h)
  Equiv.ofBijective f ⟨hi, Finite.surjective_of_injective hi⟩

private noncomputable def label {m d t : ℕ} [NeZero m] (h : m.Coprime t) :
    (Fin m × Fin d) ≃ Fin (m*d) :=
  ((multIndex h).prodCongr (Equiv.refl _)).trans finProdFinEquiv

private theorem label_val {m d t : ℕ} [NeZero m] (h : m.Coprime t) (i : Fin m × Fin d) :
    (label h i).val = i.2.val+d*(i.1.val*t % m) := rfl

theorem finRotate_val {m : ℕ} (hm : 2 ≤ m) (i : Fin m) :
    (finRotate m i).val = (i.val+1)%m := by
  cases m with
  | zero => omega
  | succ m =>
    rw [finRotate_succ_apply, Fin.val_add]
    simp [Nat.mod_eq_of_lt (by omega : 1 < m+1)]

private theorem label_next {m d t : ℕ} [NeZero m] (h : m.Coprime t) (hm : 2 ≤ m)
    (i : Fin m × Fin d) :
    (label h (next i)).val = ((label h i).val + d*t)%(m*d) := by
  have h1 : (finRotate m i.1).val*t ≡ (i.1.val*t+t) [MOD m] := by
    rw [finRotate_val hm]
    simpa [Nat.add_mul] using (Nat.mod_modEq (i.1.val+1) m).mul_right t
  have h2 : ((finRotate m i.1).val*t)%m ≡ (i.1.val*t%m+t) [MOD m] :=
    (Nat.mod_modEq _ _).trans (h1.trans ((Nat.mod_modEq _ _).symm.add_right t))
  have h3 := (h2.mul_left' d).add_left i.2.val
  rw [Nat.mul_comm d m, Nat.mul_add, ← Nat.add_assoc] at h3
  change (i.2.val+d*((finRotate m i.1).val*t%m))%(m*d) =
    (i.2.val+d*(i.1.val*t%m)+d*t)%(m*d) at h3
  simpa only [← label_val h i, ← show (label h (next i)).val =
    i.2.val+d*((finRotate m i.1).val*t%m) from rfl,
    Nat.mod_eq_of_lt (label h (next i)).isLt] using h3

/-- Relabel the residues modulo n by a cycle number and a position in that
cycle. Both forbidden cells in every row are carried to the product board. -/
theorem T_eq_productCount {m d t : ℕ} (hm : 2 ≤ m) (hc : m.Coprime t) :
    T (m*d) (d*t) = productCount d m := by
  letI : NeZero m := ⟨by omega⟩
  let a : (Fin m × Fin d) ≃ Fin (m*d) := label hc
  apply Eq.symm
  apply Fintype.card_congr <| a.permCongr.subtypeEquiv ?_
  intro σ
  constructor
  · intro h j
    obtain ⟨i,rfl⟩ := a.surjective j
    have hf := h i
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    refine ⟨fun he => hf.1 (a.injective he), ?_⟩
    rw [← label_next hc hm]
    exact fun he => hf.2 (a.injective (Fin.ext he))
  · intro h i
    obtain ⟨h₁,h₂⟩ := h (a i)
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply] at h₁ h₂
    refine ⟨fun he => h₁ (congrArg a he), ?_⟩
    intro he
    apply h₂
    rw [he]
    exact label_next hc hm i

end Menage
