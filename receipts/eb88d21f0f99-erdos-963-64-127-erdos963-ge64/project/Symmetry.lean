import Profile
namespace H17Proof
open Finset

/-- A single class map need not permute all 32 classes. -/
def MapsClass (k r s : ℤ) :=
  0 < s ∧ s < 64 ∧ ((k*r)%128 = s ∨ (-(k*r))%128 = s)

lemma fold_lift {a : ℕ} {t z : ℤ}
    (h : t*a = z ∨ t*a = -z) (hz : 0 < z % 128) (hz' : z % 128 < 64) :
    liftOdd t a = z := by
  unfold liftOdd
  rcases h with h|h <;> rw [h] <;> split <;> omega

lemma bucket_mono (A : Finset ℕ) (u k r s : ℤ) (hk : k ≠ 0) (h : MapsClass k r s) :
    (bucket A u r).card ≤ (bucket A (k*u) s).card := by
  obtain ⟨pos,small,alt⟩ := h
  have aux : ∃ d : ℤ, (d = k ∨ d = -k) ∧ (d*r)%128 = s := by
    rcases alt with e|e
    · exact ⟨k, Or.inl rfl,e⟩
    · exact ⟨-k, Or.inr rfl,by rw [neg_mul,e]⟩
  obtain ⟨d,hd,eq⟩ := aux
  have dn : d ≠ 0 := by omega
  refine card_le_card_of_injOn (fun z => d*z) ?_ ?_
  · intro z hz
    obtain ⟨hi,hr⟩ := mem_filter.mp hz
    have mod : d*z % 128 = s := by
      rw [Int.mul_emod,hr,← Int.mul_emod,eq]
    apply mem_filter.mpr
    refine ⟨?_, mod.trans (Int.emod_eq_of_lt (by omega) (by omega)).symm⟩
    obtain ⟨a,ha,ea⟩ := mem_image.mp hi
    refine mem_image.mpr ⟨a,ha,fold_lift (z := d*z) ?_ (by omega) (by omega)⟩
    rw [← ea,mul_assoc]
    rcases hd with rfl|rfl <;> rcases liftSigns u a with e|e <;> simp [e]
  · intro x _ y _ e
    exact mul_left_cancel₀ dn e

def Transforms (k : ℤ) (p q : Profile) :=
  k ≠ 0 ∧ ∀ y ∈ q, ∃ x ∈ p, y.2 ≤ x.2 ∧ MapsClass k x.1 y.1

theorem symmetry {k : ℤ} {p q : Profile} (h : Transforms k p q) (sol : Solved q) :
    Solved p := by
  intro A u hp
  apply sol A (k*u)
  intro y hy
  obtain ⟨x,hx,le,m⟩ := h.2 y hy
  exact le.trans ((hp x hx).trans (bucket_mono A u k x.1 y.1 h.1 m))

#print axioms symmetry
end H17Proof

