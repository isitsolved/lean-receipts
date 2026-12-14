import FourierInverse8Quotients
/-! §7. Equal row labels at inverse points select one of two nonsingular
residue ratios. Both identities are exact on the transformed product. -/
noncomputable section
open Polynomial Trinomial.LabelSupport Trinomial.RowDerivative
namespace Trinomial.FiniteApplication
variable {p H E L N k u b Q : ℕ} {s : ℤ} {A B A₁ B₁ : ℤ[X]}
  {K F : Type*} [Field K] [Field F] [DecidableEq F] {ρ : F → K}

theorem RowPair.middle_branches [CharZero F] (v : AddValuation F (WithTop ℚ))
    (hr : (p,s,N,k) ∈ remaining) (f : RowPair p s N k A B L E H u b)
    (g : TransformedFactors A s L E (p^H) A₁ B₁) (φ : ZMod (p^H) →+* K)
    (hv : v p = 1) (hρ : RootReduction v L s ρ) (hq : QuotientReduction L s ρ)
    (hA : A₁.reverse.map (Int.castRingHom K) = (A₁.map (Int.castRingHom K)).reverse)
    (hB : B₁.reverse.map (Int.castRingHom K) = (B₁.map (Int.castRingHom K)).reverse)
    {t : F} (ht : t^L = -(s:F))
    (hm : v ((signedU L s A₁ B₁).eval₂ (Int.castRingHom F) t) = ↑(H:ℚ)) :
    let V := A₁.map (Int.castRingHom K)
    let W := B₁.map (Int.castRingHom K)
    let z := ρ t
    let R := ρ ((signedU L s A₁ B₁).eval₂ (Int.castRingHom F) t / ((p:F)^H*t))
    (V.eval z ≠ 0 ∧ V.reverse.eval z ≠ 0 ∧ R*z = (A₁.coeff 0:K)*V.reverse.eval z/V.eval z) ∨
      (W.eval z ≠ 0 ∧ W.reverse.eval z ≠ 0 ∧
        R = ((A₁.coeff 0:K)*(-(s:K))^E*W.eval z/(z*W.reverse.eval z))*z) := by
  have hl : 0 < L := f.count.symm ▸ Nat.add_pos_left f.first b
  have hs : s=1 ∨ s= -1 := hr.2.1
  have hi : (t⁻¹)^L = -(s:F) := by rw [inv_pow,ht];rcases hs with h|h <;> rw [h] <;> simp
  have hz := (hρ _ ht).1
  have hz' := (hρ _ hi).1
  have hz0 : ρ t ≠ 0 := by
    intro he
    rw [he,zero_pow hl.ne'] at hz
    rcases hs with h|h <;> rw [h] at hz <;> norm_num at hz
  have hinv := (hρ _ ht).2.1
  let I := rowLabels L E u s A φ ρ
  have he := f.rowLabel_values v hr g φ hv hρ t ht
  rw [hm,WithTop.coe_eq_coe] at he
  have hH : 0 < (H:ℚ) := by exact_mod_cast f.positive
  have heq : t ∈ I ↔ t⁻¹ ∈ I := by
    unfold I
    split_ifs at he with h₁ h₂ h₃
    · exact iff_of_true h₁ h₂
    · exfalso;linarith
    · exfalso;linarith
    · exact iff_of_false h₁ h₃
  have htI : t ∈ I ↔ (row (p^H) E u 0 A).eval₂ φ (ρ t) = 0 :=
    (mem_rowLabels φ ρ hl).trans (and_iff_right ht)
  have hiI : t⁻¹ ∈ I ↔ (row (p^H) E u 0 A).eval₂ φ (ρ t)⁻¹ = 0 := by
    rw [←hinv]
    exact (mem_rowLabels φ ρ hl).trans (and_iff_right hi)
  rw [hinv] at hz'
  have hu := f.factor_units hr g φ hz
  have hu' := f.factor_units hr g φ hz'
  rw [inv_inv] at hu'
  obtain ⟨hqA,hqB⟩ := signedU_quotients hs hl (show p.Prime from hr.1).pos
    (Nat.zero_lt_of_lt f.above) g ht
  dsimp only
  rw [←hA,←hB]
  simp only [eval_map]
  by_cases hi : t ∈ I
  · right
    have h0 := hu.2 (hiI.mp (heq.mp hi))
    have h1 := hu'.2 (htI.mp hi)
    have hd : B₁.reverse.eval₂ (Int.castRingHom K) (ρ t) ≠ 0 := by
      rw [eval₂_rev_at _ hz0];exact mul_ne_zero h1 (pow_ne_zero _ hz0)
    refine ⟨h0,hd,?_⟩
    rw [hqB,hq t ht _ _ hd]
    simp only [eval₂_mul,eval₂_C,Int.coe_castRingHom,Int.cast_pow,Int.cast_neg]
    field_simp
  · left
    have h0 := hu.1 (mt hiI.mpr (mt heq.mpr hi))
    have h1 := hu'.1 (mt htI.mpr hi)
    have hd : (A₁*X).eval₂ (Int.castRingHom K) (ρ t) ≠ 0 := by
      rw [eval₂_mul,eval₂_X];exact mul_ne_zero h0 hz0
    refine ⟨h0,?_,?_⟩
    · rw [eval₂_rev_at _ hz0];exact mul_ne_zero h1 (pow_ne_zero _ hz0)
    rw [hqA,hq t ht _ _ hd]
    simp only [eval₂_mul,eval₂_C,eval₂_X,Int.coe_castRingHom]
    field_simp

#print axioms RowPair.middle_branches
end Trinomial.FiniteApplication
