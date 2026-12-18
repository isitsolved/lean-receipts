import LeanFull.Nodes

/-!
# Reduction to clean decompositions (the note's "Reduction" paragraph)

Proof written by GPT (gpt-6.3-astra) from our task sheet, built here unchanged except for the namespace.
-/

open Finset

namespace Comon

/-- Any decomposition `T = ∑_{j<k} λ_j v_j^{⊗5}` of a tensor `T` can be rewritten as a clean one with at most
`k` terms, indexed by a Finset of vectors. -/
theorem exists_clean {m : ℕ} (hm : m ≠ 0) (T : (Fin m → Fin 3) → ℝ) (k : ℕ) (lam : Fin k → ℝ) (v : Fin k → Fin 3 → ℝ)
    (h : ∀ i : Fin m → Fin 3, T i = ∑ j, lam j * ∏ l, v j (i l)) :
    ∃ (S : Finset (Fin 3 → ℝ)) (γ : (Fin 3 → ℝ) → ℝ), S.card ≤ k ∧ IsClean S γ ∧
      ∀ i : Fin m → Fin 3, T i = ∑ w ∈ S, γ w * ∏ l, w (i l) := by
  classical
  let P (w : Fin 3 → ℝ) (i : Fin m → Fin 3) : ℝ := ∏ l, w (i l)
  let Rep (n : ℕ) : Prop :=
    ∃ (S : Finset (Fin 3 → ℝ)) (γ : (Fin 3 → ℝ) → ℝ), S.card ≤ n ∧
      ∀ i : Fin m → Fin 3, T i = ∑ w ∈ S, γ w * P w i

  -- Group equal vectors by summing their weights.
  have hk : Rep k := by
    let γ₀ (w : Fin 3 → ℝ) : ℝ :=
      ∑ j ∈ (Finset.univ : Finset (Fin k)) with v j = w, lam j
    refine ⟨Finset.univ.image v, γ₀, ?_, ?_⟩
    · calc
        (Finset.univ.image v).card ≤ (Finset.univ : Finset (Fin k)).card :=
          Finset.card_image_le
        _ = k := Finset.card_fin k
    · intro i
      rw [h i]
      symm
      refine Finset.sum_image' (fun j => lam j * P (v j) i) ?_
      intro j _
      simp only [γ₀, Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro a ha
      have hav : v a = v j := (Finset.mem_filter.mp ha).2
      rw [hav]

  -- Choose a representation with the smallest possible cardinality bound.
  have hex : ∃ n : ℕ, Rep n := ⟨k, hk⟩
  obtain ⟨S, γ, hcard, hT⟩ := Nat.find_spec hex

  -- Erasing any member must destroy the representation, even with new weights.
  have noErase (x : Fin 3 → ℝ) (hx : x ∈ S) (δ : (Fin 3 → ℝ) → ℝ)
      (he : ∀ i : Fin m → Fin 3, T i = ∑ w ∈ S.erase x, δ w * P w i) :
      False := by
    have hlt : (S.erase x).card < Nat.find hex :=
      lt_of_lt_of_le (Finset.card_erase_lt_of_mem hx) hcard
    exact Nat.find_min hex hlt ⟨S.erase x, δ, le_rfl, he⟩

  -- In particular, no summand can vanish at every entry.
  have nonvanishing (x : Fin 3 → ℝ) (hx : x ∈ S)
      (hz : ∀ i : Fin m → Fin 3, γ x * P x i = 0) : False := by
    apply noErase x hx γ
    intro i
    rw [hT i, ← Finset.sum_erase_add S (fun z => γ z * P z i) hx,
      hz i, add_zero]

  refine ⟨S, γ, le_trans hcard (Nat.find_min' hex hk), ?_, hT⟩
  unfold IsClean
  refine ⟨?_, ?_, ?_⟩
  · intro x hx hzero
    apply nonvanishing x hx
    intro i
    simp [hzero, P, hm]
  · intro x hx hzero
    apply nonvanishing x hx
    intro i
    rw [hzero, zero_mul]
  · intro x hx y hy c hxy
    by_contra hne
    have hx' : x ∈ S.erase y :=
      Finset.mem_erase.mpr ⟨Ne.symm hne, hx⟩
    -- Transfer the contribution of y to x.
    let b (z : Fin 3 → ℝ) : ℝ := if z = x then γ y * c ^ m else 0
    apply noErase y hy (fun z => γ z + b z)
    intro i
    have hP : P y i = c ^ m * P x i := by
      rw [hxy]
      simp only [P, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_fin]
    have hb : (∑ z ∈ S.erase y, b z * P z i) = γ y * P y i := by
      rw [Finset.sum_eq_single_of_mem x hx']
      · simp [b, hP, mul_assoc]
      · intro z _ hzx
        simp [b, hzx]
    simp only [add_mul, Finset.sum_add_distrib]
    rw [hT i, ← Finset.sum_erase_add S (fun z => γ z * P z i) hy, hb]

end Comon
