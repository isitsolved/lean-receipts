import A49.Cube
import A49.Radius

/-!
# The two slices at an arbitrary qubit

A support of size at most 74 forces every marginal to be diagonal in
the indicated product basis. The proof uses the two ranks 100 and 25.
-/

noncomputable section
namespace A49
open OqpA49 Matrix Cube Finset
open scoped ComplexOrder

def toggle (i : Fin 7) (x : Bits 7) : Bits 7 := i.insertNth (!x i) (i.removeNth x)

@[simp] lemma toggle_same (i : Fin 7) (x : Bits 7) : toggle i x i = !x i := by simp [toggle]

@[simp] lemma toggle_twice (i : Fin 7) (x : Bits 7) : toggle i (toggle i x) = x := by
  simp [toggle]

lemma toggle_inj (i : Fin 7) : Function.Injective (toggle i) :=
  Function.LeftInverse.injective (show Function.LeftInverse (toggle i) (toggle i) from
    toggle_twice i)

@[simp] lemma in_toggle (i : Fin 7) (x : Bits 7) (F : Finset (Bits 7)) :
    x ∈ F.image (toggle i) ↔ toggle i x ∈ F := by
  rw [mem_image]
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa
  · exact fun h => ⟨_,h,toggle_twice i x⟩

lemma same_suffix {i : Fin 7} {x y : Bits 7} (h : i.removeNth x = i.removeNth y) :
    x = y ∨ toggle i x = y := by
  by_cases hxy : x i = y i
  · left
    calc
      x = i.insertNth (x i) (i.removeNth x) := (i.insertNth_self_removeNth x).symm
      _ = y := by rw [hxy,h,i.insertNth_self_removeNth]
  · right
    have he : (!x i) = y i := by cases hx : x i <;> cases hy : y i <;> simp_all
    rw [toggle,he,h,i.insertNth_self_removeNth]

variable {P : Op 7} {F : Finset (Bits 7)}

lemma rank_25 (hp : IsQuantumCode 7 25 P) : imageDim P = 25 := by
  have ht := hp.trace_eq
  rw [projection_trace_eq_rank hp.idempotent] at ht
  exact_mod_cast ht

lemma filled (hp : IsQuantumCode 7 25 P) (hF : ∀ x ∉ F, ∀ y, P x y = 0)
    (i : Fin 7) : 100 ≤ (F ∪ F.image (toggle i)).card := by
  let c := response P 25 i
  have hi : Detects (n := 6) i P c := code_detects hp (by decide) i
  have hg : 0 < gap c := by
    rw [show c = response P 25 i from rfl, gap_response]
    linarith [bloch_25 hp i]
  have hd := hi.missing_dim hg hp.trace_eq
  have hd' : imageDim (dep i P) ≤ (F ∪ F.image (toggle i)).card := by
    apply supp_dim
    intro x hx y
    have hz (b : Bool) : i.insertNth b (i.removeNth x) ∉ F := by
      intro h
      apply hx
      have ht : i.removeNth x = i.removeNth (i.insertNth b (i.removeNth x) : Bits 7) :=
        (i.removeNth_insertNth b (i.removeNth x)).symm
      rcases same_suffix ht with he|he
      · exact mem_union_left _ (by rw [he]; exact h)
      · exact mem_union_right _ ((in_toggle _ _ _).mpr (by rw [he]; exact h))
    unfold dep gate
    rw [depolarize_eq_tensorId_partialTrace]
    simp only [tensorId, scaledPartialTrace, partialTrace, Matrix.of_apply,
      Matrix.smul_apply,hF _ (hz _)]
    simp
  let L := (gap c : ℂ)⁻¹ • ((2 : ℂ) • (1 : Op 7) - dep i P)
  have hsum : missing i P c + L * dep i P = 1 := by
    rw [missing, hi.formula]
    simp only [L, Matrix.smul_mul, sub_add_cancel]
  have hr := rank_add_bound (missing i P c) (L * dep i P)
  rw [hsum] at hr
  have hs := (dim_posDef (Matrix.PosDef.one (n := Bits 7) (R := ℂ))).trans hr
  have hz := (dim_mul_right L (dep i P)).trans hd'
  change imageDim (missing i P c) + 4 * 25 = Fintype.card (Bits 7) at hd
  omega

def raiseGate (i : Fin 7) := gate (n := 6) i 1 + Complex.I • gate i 2

lemma raise_support (i : Fin 7) (x y : Bits 7) (h : raiseGate i x y ≠ 0) :
    x i = false ∧ toggle i x = y := by
  by_cases he : i.removeNth x = i.removeNth y
  · rcases same_suffix he with hxy|hxy
    · subst y
      cases hx : x i <;> simp [raiseGate,gate,pauliMat_singleAt_apply,hx,pauli1] at h
    · refine ⟨?_,hxy⟩
      subst y
      cases hx : x i
      · rfl
      · simp [raiseGate,gate,pauliMat_singleAt_apply,hx,he,pauli1,Complex.I_mul_I] at h
  · simp [raiseGate,gate,pauliMat_singleAt_apply,he] at h

theorem small_diagonal (hp : IsQuantumCode 7 25 P) (hF : ∀ x ∉ F, ∀ y, P x y = 0)
    (hs : F.card ≤ 74) (i : Fin 7) :
    response P 25 i 0 = 0 ∧ response P 25 i 1 = 0 := by
  let c := response P 25 i
  let z := (c 0 : ℂ) + Complex.I * (c 1 : ℂ)
  suffices hz : z = 0 by
    have h1 := congrArg Complex.re hz
    have h2 := congrArg Complex.im hz
    simpa [z, c] using And.intro h1 h2
  by_contra hne
  let G := F ∩ F.image (toggle i)
  let S := G.filter fun x => x i = false
  have small : S.card + S.card ≤ G.card := by
    have hsub : S ∪ S.image (toggle i) ⊆ G := by
      intro x hx
      rcases mem_union.mp hx with h|h
      · exact (mem_filter.mp h).1
      · have hh := (mem_filter.mp ((in_toggle _ _ _).mp h)).1
        simp only [G, mem_inter, in_toggle, toggle_twice] at hh ⊢
        exact hh.symm
    have hd : Disjoint S (S.image (toggle i)) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      have h1 := (mem_filter.mp hx).2
      have h2 := (mem_filter.mp ((in_toggle _ _ _).mp hy)).2
      simp [h1] at h2
    have h := card_le_card hsub
    rwa [card_union_of_disjoint hd, card_image_of_injective _ (toggle_inj _)] at h
  have hsum : (F ∪ F.image (toggle i)).card + G.card = F.card + F.card := by
    unfold G
    rw [card_union_add_card_inter, card_image_of_injective _ (toggle_inj _)]
  have hbig := filled hp hF i
  have hc : P * raiseGate i * P = z • P := by
    have hi : Detects (n := 6) i P c := code_detects hp (by decide) i
    have h1 : P * gate i 1 * P = (c 0 : ℂ) • P := hi.compression 0
    have h2 : P * gate i 2 * P = (c 1 : ℂ) • P := hi.compression 1
    rw [raiseGate, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, h1,h2,smul_smul,
      ← add_smul]
  have hid : P * (selectRows S * (raiseGate i * P)) = z • P := by
    rw [← hc, Matrix.mul_assoc]
    ext x y
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine sum_congr rfl fun k _ => ?_
    rw [selectRows, Matrix.diagonal_mul, Matrix.mul_apply]
    by_cases h : k ∈ S
    · simp [h]
    rw [if_neg h,zero_mul,mul_zero]
    by_cases hk : k ∈ F
    · have ha : (∑ l, raiseGate i k l * P l y) = 0 := by
        apply sum_eq_zero
        intro l _
        by_cases hn : raiseGate i k l = 0
        · simp [hn]
        obtain ⟨h1,h2⟩ := raise_support _ _ _ hn
        have hl : l ∉ F := by
          intro h'
          apply h
          exact mem_filter.mpr ⟨mem_inter.mpr ⟨hk,(in_toggle _ _ _).mpr (h2.symm ▸ h')⟩,h1⟩
        rw [hF _ hl,mul_zero]
      rw [ha,mul_zero]
    · have h0 : P x k = 0 := by
        calc
          _ = Pᴴ x k := by rw [hp.hermitian.eq]
          _ = _ := by simp [hF _ hk x]
      rw [h0,zero_mul]
  have hg := (dim_mul_right (z⁻¹ • P) (selectRows S * (raiseGate i * P))).trans
    (dim_mul_left (selectRows S) (raiseGate i * P))
  rw [Matrix.smul_mul, hid, smul_smul, inv_mul_cancel₀ hne, one_smul, rank_25 hp, select_dim] at hg
  omega

end A49
end
