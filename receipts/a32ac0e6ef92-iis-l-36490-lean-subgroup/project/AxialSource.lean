import AxialScale
import AxialAdditive

namespace Axial

/-- Entrywise integrality is exactly preservation of the standard integer lattice. -/
theorem integralMat_iff_maps_lattice {n : ℕ} (A : Mat n) :
    IntegralMat A ↔ ∀ v : Vec n, IntegralVec v → IntegralVec (A.mulVec v) := by
  refine ⟨fun h _ hv => h.mulVec hv,?_⟩
  intro h i j
  let v : Vec n := fun k => if k=j then 1 else 0
  have hv : IntegralVec v := by
    intro k; by_cases hk : k=j <;> simp [v,hk,Integral.zero,Integral.one]
  have hi := h v hv i
  simpa [v,Matrix.mulVec,dotProduct,mul_ite] using hi

theorem exists_normalized {n : ℕ} (A : Mat n) (hA : A ≠ 0) :
    ∃ t : ℚ, Normalized A t := by
  have he : ∃ i j, A i j ≠ 0 := by
    by_contra! h; apply hA; ext i j; exact h i j
  obtain ⟨i,j,ha⟩ := he
  let a := A i j
  have hass : a ≠ 0 := ha
  obtain ⟨s,hs⟩ := exists_normalized_of_one (a⁻¹ • A) i j (by
    change a⁻¹*a=1; exact inv_mul_cancel₀ hass)
  refine ⟨s/a,div_ne_zero hs.1 hass,?_,?_⟩
  · simpa only [smul_smul,div_eq_mul_inv] using hs.2.1
  · intro u hu hmat
    have hi : IntegralMat ((u*a) • (a⁻¹ • A)) := by
      simpa only [smul_smul,mul_assoc,mul_inv_cancel₀ hass,mul_one] using hmat
    have hmin := hs.2.2 _ (mul_ne_zero hu hass) hi
    rw [abs_div, div_le_iff₀ (abs_pos.mpr hass),←abs_mul]
    exact hmin

theorem AdditiveAction.conjugate_ne_zero {n : ℕ} (g : AdditiveAction n) (A : Mat n)
    (hn : A ≠ 0) (s : ℚ) : g.conjugate A s ≠ 0 := by
  intro h
  have hinv : g.matrix s * g.matrix (-s) = 1 := by rw [←g.at_add,add_neg_cancel,g.at_zero]
  apply hn
  have he := congrArg (fun M : Mat n => g.matrix s*M*g.matrix (-s)) h
  simp [conjugate,←Matrix.mul_assoc,hinv] at he
  simpa [Matrix.mul_assoc,hinv] using he

theorem AdditiveAction.exists_scale {n : ℕ} (g : AdditiveAction n) (A : Mat n) (hn : A ≠ 0) :
    ∃ scale : ℚ → ℚ, ∀ s, Normalized (g.conjugate A s) (scale s) :=
  Classical.axiomOfChoice fun s => exists_normalized _ (g.conjugate_ne_zero A hn s)

theorem zero_axial {n : ℕ} (axis : Vec n) (ha : axis ≠ 0) :
    AxialImage (0 : Mat n) axis = {0} := by
  ext z; constructor
  · rintro ⟨v,hv,he⟩
    simp only [Matrix.zero_mulVec,eq_comm (a := (0 : Vec n)),smul_eq_zero,ha,or_false,
      Int.cast_eq_zero] at he
    exact he
  · rintro rfl; use 0
    exact ⟨fun _ => Integral.zero,by simp⟩

theorem no_minimum_at_zero {n : ℕ} (t : ℚ) : ¬ Normalized (0 : Mat n) t := by
  intro ht
  have hi : IntegralMat ((t/2) • (0:Mat n)) := by
    simp only [smul_zero]; exact fun _ _ => Integral.zero
  have h := ht.2.2 _ (div_ne_zero ht.1 (by norm_num)) hi
  rw [abs_div,abs_of_pos (by norm_num : (0:ℚ)<2)] at h
  have := abs_pos.mpr ht.1
  linarith

end Axial
