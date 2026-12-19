import N3.Normal
import N3.Arithmetic

/-!
# The unrestricted problem reduces to algebraic entries

After the common unitary and phase choices in Normal.lean, each entry of
each non-reference basis is a trace of four projectors times d^(3/2).
-/
noncomputable section
namespace N3
open Matrix

variable {D I : Type} [Fintype D] [DecidableEq D] {B : I → Mat D}
variable {r s : I} {e : D}

def AlgebraicEntries (B : I → Mat D) : Prop := ∀ i a b, IsAlgebraic ℚ (B i a b)

theorem root_algebraic (d : ℕ) : IsAlgebraic ℚ (root d) := by
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  rw [root_sq]
  exact isAlgebraic_natCast d

theorem Normal.standard (h : Normal B r s e) (a : D) :
    atoms B r a = single a a 1 := by
  unfold atoms ray
  rw [h.first, single_eq_single_vecMulVec_single]
  have hc : (1 : Mat D).col a = Pi.single a 1 := by
    ext i
    simp [Matrix.col, one_apply, Pi.single_apply]
  rw [hc]
  simp

theorem Normal.recover (h : Normal B r s e) (i : I) (hi : r ≠ i) (a b : D) :
    B i a b = root (Fintype.card D) ^ 3 *
      (atoms B r a * atoms B i b * atoms B r e * atoms B s e).trace := by
  rw [h.standard, h.standard, single_mul_mul_single, trace_single_mul, smul_eq_mul, one_mul,
    mul_one]
  change B i a b = root (Fintype.card D) ^ 3 *
    (B i a b * star (B i e b) * (B s e e * star (B s a e)))
  rw [h.row i hi, h.column, h.column, star_inv₀, root_star]
  have hn : root (Fintype.card D) ≠ 0 := root_ne (Fintype.card_pos_iff.mpr ⟨e⟩)
  field_simp

theorem Normal.algebraic [Fintype I] (h : Normal B r s e) (hb : IsMUB B)
    (hc : Fintype.card I = Fintype.card D + 1) : AlgebraicEntries B := by
  have : Nonempty D := ⟨e⟩
  intro i a b
  by_cases hi : r = i
  · subst i
    rw [h.first, one_apply]
    split
    · exact isAlgebraic_one
    · exact isAlgebraic_zero
  rw [h.recover i hi]
  exact ((root_algebraic _).pow 3).mul ((hb.frame hc).four_cycle _ _ _ _ _ _ _ _)

theorem algebraic_iff {d : ℕ} (hd : 2 ≤ d) :
    HasMUBs d (d+1) ↔ ∃ B : Fin (d+1) → Mat (Fin d), IsMUB B ∧ AlgebraicEntries B := by
  constructor
  · rintro ⟨B, h⟩
    let e : Fin d := ⟨0, by omega⟩
    let s : Fin (d+1) := ⟨1, by omega⟩
    obtain ⟨C, hc, hn⟩ := h.normalize 0 s (by intro he; exact Nat.zero_ne_one (congrArg Fin.val he)) e
    exact ⟨C, hc, hn.algebraic hc (by simp)⟩
  · rintro ⟨B, h, _⟩
    exact ⟨B, h⟩

theorem question_algebraic_iff :
    Question ↔ ∃ d : ℕ, 2 ≤ d ∧ ¬ IsPrimePow d ∧
      ∃ B : Fin (d+1) → Mat (Fin d), IsMUB B ∧ AlgebraicEntries B := by
  unfold Question
  exact exists_congr fun _ => and_congr_right fun hd => and_congr_right fun _ => algebraic_iff hd

end N3
