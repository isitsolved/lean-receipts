import N18.Triple.Tests1
import N18.Triple.Tests2
import N18.Triple.Tests3
import N18.Triple.Tests4
import N18.Triple.Tests5
import N18.Triple.Tests6
import N18.Triple.Tests7
import N18.Triple.Tests8
import N18.Triple.Tests9
import N18.Triple.Tests10
import N18.Triple.Tests11
import N18.Triple.Tests12
import N18.Triple.Region
import N18.Coupled.Result

/-!
# Exact one-bit projective simulation for 59/100 ≤ p < 1

The three-product law covers bias 0.18 through 0.20. The previous
constructions take over at bias 0.20.
-/
namespace N18

namespace Triple

theorem joined : Region 0 1000000000 180000000 200000000 := by
  have h₁ : Region 0 760000000 180000000 184000000 := covered1
  have h₂ : Region 0 760000000 184000000 188500000 := covered2
  have h₃ : Region 0 760000000 188500000 194000000 := covered3
  have h₄ : Region 0 760000000 194000000 200000000 := covered4
  have h₅ : Region 760000000 965000000 180000000 184000000 := covered5
  have h₆ : Region 760000000 965000000 184000000 189000000 := covered6
  have h₇ : Region 760000000 965000000 189000000 195000000 := covered7
  have h₈ : Region 760000000 965000000 195000000 200000000 := covered8
  have h₉ : Region 965000000 990000000 180000000 190000000 := covered9
  have h₁₀ : Region 965000000 990000000 190000000 200000000 := covered10
  have h₁₁ : Region 990000000 1000000000 180000000 190000000 := covered11
  have h₁₂ : Region 990000000 1000000000 190000000 200000000 := covered12
  have a := ((h₁.biasJoin h₂).biasJoin h₃).biasJoin h₄
  have b := ((h₅.biasJoin h₆).biasJoin h₇).biasJoin h₈
  exact ((a.tiltJoin b).tiltJoin (h₉.biasJoin h₁₀)).tiltJoin (h₁₁.biasJoin h₁₂)

end Triple

theorem fifty_nine_hundredths {p : ℝ} (hp : 59/100 ≤ p) (hq : p < 1) : OneBit p := by
  rcases le_total p (3/5) with h|h
  · exact Triple.region_suffices Triple.joined hp h
  · exact three_fifths h hq

/-- A single shared probability law works for all finite-outcome local
projective measurements at a fixed Schmidt parameter in this range. -/
theorem fifty_nine_hundredths_projective {p : ℝ} (hp : 59/100 ≤ p) (hq : p < 1) :
    Quantum.ProjectiveOneBit p :=
  Quantum.all_projective (by linarith) hq.le (fifty_nine_hundredths hp hq)

theorem question_iff_below_fifty_nine_hundredths :
    Question ↔ ∀ p : ℝ, 1/2 < p → p < 59/100 → OneBit p := by
  constructor
  · exact fun h p hp hq => h p hp (by linarith)
  intro h p hp hq
  rcases lt_or_ge p (59/100) with hl | hl
  · exact h p hp hl
  · exact fifty_nine_hundredths hl hq

theorem not_question_iff_fifty_nine_hundredths_witness :
    ¬ Question ↔ ∃ p : ℝ, 1/2 < p ∧ p < 59/100 ∧
      ∃ (ι : Type) (_ : Fintype ι) (t : ι → Trial) (w : ι → ℝ) (L : ℝ),
        (∀ ω : Plan, ∑ i, w i * vertex t ω i ≤ L) ∧
        L < ∑ i, w i * (t i).target p := by
  rw [question_iff_below_fifty_nine_hundredths]
  simp only [oneBit_iff_bellBound, BellBound, not_forall, not_le, exists_prop]

#print axioms fifty_nine_hundredths
#print axioms fifty_nine_hundredths_projective
#print axioms question_iff_below_fifty_nine_hundredths
#print axioms not_question_iff_fifty_nine_hundredths_witness
end N18
