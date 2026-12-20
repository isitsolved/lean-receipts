import B26.ColorCriterion

/-!
A sufficient inequality without a maximizing hypothesis. Its weights are
reciprocals of binomial coefficients. The expression on the left tests
a merge of two copies, and the one on the right leaves them separate.
-/
namespace B26.Color
open Finset B26.Fock
noncomputable section

def average (p : ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ k ∈ range (p+1), c k / p.choose k

lemma Moments.average_pos {p : ℕ} {P : Poly Three} {c : ℕ → ℝ}
    (hc : Moments p P c) : 0 < average p c := by
  refine sum_pos' (fun i _ => div_nonneg (hc.2.1 i) (by positivity)) ?_
  exact ⟨0, by simp, by simp [hc.1]⟩

lemma average_mul (p : ℕ) (c : ℕ → ℝ) (v : ℝ) :
    average p (fun k => v * c k) = v * average p c := by
  simp only [average, mul_sum, mul_div_assoc]

def MergedMoments (p : ℕ) (P : Poly Three) (d : ℕ → ℝ) : Prop :=
  ∀ z : ℂ, evaluate (mm (probe z) link) P = ∑ k ∈ range (p+1), (d k : ℂ) * z ^ k

/-- This candidate inequality only uses the structural constraints.
The input polynomials need not come from a maximizing pair. -/
def AverageBound (p q r : ℕ) : Prop :=
  ∀ P Q S c d, Shape p q r P Q S → Moments p P c → MergedMoments p P d →
    average p d ≤ yang (p/2) (q/2) (r/2) * average p c

theorem Feasible.merged {p q r : ℕ} {P Q S : Poly Three} {F : ℝ}
    (h : Feasible p q r P Q S F) {c : ℕ → ℝ} (hc : Moments p P c) :
    MergedMoments p P (fun k => F * c k) := by
  intro z
  have hh := h.mix (adj (probe z))
  rw [probe_two] at hh
  simp only [hh, hc.2.2, mul_sum, Complex.ofReal_mul, mul_assoc]

theorem AverageBound.sharp {p q r : ℕ} (ha : AverageBound p q r) : Sharp p q r := by
  intro P Q S F h
  obtain ⟨c,hc⟩ := h.moments
  have he := ha P Q S c _ h.toShape hc (h.merged hc)
  rw [average_mul] at he
  exact le_of_mul_le_mul_right he hc.average_pos

end
end B26.Color
