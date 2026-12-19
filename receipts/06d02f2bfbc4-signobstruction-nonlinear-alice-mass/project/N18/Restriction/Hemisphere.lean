import N18.Restriction.Path

/-!
# A hemispherical response can only point north

Ties are unrestricted. The separating normal need not be chosen measurably.
A countable family of great circles suffices for the almost-everywhere claim.
-/
namespace N18
open MeasureTheory
noncomputable section

/-- Alice uses the sign of a nonzero linear functional, with arbitrary tie rules. -/
def IsSign (X : Direction) (a : Direction → Bool) : Prop :=
  ∀ u, (dot X u < 0 → a u = false) ∧ (0 < dot X u → a u = true)

namespace Restriction

theorem approx (x c : ℝ) (hc : 0 < c) : ∃ A : ℚ, |x-A| < c/2 := by
  obtain ⟨A,hA,kA⟩ := exists_rat_btwn (show x-c/2 < x+c/2 by linarith)
  exact ⟨A,abs_lt.mpr ⟨by linarith, by linarith⟩⟩

theorem plane_approx (x y c : ℝ) (hc : 0 < c) :
    ∃ A B : ℚ, ∀ v : Direction, A*v.x+B*v.y+v.z = 0 → |x*v.x+y*v.y+v.z| < c := by
  obtain ⟨A,hA⟩ := approx x c hc
  obtain ⟨B,hB⟩ := approx y c hc
  refine ⟨A,B,?_⟩
  intro v hv
  have hx : |v.x| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [v.unit, sq_nonneg v.y, sq_nonneg v.z]
  have hy : |v.y| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [v.unit, sq_nonneg v.x, sq_nonneg v.z]
  rw [show x*v.x+y*v.y+v.z = (x-A)*v.x+(y-B)*v.y by linarith only [hv]]
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul, abs_mul]
  nlinarith only [mul_le_mul_of_nonneg_left hx (abs_nonneg (x-A)),
    mul_le_mul_of_nonneg_left hy (abs_nonneg (y-B)), hA,hB]

variable {p : ℝ} (hp : 1/2 < p) (hq : p < 1)

theorem steer_negative (X v : Direction) (hz : X.z < 0)
    (h : |scale p*X.x/X.z*v.x + (-scale p*X.y/X.z)*v.y + v.z| < bias p)
    (b : Bool) : dot X (steer hp hq v b) < 0 := by
  have hden := den_pos hp hq v b
  let L := scale p*X.x/X.z*v.x + (-scale p*X.y/X.z)*v.y + v.z
  have hi : dot X (steer hp hq v b) = X.z * (bias p + sign b * L) / den p v b := by
    simp only [steer,dot,L]
    have hne := hz.ne
    field_simp
    ring
  rw [hi]
  apply div_neg_of_neg_of_pos _ hden
  apply mul_neg_of_neg_of_pos hz
  have hl := abs_lt.mp (show |L| < bias p from h)
  cases b <;> norm_num [sign] <;> linarith only [hl.1,hl.2]

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {f : Strategy Ω}

theorem avoid_plane (sim : Simulates p μ f) (A B : ℚ) :
    ∀ᵐ ω ∂μ, ¬ ∀ v : Direction, A*v.x+B*v.y+v.z = 0 → both hp hq f v ω := by
  obtain ⟨v,he,hv,hp'⟩ := circle A B
  filter_upwards [avoid_path hp hq sim v hv he] with ω h ha
  exact h fun t => ha (v t) (hp' t)

include hp hq in
theorem north (sim : Simulates p μ f) :
    ∀ᵐ ω ∂μ, ∀ X : Direction, IsSign X (f.alice ω) → 0 ≤ X.z := by
  have h := ae_all_iff.mpr (fun A : ℚ => ae_all_iff.mpr
    (fun B : ℚ => avoid_plane hp hq sim A B))
  filter_upwards [h] with ω hw X hX
  by_contra! hz
  have hc : 0 < bias p := by unfold bias; linarith
  obtain ⟨A,B,ha⟩ := plane_approx (scale p*X.x/X.z) (-scale p*X.y/X.z) _ hc
  apply hw A B
  intro v hv b
  exact (hX _).1 (steer_negative hp hq X v hz (ha v hv) b)

end Restriction
end
end N18
