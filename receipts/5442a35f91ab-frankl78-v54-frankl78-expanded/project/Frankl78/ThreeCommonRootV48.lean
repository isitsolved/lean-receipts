import Frankl78.LargeDimension

/-! V48: strengthen the j=3 branch of the conditional proof. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α]

/-- The residual offset at h=2d+7 must be 2, even if d=9. -/
def TwoOffsetWitnessV48 {F : Family α} (R : Root F) : Prop :=
  ∃ x ∈ rootVarying F R.z,
    freq (lower F R.z) x + R.d + 2 = R.k ∧
    ∀ b ∈ rootVarying F R.z,
      freq (lower F R.z) b ≤ freq (lower F R.z) x

theorem root_nine_frontier_v48 {F : Family α} (R : Root F)
    (support : ThreeHitSupportV14 α) (hd : 9 ≤ R.d) :
    2*R.d+7 ≤ R.h ∧ (R.h=2*R.d+7 → TwoOffsetWitnessV48 R) := by
  have hnear := root_near_saturation_v13 R (by omega)
  constructor
  · by_contra hn
    have he : R.h=2*R.d+6 := by omega
    obtain ⟨x,hx,δ,hδ,hmax,hlo,hhi⟩ :=
      root_residual_offsets R (s:=6) (by decide) (by omega) he
    exact root_large_three_hit_v48 R support hd he (Or.inl ⟨rfl,by omega⟩) hx hδ hmax
  · intro he
    obtain ⟨x,hx,δ,hδ,hmax,hlo,hhi⟩ :=
      root_residual_offsets R (s:=7) (by decide) (by omega) he
    by_cases heq : δ=2
    · exact ⟨x,hx,by rwa [heq] at hδ,hmax⟩
    · exact False.elim (root_large_three_hit_v48 R support hd he (Or.inr ⟨rfl,by omega⟩) hx hδ hmax)

/-- Explicit residual. It retains the actual family and the offset witness,
so accepting a scalar key alone can never certify a contradiction. -/
def ThreeResidualV48 (α : Type*) [DecidableEq α] : Prop :=
  ∀ (F : Family α) (R : Root F) (t : ℕ), R.j=3 →
    (R.d,R.h,R.g,t) ∈ ThreeV48.keys 25 → R.k=R.h+R.g+t+2 →
    (R.h=25 → TwoOffsetWitnessV48 R) → False

theorem root_three_from_residual_v48 (support : ThreeHitSupportV14 α)
    (res : ThreeResidualV48 α) (F : Family α) (R : Root F) (t : ℕ) (hj : R.j=3)
    (H : ThreeV48.Scalar R.k R.d R.h R.g t) (ht : 2≤t) : False := by
  have hd := H.2.1
  have hfront := root_nine_frontier_v48 R support hd
  obtain ⟨hkey,hk⟩ := ThreeV48.refine_scalar H ht (by omega) (by omega)
  apply res F R t hj hkey hk
  intro hh
  apply hfront.2
  omega

#print axioms root_nine_frontier_v48
#print axioms root_three_from_residual_v48
end Frankl78
