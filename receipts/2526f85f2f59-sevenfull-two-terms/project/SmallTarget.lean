import SmallDomain
import Thresholds

noncomputable section
namespace Prizmic.Small

def Spec.value (s : Spec) :=
  if s.M=0 then predicted s.m s.R else alternative s.m s.R s.a s.b

theorem value_strict {s : Spec} (ht : s ∈ table) (hm : s.M ≠ 0) :
    s.value < predicted s.m s.R := by
  obtain ⟨E,_,he,hh⟩ := exceptional_exists ht hm
  rw [Spec.value,if_neg hm,← he]
  exact hh

theorem exceptional_bound {s : Spec} (ht : s ∈ table) (hm : s.M ≠ 0) :
    1000*((s.a:ℝ)*cost s.R (s.R-1) s.R + (s.b:ℝ)*cost s.R s.R (s.R+1)) ≤ 960 := by
  obtain ⟨_,_,hr,_,_,hh⟩ := spec_facts ht
  have hl := (cost_bounds s.R (a:=s.R-1) (b:=s.R) (by omega) (by omega)).2
  have hu := (cost_bounds s.R (a:=s.R) (b:=s.R+1) (by omega) (by omega)).2
  rcases hh with h|⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩
  · contradiction
  all_goals
    rw [h₁,h₂,h₃]
    rw [h₁] at hl hu
    norm_num at hl hu ⊢
    linarith only [hl,hu]

theorem value_budget {s : Spec} (ht : s ∈ table) {E : Edges}
    (hv : Valid s.n s.m E) (hc : dso E ≤ s.value) :
    1000 * totalCost s.R (ends E) ≤ (s.cap:ℝ) := by
  by_cases hm : s.M=0
  · rw [Spec.value,if_pos hm] at hc
    rw [Spec.cap,if_pos hm]
    have hr := (spec_facts ht).2.2.1
    have := totalCost_budget (R:=s.R) (by omega) hv hc
    norm_num
    linarith only [this]
  rw [Spec.value,if_neg hm,alternative] at hc
  rw [Spec.cap,if_neg hm,totalCost_formula,show (ends E).length=s.m by simp [ends,hv.1]]
  change 1000*((s.R:ℝ)^2*(Real.sqrt 2*(dso E - (s.m:ℝ)/Real.sqrt 2))) ≤ _
  have hl : dso E - (s.m:ℝ)/Real.sqrt 2 ≤
      (s.a:ℝ)*g (s.R-1) s.R + (s.b:ℝ)*g s.R (s.R+1) := by linarith only [hc]
  have hh := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg 2)) (sq_nonneg (s.R:ℝ))
  have hbound := exceptional_bound ht hm
  unfold cost at hbound
  norm_num only [Nat.cast_ofNat]
  linarith only [hbound,hh]

end Prizmic.Small
end
#print axioms Prizmic.Small.value_budget

