import N18.Triple.Chain

/-! # Joining closed bias and tilt intervals -/
namespace N18.Triple
open Radial
noncomputable section

def Region (l r c d : ℕ) :=
  ∀ p : ℝ, 1/2 < p → p < 1 → val c ≤ bias p → bias p ≤ val d →
  ∀ u : Direction, (val l ≤ |u.z| ∧ |u.z| ≤ val r) →
  ∀ v, Box v → mass v ≤ 0.998 → Sufficient p u v

variable {l m r c d e : ℕ}

theorem Region.biasJoin (h : Region l r c d) (h' : Region l r d e) : Region l r c e := by
  intro p hp hq hc he
  rcases le_total (bias p) (val d) with hd|hd
  · exact h p hp hq hc hd
  · exact h' p hp hq hd he

theorem Region.tiltJoin (h : Region l m c d) (h' : Region m r c d) : Region l r c d := by
  intro p hp hq hc hd u hu
  rcases le_total |u.z| (val m) with hm|hm
  · exact h p hp hq hc hd u ⟨hu.1,hm⟩
  · exact h' p hp hq hc hd u ⟨hm,hu.2⟩

theorem region_suffices (h : Region 0 1000000000 180000000 200000000)
    {p : ℝ} (hp : 59/100 ≤ p) (hq : p ≤ 3/5) : OneBit p := by
  have hp' : 1/2 < p := by linarith
  have hq' : p < 1 := by linarith
  have hc : 0.18 ≤ bias p := by unfold bias; linarith
  have hd : bias p ≤ 0.2 := by unfold bias; linarith
  apply of_average hp' hq' hc hd
  intro u v hv
  rcases le_total (mass v) 0.998 with hl|hl
  · apply h p hp' hq' _ _ u _ v hv hl
    · norm_num [val,Quadrature.Exact.read,dim]
      linarith only [hc]
    · norm_num [val,Quadrature.Exact.read,dim]
      linarith only [hd]
    · rw [val_zero,show val 1000000000 = 1 from val_dim]
      exact ⟨abs_nonneg _,by nlinarith [u.unit,sq_abs u.z,sq_nonneg u.x,sq_nonneg u.y]⟩
  · exact tail hp' hq' hc hd hv hl u

#print axioms region_suffices
end
end N18.Triple
