import N18.Triple.Angles

/-! # Upper bound for two opposite longitudes with a signed threshold -/
namespace N18.Triple
open Quadrature Quadrature.Exact Coupled Finset
noncomputable section

def Rule.single (r : Rule) (H V W X B : ℕ) :=
  2*r.n*(H+W-V) + pay r.query (2*r.n) X B (H+(V-(H+W)))

theorem single_bound {r : Rule} (h : Certified r) (H V W X B : ℕ) :
    (∑ i ∈ range r.n, pairPart H ((V:ℝ)-W) X ((B:ℝ)*h.y i)) ≤
      (r.single H V W X B:ℝ) := by
  let T := H + (V-(H+W))
  have ht : (T:ℝ) = max (H:ℝ) ((V:ℝ)-W) := by
    rw [show T=H+(V-(H+W)) by rfl,Nat.cast_add,cast_sub,Nat.cast_add]
    rcases le_total (H:ℝ) ((V:ℝ)-W) with h|h
    · rw [max_eq_right h,max_eq_left (by linarith)]
      ring
    · rw [max_eq_left h,max_eq_right (by linarith)]
      ring
  have eq (i : ℕ) : pairPart H ((V:ℝ)-W) X ((B:ℝ)*h.y i) =
      (2:ℝ)*((↑(H+W-V:ℕ):ℝ)+↑(X-T:ℕ)) +
      ↑(B*h.y i-Exact.dist X T:ℕ) + ↑(B*h.y i-(X+T):ℕ) := by
    rw [pairPart_eq (by positivity) (by positivity) (by positivity)]
    simp only [cast_sub,Nat.cast_add,Nat.cast_mul,cast_dist,ht]
    rw [show (H:ℝ)+(W:ℝ)-V=H-(V-W) by ring]
  have cost (z : ℕ) : (∑ i ∈ range r.n, (↑(B*h.y i-z:ℕ):ℝ)) ≤ r.query B z := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr (h.cost B z)
  simp only [eq,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  change _ ≤ (↑(2*r.n*(H+W-V) +
    ((2*r.n*(X-T)+r.query B (Exact.dist X T)) + r.query B (X+T)):ℕ):ℝ)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [cost (Exact.dist X T),cost (X+T)]

theorem pair_decreasing {V W : ℝ} (h : V ≤ W) (H X B : ℝ) :
    pairPart H W X B ≤ pairPart H V X B := by
  apply add_le_add <;> exact max_le_max (sub_le_sub_left h _) le_rfl

theorem single_scaled {r : Rule} (h : Certified r) (H V W X B : ℕ)
    {c v x : ℝ} {b : ℕ → ℝ}
    (hh : (H:ℝ) = unit*c) (hv : (V:ℝ)-W ≤ unit*v)
    (hx : (X:ℝ) = unit*x) (hb : ∀ i, (B:ℝ)*h.y i = unit*b i) :
    (unit:ℝ)*(∑ i ∈ range r.n, pairPart c v x (b i)) ≤ (r.single H V W X B:ℝ) := by
  refine le_trans ?_ (single_bound h _ _ _ _ _)
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [← pair_scale (Nat.cast_nonneg unit),← hh,← hx,← hb i]
  exact pair_decreasing hv _ _ _

#print axioms single_scaled
end
end N18.Triple

