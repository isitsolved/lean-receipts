import N18.Triple.Pairs
import N18.Triple.Arc

/-! # Convexity in latitude, tilt, and bias -/
namespace N18.Triple
open Quadrature Finset
noncomputable section

def row (g : Grid) (c : ℝ) (v d : R3) (S t h z y : ℝ) :=
  ∑ i ∈ range g.n, both c v d z (t*z) (S*h*g.Y i*y)

def estimate (z : Mesh) (g : Grid) (c : ℝ) (v d : R3) (S t h : ℝ) :=
  area (row g c v d S t h) z.p z.ps

variable {S h : ℝ}

theorem row_pieces (g : Grid) (c : ℝ) (v d : R3) (t : ℝ) (hs : 0 ≤ S) (hh : 0 ≤ h) :
    OnPieces (row g c v d S t h) := by
  intro z l z' r a b y hc hl hz _ _ ha hb he hy hu
  simp only [row,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have hn : north c v d (a*z+b*z') = a*north c v d z+b*north c v d z' := by
    simp only [north,vector_line _ hc hz hl ha hb he,dotProduct_add,dotProduct_smul,smul_eq_mul]
    ring
  have ht : south c v (a*z+b*z') = a*south c v z+b*south c v z' := by
    simp only [south,vector_line _ hc hz hl ha hb he,dotProduct_add,dotProduct_smul,smul_eq_mul]
    ring
  have hp := both_mix ha hb v (t*z) (S*h*g.Y i*l) (t*z') (S*h*g.Y i*r) (by ring) hn ht
  rw [show a*(t*z)+b*(t*z')=t*(a*z+b*z') by ring,
    show a*(S*h*g.Y i*l)+b*(S*h*g.Y i*r)=S*h*g.Y i*(a*l+b*r) by ring] at hp
  have hk := mul_nonneg (mul_nonneg hs hh) (g.nonneg hi)
  exact (both_mono c v d _ _ (mul_nonneg hk hy) (mul_le_mul_of_nonneg_left hu hk)).trans hp

theorem row_tilt (g : Grid) (c : ℝ) (v d : R3) (z : ℝ) {y : ℝ} (hy : 0 ≤ y)
    (hs : 0 ≤ S) : Under (fun t h => row g c v d S t h z y) := by
  intro t l t' r a b h _ _ _ _ ha hb he hh hu
  simp only [row,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have hp := both_plane ha hb he c v d z (t*z) (S*l*g.Y i*y) (t'*z) (S*r*g.Y i*y)
  rw [show a*(t*z)+b*(t'*z)=(a*t+b*t')*z by ring,
    show a*(S*l*g.Y i*y)+b*(S*r*g.Y i*y)=S*(a*l+b*r)*g.Y i*y by ring] at hp
  exact (both_mono c v d _ _ (mul_nonneg (mul_nonneg (mul_nonneg hs hh) (g.nonneg hi)) hy)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu hs) (g.nonneg hi)) hy)).trans hp

theorem under_estimate {z : Mesh} (hz : z.Valid) (g : Grid) (c : ℝ)
    (v d : R3) (hs : 0 ≤ S) : Under (estimate z g c v d S) := by
  intro x y x' y' u v' t hx hx' hy hy' hu hv he ht ht'
  exact area_mix (Mesh.covered hz) fun z r _ hr => row_tilt g c v d z hr hs
    x y x' y' u v' t hx hx' hy hy' hu hv he ht ht'

theorem row_bias (g : Grid) (v d₀ d₁ : R3) (c₀ c₁ S₀ S₁ t z : ℝ)
    {a b y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1) (hs : 0 ≤ S) (hh : 0 ≤ h)
    (hu : S ≤ a*S₀+b*S₁) (hy : 0 ≤ y) :
    row g (a*c₀+b*c₁) v (a • d₀+b • d₁) S t h z y ≤
      a*row g c₀ v d₀ S₀ t h z y + b*row g c₁ v d₁ S₁ t h z y := by
  simp only [row,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have hn : north (a*c₀+b*c₁) v (a • d₀+b • d₁) z =
      a*north c₀ v d₀ z + b*north c₁ v d₁ z := by
    simp only [north,add_dotProduct,smul_dotProduct,smul_eq_mul]
    linear_combination (0.18*mass v*z - v ⬝ᵥ ordinateAt Node.north z)*he
  have ht : south (a*c₀+b*c₁) v z = a*south c₀ v z + b*south c₁ v z := by
    unfold south
    linear_combination -(0.18*mass v*z + v ⬝ᵥ ordinateAt Node.south z)*he
  have hp := both_mix ha hb v (t*z) (S₀*h*g.Y i*y) (t*z) (S₁*h*g.Y i*y) (by ring) hn ht
  rw [show a*(t*z)+b*(t*z)=t*z by rw [← add_mul,he,one_mul],
      show a*(S₀*h*g.Y i*y)+b*(S₁*h*g.Y i*y)=(a*S₀+b*S₁)*h*g.Y i*y by ring] at hp
  exact (both_mono _ _ _ _ _ (mul_nonneg (mul_nonneg (mul_nonneg hs hh) (g.nonneg hi)) hy)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hu hh) (g.nonneg hi)) hy)).trans hp

#print axioms row_bias
end
end N18.Triple
