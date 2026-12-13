import D1Plan104
import D1Span104

/-! Each slot is one fixed generator, simultaneously over all places.
The estimates for the projective height do not pay for the number of columns. -/
namespace Erdos104D1
open Finset Erdos104.OrderDet
noncomputable section
open scoped Classical
variable {K ι : Type} [Field K] {G J H : Finset Idx} {r : Idx → K}
  {N : ℕ}

namespace Plan
variable (A : Plan G J H r N) (M : ι → Idx → K)

def rows (j : J) (i : ι) : K := ∑ u ∈ G, M i u * A.val u j

theorem rows_fee (v : LocalOrder K) (g e : ℝ) (hg : 0 ≤ g) (h : low v H r g)
    (hc : ∀ i, low v G (M i) e) (j : J) (i : ι) :
    v.filter.high (-e+(-(N:ℝ)*g)) (A.rows M j i) :=
  v.filter.sum _ _ fun u hu => v.filter.mul (hc i u hu) ((A.price v g hg h).2 u hu j)

def blend (x y : K) (i : ι) :=
  ∑ u ∈ G, M i u * (plot J (A.val u) x y / A.lead^N)

theorem blend_span (x y k : K) :
    carrier (A.rows M) (fun i => k*A.blend M x y i) := by
  have e : (fun i => k*A.blend M x y i) =
      ∑ j : J, (k * eval2 x y j.val / A.lead^N) • A.rows M j := by
    funext i
    rw [Finset.sum_apply]
    simp only [rows,blend,Pi.smul_apply,smul_eq_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro u _
    rw [plot,←Finset.sum_attach J (fun j => A.val u j * eval2 x y j)]
    simp only [div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [e]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)

theorem blend_near (v : LocalOrder K) (g e : ℝ) (hg : 0 ≤ g) (h : low v H r g)
    (hc : ∀ i, low v G (M i) e) (x y : K) (p t : ℝ) (hp : 0 ≤ p)
    (hx : v.filter.high (-p) x) (hy : v.filter.high (-p) y)
    (ht : v.filter.high t (plot H r x y)) (i : ι) :
    v.filter.high (-e + (t-(N+1:ℝ)*(p+g+(v.ord A.lead:ℝ))))
      (plot G (M i) x y - A.blend M x y i) := by
  rw [plot,blend,←sum_sub_distrib]
  apply v.filter.sum
  intro u hu
  rw [←mul_sub]
  exact v.filter.mul (hc i u hu) (A.approx v g hg h x y p t hp hx hy ht u hu)
end Plan
end
end Erdos104D1
#print axioms Erdos104D1.Plan.blend_near
