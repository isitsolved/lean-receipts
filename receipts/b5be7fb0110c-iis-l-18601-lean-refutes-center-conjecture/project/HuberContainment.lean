import HuberTrapezoidBasic
import Mathlib.Analysis.Convex.Hull

namespace Huber

private theorem slanted_mem {C : Set (ℝ×ℝ)} (hc : Convex ℝ C)
    {a b u v x : ℝ} (hab : a<b) (hx : x∈Set.Icc a b)
    (ha : (a,u)∈C) (hb : (b,v)∈C) : (x,affineBetween a b u v x)∈C := by
  let t := (b-x)/(b-a)
  let s := (x-a)/(b-a)
  have d := sub_pos.mpr hab
  have pt : 0≤t := div_nonneg (sub_nonneg.mpr hx.2) d.le
  have ps : 0≤s := div_nonneg (sub_nonneg.mpr hx.1) d.le
  have ts : t+s=1 := by dsimp [t,s]; field_simp; ring
  have p := hc ha hb pt ps ts
  have eq : t • (a,u) + s • (b,v) = (x,affineBetween a b u v x) := by
    ext <;> simp [t,s,affineBetween,Prod.smul_mk,smul_eq_mul] <;> field_simp <;> ring
  rwa [eq] at p

private theorem vertical_mem {C : Set (ℝ×ℝ)} (hc : Convex ℝ C) {x u v y : ℝ}
    (hu : (x,u)∈C) (hv : (x,v)∈C) (hy : y∈Set.Icc u v) : (x,y)∈C := by
  rcases eq_or_lt_of_le (hy.1.trans hy.2) with e|h
  · have h := hy.1.antisymm (e ▸ hy.2); simpa [h] using hu
  let t := (v-y)/(v-u)
  let s := (y-u)/(v-u)
  have d := sub_pos.mpr h
  have pt : 0≤t := div_nonneg (sub_nonneg.mpr hy.2) d.le
  have ps : 0≤s := div_nonneg (sub_nonneg.mpr hy.1) d.le
  have ts : t+s=1 := by dsimp [t,s]; field_simp; ring
  have p := hc hu hv pt ps ts
  have eq : t • (x,u) + s • (x,v) = (x,y) := by
    ext <;> simp [t,s,Prod.smul_mk,smul_eq_mul] <;> field_simp <;> ring
  rwa [eq] at p

/-- Each point of a closed vertical trapezoid is obtained by interpolating
on the two sloping edges, then along the vertical segment between them. -/
theorem closedTrapezoid_subset_convex {C : Set (ℝ×ℝ)} (hc : Convex ℝ C)
    {a b y₀ y₁ z₀ z₁ : ℝ} (hab : a<b)
    (h₀ : (a,y₀)∈C) (h₁ : (b,y₁)∈C) (h₂ : (a,z₀)∈C) (h₃ : (b,z₁)∈C) :
    closedTrapezoid a b y₀ y₁ z₀ z₁ ⊆ C := by
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  exact vertical_mem hc (slanted_mem hc hab hx h₀ h₁) (slanted_mem hc hab hx h₂ h₃) hy

/-- Four vertices belonging to a point set suffice to contain the trapezoid
in its convex hull. -/
theorem closedTrapezoid_subset_hull {S : Set (ℝ×ℝ)}
    {a b y₀ y₁ z₀ z₁ : ℝ} (hab : a<b)
    (h₀ : (a,y₀)∈S) (h₁ : (b,y₁)∈S) (h₂ : (a,z₀)∈S) (h₃ : (b,z₁)∈S) :
    closedTrapezoid a b y₀ y₁ z₀ z₁ ⊆ convexHull ℝ S :=
  closedTrapezoid_subset_convex (convex_convexHull ℝ S) hab (subset_convexHull ℝ S h₀)
    (subset_convexHull ℝ S h₁) (subset_convexHull ℝ S h₂) (subset_convexHull ℝ S h₃)

#print axioms closedTrapezoid_subset_hull
end Huber
