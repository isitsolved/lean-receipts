import A2Lift104
import C4Gate104

/-! The exact (redundant) valuation family of A1.  No change of scale and
no choice of one place in a conjugate orbit is made. -/
namespace Erdos104C4.Link
open Erdos104.OrderDet Erdos104.A1 CapVal101 CapScaleVal101 CapAD101
open Finset
noncomputable section
open scoped Classical
variable {K I : Type} [Field K]

def orderOf (v : Place K) : LocalOrder K where
  ord := v.ord
  mul := v.prod _ _
  add := by
    intro x y _ _ ne
    have hx : At v x (min (v.ord x) (v.ord y)) := .inr (min_le_left _ _)
    have hy : At v y (min (v.ord x) (v.ord y)) := .inr (min_le_right _ _)
    exact Or.resolve_left (hx.add hy) ne

theorem valid_formula {p : I → Place K} (pr : Divisors p) (S : Finset I) :
    productBound S (fun i => orderOf (p i)) := by
  intro x nx outside
  have h : zsum S.toList (fun i => (p i).ord x) ≤ 0 := by
    rw [←pr.principal x nx]
    apply zcompare S.nodup_toList (pr.nd x) (fun i _ => pr.off x nx i)
    intro i _ hi
    have hn : i ∉ S := by simpa only [mem_toList] using hi
    have a : (0:ℝ) ≤ (p i).ord x := Or.resolve_left (outside i hn) nx
    exact_mod_cast a
  unfold zsum at h
  rw [←List.sum_toFinset _ (Finset.nodup_toList _),toList_toFinset] at h
  change ∑ i ∈ S, ((p i).ord x : ℝ) ≤ 0
  exact_mod_cast h

theorem valid_price {p : I → Place K} (pr : Divisors p) {x : K} {S : Finset I}
    (inside : ∀ i ∈ pr.supp x, i ∈ S) {D : ℝ} (bound : (sizeH pr x:ℝ) ≤ D) :
    Toll S (fun i => orderOf (p i)) D x := by
  have cost : ∑ i ∈ S, debt (p i) x ≤ sizeH pr x := by
    have h := debt_le pr (Finset.nodup_toList S) x
    unfold CapAD101.mass at h
    rwa [←List.sum_toFinset _ (Finset.nodup_toList _),toList_toFinset] at h
  refine ⟨?_,fun i => -(debt (p i) x:ℝ),?_,?_⟩
  · intro i hi
    by_cases e : x=0
    · exact .inl e
    have h := pr.off x e i (fun h => hi (inside i h))
    exact .inr (by change 0 ≤ ((p i).ord x:ℝ); simp [h])
  · rw [sum_neg_distrib,neg_le_neg_iff]
    exact le_trans (by exact_mod_cast cost) bound
  intro i _
  refine ⟨neg_nonpos.mpr (Nat.cast_nonneg _),?_⟩
  rcases debt_at (p i) x with e | h
  · exact .inl e
  exact .inr (by change -(debt (p i) x:ℝ) ≤ ((p i).ord x:ℝ);exact_mod_cast h)

section
variable (K : Type) [Field K] [Algebra RF K] [FiniteDimensional RF K]
abbrev meters (p : Spot K) : LocalOrder K := orderOf (ordAt p)
theorem complete (S : Finset (Spot K)) : productBound S (meters K) :=
  valid_formula (ffDiv K) S
end

variable [Algebra RF K] [FiniteDimensional RF K]
def receipt (x : K) : Finset (Spot K) := ((ffDiv K).supp x).toFinset

theorem paid {S : Finset (Spot K)} {x : K} {D : ℝ}
    (cover : receipt x ⊆ S) (cost : (Erdos104.A1.height x:ℝ) ≤ D) :
    Toll S (meters K) D x :=
  valid_price (ffDiv K) (fun _ a => cover (List.mem_toFinset.mpr a)) cost

theorem positive_unit [Algebra ℂ K] [IsScalarTower ℂ RF K]
    (c : ℂ) (p : Spot K) : (meters K p).filter.high 0 (algebraMap ℂ K c) := by
  by_cases z : algebraMap ℂ K c = 0
  · exact .inl z
  have h := zero_height_orders (ffDiv K) z (constant_zero K c) p
  exact .inr (by change 0 ≤ ((ordAt p).ord _ : ℝ); rw [h]; simp)

end
end Erdos104C4.Link
#print axioms Erdos104C4.Link.complete
#print axioms Erdos104C4.Link.paid
