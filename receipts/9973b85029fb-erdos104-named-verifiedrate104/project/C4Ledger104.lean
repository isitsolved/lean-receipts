import C4Meter104
import C4Raw104

/-! A single finite place ledger covers all active formal data at their
actual (unrescaled) A1 heights. The ledger may subsequently be enlarged. -/
namespace Erdos104C4.Link
open Erdos104.OrderDet Erdos104.A2 Erdos104.A1 CapScaleVal101 Local
open Finset
noncomputable section
open scoped Classical
variable {K X Y Z α E : Type} [Field K] [Algebra RF K] [FiniteDimensional RF K]
    {H : X → Y → Z → Prop} {k : ℕ} {V : Finset α} {A : Finset E}
    {s : E → Finset α} {w : K ≃+* K} {P : α → K × K} {C : E → K × K}
    {f : Duo α K} {g : Duo E K} {S : Finset (Spot K)} {D B : ℝ}

def pairCost (p : K × K) := receipt p.1 ∪ receipt p.2

theorem own {u : K × K} (cover : pairCost u ⊆ S)
    (cost : (height u.1:ℝ) + (height u.2:ℝ) ≤ D) :
    cap S (meters K) D u := by
  obtain ⟨x,y⟩ := u
  exact (paid (x:=x) ((subset_union_left).trans cover) le_rfl).cap
    (paid (x:=y) ((subset_union_right).trans cover) le_rfl) cost

def ledger (V : Finset α) (A : Finset E) (P : α → K × K) (C : E → K × K)
    (f : Duo α K) (w : K ≃+* K) (k : ℕ) : Finset (Spot K) :=
  V.biUnion (fun i => pairCost (P i) ∪
      univ.biUnion (fun j => (range k).biUnion (fun m => pairCost ((tube w f i).t j m)))) ∪
    A.biUnion (fun e => pairCost (C e))

theorem unit_fee {a b x y : ℕ} (ha : 0 < a) (p : a*x ≤ b) (q : a*y ≤ b)
    (lim : 2*b ≤ (a:ℝ)*B) : (x:ℝ)+(y:ℝ) ≤ B := by
  apply le_of_mul_le_mul_left _ (show 0 < (a:ℝ) by exact_mod_cast ha)
  have h : (a:ℝ) * x ≤ (b:ℝ) := by exact_mod_cast p
  have r : (a:ℝ) * y ≤ (b:ℝ) := by exact_mod_cast q
  linarith only [h,r,lim]

theorem rates {a b : ℕ} (d : Frame V A s P C f g k w) (l : Seats V A s H)
    (stable : ∀ x, height (w x) = height x)
    (pp : ∀ i ∈ V, (height (P i).1:ℝ) + (height (P i).2:ℝ) ≤ D)
    (cc : ∀ e ∈ A, (height (C e).1:ℝ) + (height (C e).2:ℝ) ≤ D)
    (t : Rate V f k a b) (ha : 0 < a) (lim : 2*b ≤ (a:ℝ)*B)
    (inside : ledger V A P C f w k ⊆ S) :
    Rates (linked d l) S (meters K) D B := by
  have ip {i} (hi : i ∈ V) : cap S (meters K) D (tube w f i).pos := by
    change cap S _ D (f 0 i 0)
    rw [d.raw.vert 0 i hi]
    apply own _ (pp i hi)
    intro p hp
    exact inside (mem_union_left _ (mem_biUnion.mpr ⟨i,hi,mem_union_left _ hp⟩))
  have ic {e} (he : e ∈ A) : cap S (meters K) D (tube w g e).pos := by
    change cap S _ D (g 0 e 0)
    rw [d.raw.edge 0 e he]
    apply own _ (cc e he)
    intro p hp
    exact inside (mem_union_right _ (mem_biUnion.mpr ⟨e,he,hp⟩))
  have it {i} (hi : i ∈ V) : CostCap k S (meters K) B (tube w f i) := by
    intro j m hm
    apply own
    · intro p hp
      exact inside (mem_union_left _ (mem_biUnion.mpr ⟨i,hi,mem_union_right _
        (mem_biUnion.mpr ⟨j,mem_univ _,mem_biUnion.mpr ⟨m,mem_range.mpr hm,hp⟩⟩)⟩))
    rw [tube_eq d.inv (fun u => d.raw.vert u i hi) (d.realP i hi)]
    obtain ⟨u,h⟩ := t (side j) i hi m hm
    have r := unit_fee ha u h lim
    rw [stream]
    split
    · exact r
    simp only [reflect,stable]
    rwa [add_comm]
  exact ⟨fun x => ip (l.vertP x),fun y => ip (l.vertQ y),fun z => ip (l.vertR z),
    fun x y z h => ic (l.edge x y z h),fun x => it (l.vertP x),
    fun y => it (l.vertQ y),fun z => it (l.vertR z)⟩
end
end Erdos104C4.Link
#print axioms Erdos104C4.Link.rates
