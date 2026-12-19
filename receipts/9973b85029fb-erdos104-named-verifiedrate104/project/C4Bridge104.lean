import Anchor104
import C4Face104
import C4Ledger104

/-! Attach the actual Anchor.Frame to the same four untwisted raw directions
used in the C3/C4 price and the D1 near-diameter estimate. -/
namespace Erdos104C4.Bridge
open Erdos104.OrderDet Erdos104.A1 Erdos104.A2 CapScaleVal101 CapAD101 CapVal101
open Link Local Finset UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4
noncomputable section
open scoped Classical
variable {α E X Y Z : Type} {H : X → Y → Z → Prop} {J : Realization ℂ H}
    {V : Finset α} {A : Finset E} {s : E → Finset α}
    {U : α → ℂ × ℂ} {O : E → ℂ × ℂ} {k h : ℕ} {γ : ℝ}
    {sl : RealSlice ℂ}

variable (d : Erdos104.Anchor.Frame V A s U O k h γ)

theorem aligned : Link.Frame V A s d.p d.c d.f d.g k d.τ := by
  refine ⟨d.raw,d.flip,?_,?_⟩
  · intro i hi
    apply d.v.injective
    rw [d.conj]
    exact d.match_.rv i hi
  intro i hi
  apply d.v.injective
  rw [d.conj]
  exact d.match_.re i hi

def receipts : Finset (Spot d.K) := ledger V A d.p d.c d.f d.τ k

variable (l : Seats V A s H)

def data := linked (aligned d) l

theorem priced {S : Finset (Spot d.K)} (large : receipts d ⊆ S) :
    Rates (data d l) S (meters d.K) (d.B:ℝ) ((2*h+1:ℝ)*d.B) := by
  refine Link.rates (aligned d) l d.fees ?_ ?_ d.low (by decide) ?_ large
  · intro i hi
    exact_mod_cast d.vp i hi
  · intro e he
    exact_mod_cast d.vc e he
  push_cast
  linarith only [Nat.cast_nonneg (α:=ℝ) d.B]

section
variable {K : Type} [Field K] [Algebra RF K] [FiniteDimensional RF K]

theorem constant (p : Spot K) : Erdos104C3.constants (meters K p) := by
  let : Algebra ℂ K := Algebra.compHom K (algebraMap ℂ RF)
  have : IsScalarTower ℂ RF K := IsScalarTower.of_algebraMap_eq' rfl
  intro m n mn
  have e : algebraMap ℂ K ((m:ℂ)-n) = (m:K)-n := by simp
  have ne : algebraMap ℂ K ((m:ℂ)-n) ≠ 0 :=
    (map_ne_zero _).mpr (sub_ne_zero.mpr (by exact_mod_cast mn))
  rw [←e]
  exact ⟨ne,zero_height_orders (ffDiv K) ne (constant_zero K _) p⟩

theorem imaginary (v : K →+* ℂ) :
    ∃ u : K, v u ≠ 0 ∧ Star.star (v u) = -v u ∧
      ∀ p, (meters K p).filter.high 0 u := by
  let : Algebra ℂ K := Algebra.compHom K (algebraMap ℂ RF)
  have : IsScalarTower ℂ RF K := IsScalarTower.of_algebraMap_eq' rfl
  let u := algebraMap ℂ K Complex.I
  have a : v u ^ 2 = Complex.I ^ 2 := by
    rw [←map_pow,show u=algebraMap ℂ K Complex.I from rfl,←map_pow,Complex.I_sq]
    simp
  refine ⟨u,(map_ne_zero _).mpr ((map_ne_zero _).mpr Complex.I_ne_zero),?_,
    positive_unit Complex.I⟩
  have h : Star.star Complex.I = -Complex.I := Complex.conj_I
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp a with e | e
  · rw [e,h]
  rw [e,star_neg,h]

end

def specialization (a : ∀ z, sl.star z = Star.star z)
    (b : Ground l d.p d.c d.v J) (hk : 1<k) :
    Local.Physical sl (ambient d.v) (data d l) J (meters d.K) := by
  let u := Classical.choose (imaginary d.v)
  have proof := Classical.choose_spec (imaginary d.v)
  exact Link.physical (aligned d) b hk (fun z => (d.conj z).trans (a _).symm)
    u proof.1 ((a _).trans proof.2.1) proof.2.2

theorem home (b : Ground l d.p d.c d.v J) :
    Local.Base (ambient d.v) (data d l) J := ground (aligned d) b

end
end Erdos104C4.Bridge
#print axioms Erdos104C4.Bridge.constant
#print axioms Erdos104C4.Bridge.priced
#print axioms Erdos104C4.Bridge.specialization
