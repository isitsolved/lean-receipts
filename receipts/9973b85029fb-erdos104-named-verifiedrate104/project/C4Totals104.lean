import C4Bridge104
import D1Active104

/-! A common finite grid interface for the sparse positive layers and D1.
Choose k before the coefficient extension and the jet price. Width is
cumulative per place: for midpoint samples take half of each tile length. -/
namespace Erdos104C4.Bridge
open Erdos104.OrderDet Erdos104.A1 CapScaleVal101
open Link Local Finset UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4
open UnitCircleNetwork.T4.QE
noncomputable section
open scoped Classical

structure Mesh (I P : Type) where
  L : Finset I
  w : I → ℝ
  π : I → P
  h : I → ℝ
  nonneg : ∀ i∈L, 0 ≤ w i
  pos : ∀ i∈L, 0 < h i
  width : ∀ p r, 0 ≤ r → mass L w (fun i => π i = p ∧ h i ≤ r) ≤ r

def base (γ : ℝ) := 1 + |200 * Erdos104.A0.factor γ|
def vel (h : ℕ) : ℝ := 2*h+1
theorem base_pos (γ : ℝ) : 0 < base γ := by unfold base; positivity
theorem vel_pos (h : ℕ) : 0 < vel h := by unfold vel; positivity

variable {α E X Y Z I : Type} {H : X → Y → Z → Prop} {J : Realization ℂ H}
    {V : Finset α} {A : Finset E} {s : E → Finset α}
    {U : α → ℂ × ℂ} {O : E → ℂ × ℂ} {k h : ℕ} {γ : ℝ}
    {sl : RealSlice ℂ} {n : ℕ}
    (d : Erdos104.Anchor.Frame V A s U O k h γ)
    (l : Seats V A s H) (b : Mesh I (Spot d.K))

def domain := receipts d ∪ b.L.image b.π
def budget := base γ * d.S
def sign (a : Spot d.K → ℝ) := Gauge.mk (meters d.K) b.π a b.h

theorem one : d.S ≤ budget d := by
  exact le_mul_of_one_le_left d.pos.le (le_add_of_nonneg_right (abs_nonneg _))

theorem ok : 0 < budget d := mul_pos (base_pos γ) d.pos

theorem charge : (d.B : ℝ) ≤ budget d := by
  refine d.bound.trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)) d.pos.le

theorem fees : Rates (data d l) (domain d b) (meters d.K) (budget d) (vel h*budget d) := by
  have r := priced d l (show receipts d ⊆ domain d b from subset_union_left)
  have p := charge d
  have q := mul_le_mul_of_nonneg_left p (vel_pos h).le
  exact ⟨fun x => cap.weaken (r.first x) p,fun y => cap.weaken (r.second y) p,
    fun z => cap.weaken (r.third z) p,fun x y z u => cap.weaken (r.center x y z u) p,
    fun x j i t => cap.weaken (r.left x j i t) q,
    fun y j i t => cap.weaken (r.mid y j i t) q,
    fun z j i t => cap.weaken (r.right z j i t) q⟩

def centerShift (j : Spot d.K) : ℝ := if j ∈ d.Z then (d.m j:ℝ) else 0

theorem centerShift_fee (T : Finset (Spot d.K)) :
    ∑ j∈T, |centerShift d j| ≤ d.S := by
  simp only [centerShift,apply_ite abs,abs_zero,←sum_filter]
  exact (sum_le_sum_of_subset_of_nonneg (show T.filter (· ∈ d.Z) ⊆ d.Z from
    fun _ h => (mem_filter.mp h).2) (fun _ _ _ => abs_nonneg _)).trans d.shift

def steps (a : Spot d.K → ℝ) (pay : ∑ j∈domain d b, |a j| ≤ d.S) :
    Steps b.L b.w (domain d b) (Local.factor k (vel h) * (2000*budget d)) where
  place := b.π
  h := b.h
  shift j := |a j|
  pos := b.nonneg
  here i e := mem_union_right _ (mem_image_of_mem _ e)
  width j _ := b.width j
  loss := by
    refine (pay.trans (one d)).trans ?_
    have r := ok d
    have p : 1 ≤ Local.factor k (vel h) := by
      have := vel_pos h
      unfold Local.factor
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
    exact (show budget d ≤ 2000*budget d by linarith only [r]).trans
      (le_mul_of_one_le_left (by positivity) p)
  shiftPos j _ := abs_nonneg _

def Negligible (J : Realization ℂ H) (n d₀ p t : ℕ) (ε : ℝ) :=
  (∀ (a : Spot d.K → ℝ), (∑ j∈domain d b, |a j| ≤ d.S) →
    ∀ (U₀ : Finset X) (V₀ : Finset Y) (W₀ : Finset Z) (axis : Bool),
    bill b.L b.w U₀ V₀ W₀ (marked (sign d b a) axis d₀ n (data d l) U₀ V₀ W₀) ≤
      ε*n^2*d.S) ∧
  ∀ (V₀ : Finset Y) (W₀ : Finset Z) (R : I → Y → Z → Prop),
    active b.L H R → Erdos104D1.Clear V₀ J.q t p n → Erdos104D1.Clear W₀ J.r t p n →
    FewNeighbors b.L V₀ W₀ R p n →
    (∀ i∈b.L, ∀ y z, R i y z → Erdos104D1.incident (meters d.K (b.π i))
      (b.h i) ((data d l).q y) ((data d l).r z)) →
    total b.L b.w V₀ W₀ R ≤ ε*n^2*d.S

set_option maxHeartbeats 2000000 in
theorem choose (D : Grid.Split sl) (big : Large ℂ)
    (conj : ∀ z, sl.star z = Star.star z) (γ : ℝ) {ε : ℝ} (hε : 0<ε) :
    ∃ k₀ : ℕ, 2 < k₀ ∧ ∀ k : ℕ, k₀ ≤ k → ∀ h : ℕ, ∃ d₀ p t N : ℕ, 0 < d₀ ∧ 0 < p ∧
    ∀ {X Y Z : Type} {H : X → Y → Z → Prop} {J : Realization ℂ H} {n : ℕ},
      N ≤ n → Table J sl n → D2.Off J →
    ∀ {α E : Type} {V : Finset α} {A : Finset E} {s : E → Finset α}
      {U : α → ℂ × ℂ} {O : E → ℂ × ℂ}
      (d : Erdos104.Anchor.Frame V A s U O k h γ) (l : Seats V A s H),
      Ground l d.p d.c d.v J → ∀ {I : Type} (b : Mesh I (Spot d.K)),
      Negligible d l b J n d₀ p t ε := by
  have cb := base_pos γ
  obtain ⟨k₀,h₀,cut⟩ := sparse_classes D big (div_pos hε cb)
  refine ⟨k₀,h₀,?_⟩
  intro k kn h
  have hk : 1<k := by omega
  have cv := vel_pos h
  obtain ⟨d₀,N₁,pd,g⟩ := cut k kn (vel h) cv
  obtain ⟨p,t,N₂,pp,f⟩ := Erdos104D1.diameter D big (show 0<ε/((1+vel h)*base γ) by positivity)
  refine ⟨d₀,p,t,max N₁ N₂,pd,pp,?_⟩
  intro X Y Z H J n hn T off α E V A s U O d l hd I b
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hn
  have pr := Link.complete d.K (domain d b)
  have un : ∀ j∈domain d b, Erdos104C3.constants (meters d.K j) := fun j _ => constant j
  have fee := fees d l b
  have price := ok d
  constructor
  · intro a pay U₀ V₀ W₀ axis
    refine (g (s:=steps d b a pay) h₁ T T off price pr un a (fun _ _ => le_rfl)
      (pay.trans (one d)) b.pos (data d l) fee (home d l hd)
      (specialization d l conj hd hk) U₀ V₀ W₀ axis).trans_eq ?_
    unfold budget
    rw [show ε / base γ * n ^ 2 * (base γ * d.S) =
      ε / base γ * base γ * n ^ 2 * d.S by ring,div_mul_cancel₀ ε cb.ne']
  intro V₀ W₀ R act cy cz few near
  let : CharZero d.K := ⟨by
    intro a c e
    have h := congrArg d.v e
    rw [map_natCast,map_natCast] at h
    exact Nat.cast_injective (R:=ℂ) h⟩
  let u := steps d b (centerShift d) (centerShift_fee d _)
  refine (f (s:=u) (B:=budget d) (C:=vel h*budget d) h₂ T off (aligned d) l hd pr un hk (by positivity) b.pos fee
    V₀ W₀ R act cy cz few near).trans_eq ?_
  unfold budget
  have q : 0 < 1 + vel h := by positivity
  let z := (1+vel h)*base γ
  have hz : 0 < z := mul_pos q cb
  calc
    _ = ε / z * z * (n:ℝ)^2 * d.S := by unfold z;ring
    _ = _ := by rw [div_mul_cancel₀ ε hz.ne']

end
end Erdos104C4.Bridge
#print axioms Erdos104C4.Bridge.choose
