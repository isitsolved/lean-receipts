import D2Final104
import C4Totals104
import D6Scalar104

/-! D2 → D6. Uniform *record* probabilities (not label probabilities).
The denominator is the number of actual incidences. Inside means strict.
Weights in Mesh are half the eventual tile lengths. -/
namespace Erdos104C4.Bridge
open Erdos104.OrderDet Erdos104.A1 CapScaleVal101
open Link Local Finset UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4
open UnitCircleNetwork.T4.QE FourEdge
noncomputable section
open scoped Classical

variable {α E X Y Z I : Type} {H : X → Y → Z → Prop} {J : Realization ℂ H}
    {V : Finset α} {A : Finset E} {s : E → Finset α}
    {U : α → ℂ × ℂ} {O : E → ℂ × ℂ} {k h : ℕ} {γ : ℝ}
    {sl : RealSlice ℂ} {n : ℕ}
    (d : Erdos104.Anchor.Frame V A s U O k h γ)
    (l : Seats V A s H) (b : Mesh I (Spot d.K))

def unitSteps : Steps b.L b.w (domain d b) 0 where
  place := b.π
  h := b.h
  shift _ := 0
  pos := b.nonneg
  here _ t := mem_union_right _ (mem_image_of_mem _ t)
  width p _ := b.width p
  loss := by simp
  shiftPos _ _ := le_rfl

def records (U : Finset X) (V : Finset Y) (W : Finset Z) (H : X → Y → Z → Prop) : ℝ :=
  ∑ x ∈ U, ((FourEdge.edges H x V W).card:ℝ)

theorem boundedRecords (T : Table J sl n) (u : Finset X) (v : Finset Y) (w : Finset Z) :
    records u v w H ≤ (n:ℝ)^2 := by
  unfold records
  calc
    _ ≤ ∑ _x∈u, (n:ℝ) := sum_le_sum fun x _ => Nat.cast_le.mpr (capEdges T x v w)
    _ ≤ (n:ℝ)^2 := by
      rw [sum_const,nsmul_eq_mul,pow_two]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (labels_finset T.xs u))
        (Nat.cast_nonneg _)

def nearFour (p : Spot d.K) (t : ℝ) (x : X) (y : Y) (z : Z) :=
  H x y z ∧ (meters d.K p).inside (2*t)
    (Triad.disc (d.p (l.q y)) (d.p (l.r z)) - 4)

def proportion (u : Finset X) (v : Finset Y) (w : Finset Z) (p : Spot d.K) (t : ℝ) :=
  records u v w (nearFour d l p t) / records u v w H

def cutRecord (u : Finset X) (v : Finset Y) (w : Finset Z) (a : ℝ)
    (i : I) (x : X) (y : Y) (z : Z) :=
  nearFour d l (b.π i) (b.h i) x y z ∧ proportion d l u v w (b.π i) (b.h i) < a

theorem cutLabel (u : Finset X) (v : Finset Y) (w : Finset Z) (a : ℝ) :
    Tracked (unitSteps d b) (meters d.K) (data d l) (cutRecord d l b u v w a) := by
  rintro i _ x y z ⟨⟨f,h⟩,_⟩
  refine ⟨f,?_⟩
  change (meters d.K (b.π i)).filter.high (2*b.h i)
    (Triad.disc (d.f 0 (l.q y) 0) (d.f 0 (l.r z) 0)-4)
  rw [d.raw.vert 0 _ (l.vertQ y),d.raw.vert 0 _ (l.vertR z)]
  exact h.imp_right le_of_lt

theorem cutRatio (u : Finset X) (v : Finset Y) (w : Finset Z)
    (pos : 0<records u v w H) (a : ℝ) (i : I) :
    records u v w (cutRecord d l b u v w a i) =
      Erdos104.D6.low a (proportion d l u v w (b.π i) (b.h i)) * records u v w H := by
  by_cases t : proportion d l u v w (b.π i) (b.h i) < a
  · have eq : cutRecord d l b u v w a i = nearFour d l (b.π i) (b.h i) := by
      funext x y z
      simp only [cutRecord,t,and_true]
    rw [eq,Erdos104.D6.low,if_pos t,proportion,div_mul_cancel₀ _ pos.ne']
  rw [Erdos104.D6.low,if_neg t,zero_mul]
  simp [records,FourEdge.edges,cutRecord,t]

theorem cutTiny (u : Finset X) (v : Finset Y) (w : Finset Z) (pos : 0<records u v w H)
    (T : Table J sl n) {a β : ℝ} (hb : 0<β) (ha : a ≤ β) :
    tiny b.L u v w (cutRecord d l b u v w a) β n := by
  intro i _
  change records u v w (cutRecord d l b u v w a i) ≤ _
  rw [cutRatio d l b u v w pos]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (boundedRecords T u v w) hb.le)
  apply mul_le_mul_of_nonneg_right _ pos.le
  unfold Erdos104.D6.low
  split
  · exact le_trans (le_of_lt (by assumption)) ha
  exact hb.le

theorem cutBill (u : Finset X) (v : Finset Y) (w : Finset Z) (pos : 0<records u v w H)
    (a : ℝ) :
    Erdos104.D6.small b.L (fun i => 2*b.w i)
      (fun i => proportion d l u v w (b.π i) (b.h i)) a * records u v w H =
      2*bill b.L b.w u v w (cutRecord d l b u v w a) := by
  rw [bill_star,Erdos104.D6.small,Erdos104.D6.total,sum_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  change _ = 2*(b.w i*records u v w (cutRecord d l b u v w a i))
  rw [cutRatio d l b u v w pos]
  ring

set_option maxHeartbeats 2000000 in
theorem tail (D₀ : Grid.Split sl) (big : Large ℂ) {ε : ℝ} (he : 0<ε) (hγ : 0<γ) :
    ∃ k₀ : ℕ, 2 < k₀ ∧ ∀ k : ℕ, k₀ ≤ k → ∀ h : ℕ, ∃ p t N : ℕ, ∃ β : ℝ, 0<p ∧ 0<β ∧
    ∀ {X Y Z : Type} {H : X → Y → Z → Prop} {J : Realization ℂ H} {n : ℕ},
      N ≤ n → Table J sl n → D2.Off J →
    ∀ {α E : Type} {V : Finset α} {A : Finset E} {s : E → Finset α}
      {U : α → ℂ × ℂ} {O : E → ℂ × ℂ}
      (d : Erdos104.Anchor.Frame V A s U O k h γ) (l : Seats V A s H),
      Ground l d.p d.c d.v J → ∀ {I : Type} (b : Mesh I (Spot d.K))
      (u : Finset X) (v : Finset Y) (w : Finset Z),
      Erdos104D1.Clear v J.q t p n → Erdos104D1.Clear w J.r t p n →
      (∀ x, γ*n ≤ (FourEdge.edges H x v w).card) →
      γ*n^2 ≤ 3*records u v w H →
    ∀ a : ℝ, a ≤ β →
      Erdos104.D6.small b.L (fun i => 2*b.w i)
        (fun i => proportion d l u v w (b.π i) (b.h i)) a ≤ ε*d.S := by
  have cb := base_pos γ
  let e := ε*γ/(6*base γ)
  have ep : 0<e := by unfold e;positivity
  obtain ⟨k₀,h₀,cut⟩ := rare4 D₀ big hγ ep
  refine ⟨k₀,h₀,?_⟩
  intro k kn h
  obtain ⟨p,t,N,β,pp,bp,gain⟩ := cut k kn _ (vel_pos h)
  refine ⟨p,t,N,β,pp,bp,?_⟩
  intro X Y Z H J n hn T o α E V A s U O d l hd I b u v w cq cr deg size a le
  let : CharZero d.K := ⟨by
    intro a c f
    have g := congrArg d.v f
    rw [map_natCast,map_natCast] at g
    exact Nat.cast_injective (R:=ℂ) g⟩
  have pn : 0<(n:ℝ) := Nat.cast_pos.mpr T.pos
  have pos : 0 < records u v w H := by
    linarith only [size,show 0<γ*(n:ℝ)^2 by positivity]
  have pr := Link.complete d.K (domain d b)
  have un : ∀ j∈domain d b, Erdos104C3.constants (meters d.K j) := fun j _ => constant j
  have paid := gain (s:=unitSteps d b) hn T o (aligned d) l hd pr un (ok d) b.pos
    (fees d l b) u v w (cutRecord d l b u v w a) cq cr deg
    (cutTiny d l b u v w pos T bp le) (cutLabel d l b u v w a)
  apply le_of_mul_le_mul_right _ pos
  rw [cutBill d l b u v w pos]
  have bound : 0<ε*d.S := mul_pos he d.pos
  calc
    _ ≤ 2*(e*n^2*budget d) := mul_le_mul_of_nonneg_left paid (by norm_num)
    _ = ε*d.S * (γ*n^2/3) := by
      unfold budget e
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [size]) bound.le

end
end Erdos104C4.Bridge
#print axioms Erdos104C4.Bridge.tail
