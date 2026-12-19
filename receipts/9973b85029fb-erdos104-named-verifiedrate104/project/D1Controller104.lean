import D1Double104

namespace Erdos104D1
open Erdos104.OrderDet Erdos104C4 Finset UnitCircleNetwork UnitCircleNetwork.Chords
open UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE UnitCircleNetwork.T4.QE.Packets
noncomputable section
open scoped Classical
variable {K F X Y Z : Type} [Field K] [Field F] {P I : Type*} {S : Finset P}
    {v : P → LocalOrder K} {B T : ℝ} {L : Finset I} {w : I → ℝ}
    {R : I → Y → Z → Prop} {U : Finset Y} {V : Finset Z} {n m : ℕ}
    {H : X → Y → Z → Prop} {J : Realization F H} {sl : RealSlice F}

theorem keep (pos : ∀ i ∈ L, 0 ≤ w i)
    (f : Y → Prop) (g : Z → Prop)
    (small : AtMost (fun z : Y×Z => f z.1 ∧ g z.2 ∧ ∃ i∈L, R i z.1 z.2) m)
    (unit : 0≤B) (price : ∀ y z, fee L w R y z ≤ B) :
    total L w U V R ≤ missed L w U V R f +
      missed L w V U (Erdos104C4.flip R) g + m*B := by
  let A (z : Y × Z) := f z.1 ∧ g z.2 ∧ ∃ i∈L, R i z.1 z.2
  have size : ((U ×ˢ V).filter A).card ≤ m :=
    atMost_finset small _ (fun z h => (mem_filter.mp h).2)
  have val : (∑ y∈U, ∑ z∈V, if A (y,z) then B else 0) ≤ m*B := by
    rw [←sum_product U V (fun z => if A z then B else 0),←sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) unit
  refine le_trans ?_ (add_le_add_right val _)
  unfold missed Erdos104C4.total
  conv_rhs => arg 1; arg 2; rw [sum_comm]
  simp only [←sum_add_distrib]
  refine sum_le_sum fun y _ => sum_le_sum fun z _ => ?_
  rw [show fee L w (Erdos104C4.flip R) z y = fee L w R y z from rfl]
  have cost : 0 ≤ fee L w R y z := mass_nn pos _
  by_cases e : ∃ i∈L, R i y z
  · by_cases x : f y <;> by_cases q : g z
    · simpa [A,x,q,e] using price y z
    · simp [A,x,q]
    · simp [A,x,q]
    · simp [A,x,q,cost]
  have b : fee L w R y z = 0 := sum_eq_zero fun i hi =>
    if_neg fun h => e ⟨i,hi,h⟩
  simp [A,e,b]

theorem controller [CharZero F] (D : Grid.Split sl) (big : Large F)
    {ε : ℝ} (hε : 0<ε) :
    ∃ p d N : ℕ, 0<p ∧
    ∀ {X Y Z : Type} {H : X → Y → Z → Prop} {J : Realization F H} {n : ℕ},
      N ≤ n → Table J sl n →
    ∀ {K : Type} [Field K] [CharZero K] [Infinite K] {P I : Type*}
      {S : Finset P} {v : P → LocalOrder K} {L : Finset I} {w : I → ℝ} {T B : ℝ}
      {s : Steps L w S T} (ev : K →+* F) (U : Finset Y) (V : Finset Z)
      (R : I → Y → Z → Prop) (l : Y → Velocity.Jet K) (r : Z → Velocity.Jet K)
      (a : X → Velocity.Jet F) (c : X → Y → Z → Velocity.Jet F),
    active L H R → Clear U J.q d p n → Clear V J.r d p n →
    Pair s v U V l r R B p n →
    ComplexSpeeds J a (view ev ∘ l) (view ev ∘ r) c →
    total L w U V R ≤ ε*n^2*B := by
  obtain ⟨e⟩ := precision (show 0<ε/16 by positivity)
  obtain ⟨t,M,tp,law⟩ := Velocity.scalarBound D big (2*e.d)
  obtain ⟨N,N₀⟩ := powerSmall tp M (show 0<ε/800 by positivity)
  refine ⟨e.p,2*e.d,N,e.pos,?_⟩
  intro X Y Z H J n hN tab K _ _ _ P I S v L w T B s ev U V R l r a c act cu cv h speed
  have cx : Clear U (fun x => (view ev (l x)).x) (2*e.d) e.p n := by
    rw [show (fun x => (view ev (l x)).x) = J.q from funext speed.second]
    exact cu
  have cy : Clear V (fun x => (view ev (r x)).x) (2*e.d) e.p n := by
    rw [show (fun x => (view ev (r x)).x) = J.r from funext speed.third]
    exact cv
  obtain ⟨P₀,small₀⟩ := Pair.four (ev:=ev) e h cx cy
  obtain ⟨P₁,small₁⟩ := Pair.four (ev:=ev) e h.reverse cy cx
  let left y := Velocity.lawful P₀ (view ev (l y))
  let right z := Velocity.lawful P₁ (view ev (r z))
  let ok (u : Y×Z) := left u.1 ∧ right u.2 ∧ ∃ i∈L, R i u.1 u.2
  let G x y z := H x y z ∧ ok (y,z)
  have sub : ∀ x y z, G x y z → H x y z := fun _ _ _ u => u.1
  have charges : Cost G n t M := by
    refine law P₀ P₁ a (view ev ∘ l) (view ev ∘ r) c (tab.sub sub)
      speed.first speed.second speed.third (fun x y z u => speed.center x y z u.1) ?_
    intro x y z u
    obtain ⟨i,j,k,m⟩ := speed.localData x y z u.1
    exact ⟨i,j,k,m,u.2.1,u.2.2.1⟩
  obtain ⟨m,cert,b⟩ := charges
  have small : AtMost ok m := by
    refine low_card (H:=H) ?_ cert
    rintro ⟨y,z⟩ ⟨_,_,i,hi,q⟩
    exact act i hi y z q
  have mb : (m:ℝ) ≤ ε/800*n^2 := by
    simpa only [Nat.cast_pow] using N₀ tab.pos hN b
  have pos := h.left.cost
  refine (keep s.pos left right small (by positivity : 0≤400*B) h.left.pair).trans ?_
  exact (add_le_add (add_le_add small₀ small₁)
    (mul_le_mul_of_nonneg_right mb (by positivity : 0≤400*B))).trans_eq (by ring)

end
end Erdos104D1
#print axioms Erdos104D1.controller
