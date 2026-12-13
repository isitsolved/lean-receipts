import D1Tax104

namespace Erdos104D1
open Erdos104.OrderDet Erdos104C4 Finset
noncomputable section
open scoped Classical
variable {K X Y : Type} [Field K] {P I : Type*} {S : Finset P}
    {v : P → LocalOrder K} {B D E T H : ℝ} {L : Finset I} {w : I → ℝ}
    {J : Finset Idx} {b d e N : ℕ} {a : Y → Jet K} {c : Label b b → K}
    {R : I → X → Y → Prop} {u : X → Jet K}
    {U : Finset X} {V : Finset Y} {n r : ℕ}

theorem peel (pr : productBound S v) (s : Steps L w S T)
    (ord4 : ∀ p∈S, (v p).ord 4=0)
    (de : e ≤ d) (nz : 0<e) (ep : 0 ≤ E) (amount : scale b d N * B ≤ E)
    (hr : 0<r) (hn : 0<n) (hp : 0<H) (cut : 400*E ≤ r*H)
    (hU : U.card ≤ n) (hV : V.card ≤ n)
    (sp : FewNeighbors L U V R r n) (cost : ∀ x ∈ U, ∀ y ∈ V, fee L w R x y ≤ H)
    (live : Y → Prop) (small : r*(V.filter (fun y => ¬live y)).card ≤ n)
    (f : ∀ y, live y → Nonempty (Bank S v E (a y) c d e N J))
    (size : 2*(r^2 * J.card) ≤ Fintype.card (Label d e))
    (paid : ∀ x, Paid S v B (u x))
    (good : ∀ i ∈ L, ∀ x y, R i x y →
      near (v (s.place i)) (s.h i / 100) (u x) (a y) ∧ law c (u x) = 0) :
    ∃ z : Label d e → K, z ≠ 0 ∧ Priced S v (Fintype.card (Label d e)*E) z ∧
      (r:ℝ)*missed L w U V R (fun x => law z (u x)=0) ≤ 5*(n:ℝ)^2*H := by
  let W := V.filter live
  let K₀ (y) (hy : live y) := Classical.choice (f y hy)
  let tax (y) := if hy : live y then (K₀ y hy).tax else fun _ => (0:ℝ)
  have tx (y) : Pool S E (tax y) := by
    unfold tax
    split_ifs with e
    · exact (K₀ y e).cheap
    exact (Pool.none S).weaken ep
  let G := fun i x y => R i x y ∧ tax y (s.place i) ≤ s.h i / 200
  have sub : W ⊆ V := filter_subset _ _
  have hW := (card_le_card sub).trans hV
  have weak (F : I → X → Y → Prop) (small : FewNeighbors L U V F r n) :
      FewNeighbors L U W F r n :=
    ⟨fun x hx i hi => (Nat.mul_le_mul_left _ (card_le_card
      (filter_subset_filter _ sub))).trans (small.1 x hx i hi),
      fun y hy => small.2 y (sub hy)⟩
  obtain ⟨A,hA,bA,aA⟩ := charge_side s.pos U W G hp hr hn hU hW
    (fun x hx y hy => (mass_mono s.pos (P:=fun i => G i x y) (Q:=fun i => R i x y)
      (fun _ _ h => h.1)).trans (cost x hx y (sub hy)))
    (weak _ (sp.weak le_rfl (fun _ _ _ _ h => h.1))).1
  have act (y) (hy:y∈A) : live y := (mem_filter.mp (hA hy)).2
  have test : ∀ i ∈ L, ∀ x y, ∀ hy:y∈A, G i x y →
      near (v (s.place i)) (s.h i / 100) (u x) (a y) ∧
      law c (u x) = 0 ∧ (K₀ y (act y hy)).tax (s.place i) ≤ s.h i / 200 := by
    intro i hi x y hy h
    exact ⟨(good i hi x y h.1).1,(good i hi x y h.1).2,
      by simpa only [tax,dif_pos (act y hy)] using h.2⟩
  obtain ⟨z,hz,pz,h⟩ := heavy pr s ord4 de nz ep amount A
    (fun y hy => K₀ y (act y hy)) ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ bA)).trans size)
    paid test
  let g x := law z (u x)=0
  refine ⟨z,hz,pz,?_⟩
  have fi : (r:ℝ)*missed L w U W G g ≤ 3*(n:ℝ)^2*H := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg r)) aA
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    split_ifs with j k l
    · exact mass_nn s.pos _
    · exact le_rfl
    · exact le_rfl
    exact (j (h x (cut.trans_lt (lt_of_not_ge l)))).elim
  refine (vertical_cost hU hp.le cost live small g).trans ?_
  have cl := damage_cost s hW (weak _ sp) hr ep cut tax tx g
  change (r:ℝ)*missed L w U W R g ≤ (n:ℝ)^2*H + r*missed L w U W G g at cl
  change (n:ℝ)^2*H + r*missed L w U W R g ≤ _
  linarith only [cl,fi]

end
end Erdos104D1
#print axioms Erdos104D1.peel
