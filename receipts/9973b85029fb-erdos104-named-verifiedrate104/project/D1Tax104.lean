import D1Anchor104

namespace Erdos104D1
open Erdos104.OrderDet Erdos104C4 Finset
noncomputable section
open scoped Classical
variable {K X Y : Type} [Field K] {P I : Type*} {S : Finset P}
    {v : P → LocalOrder K} {B D E T : ℝ} {L : Finset I} {w : I → ℝ}
    {R R' : I → X → Y → Prop} {U : Finset X} {V : Finset Y} {n r : ℕ}

def missed (L : Finset I) (w : I → ℝ) (U : Finset X) (V : Finset Y)
    (R : I → X → Y → Prop) (good : X → Prop) :=
  ∑ x ∈ U, ∑ y ∈ V, if good x then 0 else fee L w R x y

theorem miss_mono (pos : ∀ i ∈ L, 0 ≤ w i) {good best : X → Prop}
    (ss : ∀ i ∈ L, ∀ x y, R i x y → R' i x y)
    (inc : ∀ x, best x → good x) :
    missed L w U V R good ≤ missed L w U V R' best := by
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  split_ifs with a b b
  · exact le_rfl
  · exact mass_nn pos _
  · exact (a (inc x b)).elim
  exact mass_mono pos fun i hi h => ss _ hi _ _ h

theorem miss_split (pos : ∀ i ∈ L, 0 ≤ w i) (R : I → X → Y → Prop)
    (good best : X → Prop) :
    missed L w U V R best ≤ missed L w U V R good +
    missed L w U V (fun i x y => R i x y ∧ good x) best := by
  simp only [missed,←sum_add_distrib]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  by_cases e : good x
  · simp [e,fee]
  by_cases b : best x
  · simpa [e,b,fee] using (mass_nn pos (fun i => R i x y))
  simp [e,b,fee,mass]

theorem vertical_cost
    (hU : U.card ≤ n) (hp : 0 ≤ B)
    (fee0 : ∀ x ∈ U, ∀ y ∈ V, fee L w R x y ≤ B)
    (A : Y → Prop) (small : r*(V.filter (fun y => ¬A y)).card ≤ n)
    (g : X → Prop) :
    (r:ℝ)*missed L w U V R g ≤ (n:ℝ)^2*B +
      (r:ℝ)*missed L w U (V.filter A) R g := by
  unfold missed
  conv_lhs => arg 2; arg 2; ext x; rw [←sum_filter_add_sum_filter_not V A]
  rw [sum_add_distrib,mul_add,add_comm]
  refine add_le_add_left ?_ _
  let W := V.filter fun y => ¬A y
  have ub (x) (hx : x ∈ U) (y) (hy : y∈W) :
      (if g x then 0 else fee L w R x y) ≤ B := by
    split_ifs
    · exact hp
    exact fee0 x hx y (mem_filter.mp hy).1
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun x hx => sum_le_sum (ub x hx))
    (Nat.cast_nonneg r)).trans ?_
  rw [sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul]
  have low : (r:ℝ)*W.card ≤ n := by exact_mod_cast small
  have x : (U.card:ℝ) ≤ n := by exact_mod_cast hU
  calc
    _ = (U.card:ℝ)*(r*W.card)*B := by ring
    _ ≤ _ := by rw [sq];gcongr

theorem damage_cost (s : Steps L w S T)
    (hV : V.card ≤ n) (sp : FewNeighbors L U V R r n)
    (hr : 0<r) (ep : 0 ≤ E) (cut : 400*E ≤ r*B)
    (tax : Y → P → ℝ) (tx : ∀ y, Pool S E (tax y)) (g : X → Prop) :
    (r:ℝ)*missed L w U V R g ≤ (n:ℝ)^2*B +
      (r:ℝ)*missed L w U V (fun i x y => R i x y ∧ tax y (s.place i) ≤ s.h i / 200) g := by
  let O := fun i y => s.h i/200 < tax y (s.place i)
  let F := fun i x y => R i x y ∧ O i y
  have bad (y) : mass L w (fun i => O i y) ≤ 200*E := by
    rw [←s.split]
    have l (p) (hp : p ∈ S) : s.localMass (fun i => O i y) p ≤ 200*tax y p := by
      refine (mass_mono s.pos ?_).trans (s.width _ hp _ (mul_nonneg (by norm_num) ((tx y).pos p)))
      intro i _ hi
      obtain ⟨eq,o⟩ := hi
      unfold O at o
      rw [eq] at o
      exact ⟨eq,by linarith⟩
    refine (sum_le_sum l).trans ?_
    rw [←mul_sum]
    linarith only [(tx y).cost]
  have small : FewNeighbors L U V F r n := sp.weak le_rfl (fun _ _ _ _ h => h.1)
  have b := bill_damage_left s.pos hV small.rev (O:=O) (fun _ _ _ _ h => h.2)
    (by positivity : 0 ≤ 200*E) bad
  rw [←total_swap] at b
  have factor : (r:ℝ)*total L w U V F ≤ (n:ℝ)^2*B := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < r by exact_mod_cast hr)
    rw [←mul_assoc,←sq]
    linarith only [b,mul_le_mul_of_nonneg_left (show 200*E ≤ (r:ℝ)*B by linarith) (sq_nonneg (n:ℝ))]
  refine le_trans ?_ (add_le_add_left factor _)
  rw [←mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  simp only [missed,total,←sum_add_distrib]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  by_cases e : g x
  · simpa [e,fee] using (mass_nn s.pos (fun i => F i x y))
  simp only [e,if_false,fee,mass,←sum_add_distrib,F,O]
  refine sum_le_sum fun i hi => ?_
  by_cases l : s.h i / 200 < tax y (s.place i)
  · simp [l,l.not_ge]
  simp [l,le_of_not_gt l]

end
end Erdos104D1
#print axioms Erdos104D1.damage_cost
