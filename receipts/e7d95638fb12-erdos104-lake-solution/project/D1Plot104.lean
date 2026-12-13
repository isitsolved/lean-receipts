import D1Plan104

/-! Polynomial restrictions for D1. Explicit rectangular coefficient budgets
are shared across all local fields. -/
namespace Erdos104D1
open Finset Erdos104.OrderDet
noncomputable section
variable {K P : Type*} [Field K] {v : P → LocalOrder K}

def Plot (v : P → LocalOrder K) (b : ℕ) (g : P → ℝ) (f : K → K → K) :=
  ∃ a : Idx → K, (∀ z, low (v z) (box b) a (g z)) ∧ ∀ x y, plot (box b) a x y = f x y

namespace Plot
variable {b d : ℕ} {g h : P → ℝ} {f l : K → K → K}

theorem mono (a : Plot v b g f) (bd : b ≤ d) (gh : ∀ z, g z ≤ h z) :
    Plot v d h f := by
  obtain ⟨a,w,e⟩ := a
  refine ⟨fun j => if j ∈ box b then a j else 0,?_,?_⟩
  · intro z i _
    dsimp only
    split
    · exact (v z).filter.down (neg_le_neg (gh z)) (w z i ‹_›)
    exact (v z).filter.zero _
  · intro x y
    rw [←e]
    have sub : box b ⊆ box d := by
      intro m hm
      rw [boxed] at hm ⊢
      exact ⟨hm.1.trans bd,hm.2.trans bd⟩
    rw [plot,plot,←sum_subset sub (by intro i _ ni; simp [ni])]
    exact sum_congr rfl fun i hi => by simp [hi]

theorem single (j : Idx) (hj : j ∈ box b) (c : K) (hc : ∀ z, (v z).filter.high (-(g z)) c) :
    Plot v b g (fun x y => c * eval2 x y j) := by
  refine ⟨fun i => if i=j then c else 0,?_,?_⟩
  · intro z i _
    dsimp only
    split
    · exact hc z
    exact (v z).filter.zero _
  intro x y
  simp [plot,ite_mul,hj]

theorem const (c : K) (hc : ∀ z, (v z).filter.high (-(g z)) c) :
    Plot v b g (fun _ _ => c) := by
  simpa [eval2] using single (b:=b) (g:=g) (v:=v) (0,0) (by simp [boxed]) c hc

theorem scalar (c : K) (hc : ∀ z, (v z).filter.high 0 c) :
    Plot v b (fun _ => 0) (fun _ _ => c) :=
  const c (by simpa)

theorem X (v : P → LocalOrder K) :
    Plot v 1 (fun _ => 0) (fun x _ => x) := by
  simpa [eval2] using single (b:=1) (g:=fun _ => 0) (v:=v) (1,0)
    (by simp [boxed]) (1:K) (fun z => by simpa using (v z).filter.one)

theorem U (v : P → LocalOrder K) :
    Plot v 1 (fun _ => 0) (fun _ y => y) := by
  simpa [eval2] using single (b:=1) (g:=fun _ => 0) (v:=v) (0,1)
    (by simp [boxed]) (1:K) (fun z => by simpa using (v z).filter.one)

theorem add (a : Plot v b g f) (c : Plot v b g l) :
    Plot v b g (fun x y => f x y + l x y) := by
  obtain ⟨a,ha,ea⟩ := a
  obtain ⟨c,hc,ec⟩ := c
  refine ⟨fun i => a i + c i,fun z i hi => (v z).filter.add (ha _ i hi) (hc _ i hi),?_⟩
  intro x y
  dsimp only
  rw [←ea,←ec]
  simp only [plot,add_mul,sum_add_distrib]

theorem sub (a : Plot v b g f) (c : Plot v b g l) :
    Plot v b g (fun x y => f x y - l x y) := by
  obtain ⟨a,ha,ea⟩ := a
  obtain ⟨c,hc,ec⟩ := c
  refine ⟨fun i => a i - c i,?_,?_⟩
  · intro z i hi
    dsimp only
    rw [sub_eq_add_neg]
    exact (v z).filter.add (ha _ i hi) ((v z).filter.neg (hc _ i hi))
  intro x y
  dsimp only
  rw [←ea,←ec]
  simp only [plot,sub_mul,sum_sub_distrib]

theorem mul (a : Plot v b g f) (c : Plot v d h l) :
    Plot v (b+d) (fun z => g z + h z) (fun x y => f x y * l x y) := by
  obtain ⟨a,ha,ea⟩ := a
  obtain ⟨c,hc,ec⟩ := c
  let J := box b ×ˢ box d
  let r : Idx × Idx → Idx := fun j => j.1 + j.2
  let e : Idx × Idx → K := fun j => a j.1 * c j.2
  have good (j) (hj : j ∈ J) : r j ∈ box (b+d) := by
    obtain ⟨u,w⟩ := mem_product.mp hj
    rw [boxed] at u w ⊢
    exact ⟨Nat.add_le_add u.1 w.1,Nat.add_le_add u.2 w.2⟩
  refine ⟨fun i => ∑ q ∈ J with r q = i, e q,?_,?_⟩
  · intro z i _
    apply (v z).filter.sum
    intro j hj
    obtain ⟨u,w⟩ := mem_product.mp (mem_filter.mp hj).1
    rw [neg_add]
    exact (v z).filter.mul (ha _ j.1 u) (hc _ j.2 w)
  intro x y
  dsimp only
  rw [←ea,←ec]
  calc
    _ = ∑ i ∈ box (b+d), ∑ j ∈ J with r j = i, e j * eval2 x y (r j) := by
      rw [plot]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_mul]
      exact sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]
    _ = ∑ j ∈ J, e j * eval2 x y (r j) := sum_fiberwise_of_maps_to good _
    _ = _ := by
      rw [plot,plot,Finset.sum_mul_sum,Finset.sum_product]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
        dsimp only [e,r]
        rw [eval2_add]
        ring

theorem pow (a : Plot v b g f) (n : ℕ) :
    Plot v (n*b) (fun z => n*g z) (fun x y => f x y ^ n) := by
  induction n with
  | zero =>
    simp only [zero_mul,pow_zero,Nat.cast_zero]
    exact scalar _ fun z => (v z).filter.one
  | succ n ih =>
    simpa only [Nat.succ_mul,Nat.cast_add,Nat.cast_one,add_mul,one_mul,pow_succ]
      using ih.mul a

theorem sum {I : Type*} (u : Finset I) (M : I → K → K → K)
    (all : ∀ i ∈ u, Plot v b g (M i)) :
    Plot v b g (fun x y => ∑ i ∈ u, M i x y) := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact const _ fun z => (v z).filter.zero _
  | @insert i s h ih =>
    simp only [sum_insert h]
    exact (all i (mem_insert_self _ _)).add (ih (fun _ hj => all _ (mem_insert_of_mem hj)))

end Plot
end
end Erdos104D1
#print axioms Erdos104D1.Plot.mul
