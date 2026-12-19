import C4Det104

/-! C1: a deterministic contact load above the linear threshold forces an
actual plane after specialization. Both polynomial coordinates may have
poles; the affine degree scale is measured by the sum of their pole orders. -/

namespace Erdos104C4
open Finset Matrix Erdos104.OrderDet Erdos104.Sampling UnitCircleNetwork
open UnitCircleNetwork.Chords UnitCircleNetwork.T4

noncomputable section
open scoped Classical
variable {K F X Y D : Type} [Field K] [Field F] [Fintype D] [DecidableEq D]

def approx (v : Filtration K) (q t : ℝ) (x y : K) : Prop :=
  v.high t x ∧ v.high t y ∧ v.high (q+t) (x-y)

theorem approx.mul {v : Filtration K} {q t t' : ℝ} {x y x' y' : K}
    (a : approx v q t x y) (b : approx v q t' x' y') :
    approx v q (t+t') (x*x') (y*y') := by
  refine ⟨v.mul a.1 b.1,v.mul a.2.1 b.2.1,?_⟩
  rw [show x*x'-y*y'=(x-y)*x'+y*(x'-y') by ring]
  apply v.add
  · rw [←add_assoc]
    exact v.mul a.2.2 b.1
  · rw [←add_assoc,add_comm q,add_assoc]
    exact v.mul a.2.1 b.2.2

omit [Fintype D] in
theorem approx.prod {v : Filtration K} {q t : ℝ} {x y : D → K}
    (W : Finset D) (a : ∀ i, approx v q t (x i) (y i)) :
    approx v q (W.card*t) (∏ i ∈ W, x i) (∏ i ∈ W, y i) := by
  induction W using Finset.induction_on with
  | empty =>
    simp only [card_empty,Nat.cast_zero,zero_mul,prod_empty]
    exact ⟨v.one,v.one,by rw [sub_self]; exact v.zero _⟩
  | @insert i W hi ih =>
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_comm]
    exact (a i).mul ih

theorem nat_high (v : Filtration K) (n : ℕ) : v.high 0 n := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact v.zero _
  | succ n a => rw [Nat.cast_succ]; exact v.add a v.one

theorem sub_high {v : Filtration K} {s : ℝ} {x y : K}
    (a : v.high s x) (b : v.high s y) : v.high s (x-y) := by
  rw [sub_eq_add_neg]
  exact v.add a (v.neg b)

theorem shift_high {v : Filtration K} {q t : ℝ} (hq : 0 ≤ q) (ht : t ≤ 0)
    {x y : K} (low : v.high t x) (near : v.high q (x-y)) (n : ℕ) :
    approx v q t (x-n) (y-n) := by
  have e : v.high t y := by
    have r := sub_high low (v.down (ht.trans hq) near)
    rwa [sub_sub_cancel] at r
  have hn := v.down ht (nat_high v n)
  refine ⟨sub_high low hn,sub_high e hn,?_⟩
  rw [sub_sub_sub_cancel_right]
  exact v.down (by linarith) near

def fine (v : Filtration K) (t : ℝ) (z : Pt K) := v.high t z.1 ∧ v.high t z.2

theorem point_basis {v : Filtration K} {q t : ℝ} (hq : 0 ≤ q) (ht : t ≤ 0)
    {x y : Pt K} (low : fine v t x) (near : fine v q (x-y)) (grid : D → ℕ)
    (j : D × D) :
    approx v q (degree D * t)
      (basis (fun i => (grid i:K)) (fun i => (grid i:K)) x j)
      (basis (fun i => (grid i:K)) (fun i => (grid i:K)) y j) := by
  have u := approx.prod (univ.erase j.1) (x:=fun i => x.1-grid i)
    (y:=fun i => y.1-grid i) (fun i => shift_high hq ht low.1 near.1 (grid i))
  have b := approx.prod (univ.erase j.2) (x:=fun i => x.2-grid i)
    (y:=fun i => y.2-grid i) (fun i => shift_high hq ht low.2 near.2 (grid i))
  simpa only [basis,degree,card_erase_of_mem (mem_univ _),card_univ,Nat.cast_add,add_mul]
    using u.mul b

theorem basis_low {v : Filtration K} {t : ℝ} (ht : t ≤ 0) {x : Pt K} (low : fine v t x)
    (grid : D → ℕ) (j : D × D) :
    v.high (degree D * t) (basis (fun i => (grid i:K)) (fun i => (grid i:K)) x j) :=
  (point_basis le_rfl ht low (y:=x) (by
    rw [sub_self]
    exact ⟨v.zero _,v.zero _⟩) grid j).1

variable {P : Type*} {S : Finset P} {v : P → LocalOrder K}

/-- The product formula is needed only for expressions regular outside S. -/
def productBound (S : Finset P) (v : P → LocalOrder K) :=
  ∀ y : K, y ≠ 0 → (∀ p ∉ S, (v p).filter.high 0 y) →
    (∑ p ∈ S, ((v p).ord y : ℝ)) ≤ 0

structure cap (S : Finset P) (v : P → LocalOrder K) (B : ℝ) (x : Pt K) : Prop where
  outside : ∀ p ∉ S, fine (v p).filter 0 x
  localize : ∃ t : P → ℝ, -B ≤ ∑ p ∈ S, t p ∧
    ∀ p ∈ S, t p ≤ 0 ∧ fine (v p).filter (t p) x

def pursuit (S : Finset P) (v : P → LocalOrder K) (r : ℝ) (g : Y → Pt K) (x : Pt K) :=
  ∃ q : P → ℝ, r < ∑ p ∈ S, q p ∧
    ∀ p ∈ S, q p ≤ 0 ∨ ∃ y, fine (v p).filter (q p) (x - g y)

def gridrow (grid : D → ℕ) (x : Pt K) :=
  basis (fun i => (grid i:K)) (fun i => (grid i:K)) x

theorem cap.paid {B : ℝ} {g : Y → Pt K} {x : Pt K} (h : cap S v B x)
    (grid : D → ℕ)
    (chase : pursuit S v (2 * degree D * B) g x) :
    ∃ u : P → ℝ, degree D * B < ∑ p ∈ S, u p ∧
      ∀ p ∈ S, mark (v p) (Set.range (fun y => gridrow grid (g y))) (gridrow grid x) (u p) := by
  obtain ⟨q,hq,z⟩ := chase
  obtain ⟨t,ht,f⟩ := h.localize
  refine ⟨fun p => q p + degree D * t p,?_,?_⟩
  · rw [sum_add_distrib,←mul_sum]
    linarith only [hq,mul_le_mul_of_nonneg_left ht (show (0:ℝ) ≤ degree D by positivity)]
  intro p hp
  by_cases a : q p ≤ 0
  · exact Or.inl (fun j => (v p).filter.down (add_le_of_nonpos_left a)
      (basis_low (f _ hp).1 (f _ hp).2 grid j))
  obtain ⟨y,good⟩ := (z p hp).resolve_left a
  exact .inr ⟨_,⟨y,rfl⟩,fun j =>
    (point_basis (le_of_not_ge a) (f _ hp).1 (f _ hp).2 good grid j).2.2⟩

theorem gridImpossible [Fintype Y] (grid : D → ℕ) (g : Y → Pt K) (x : X → Pt K)
    (hn : 0 < Fintype.card D) (few : 2*Fintype.card Y ≤ Fintype.card D ^2)
    {B : ℝ} (hB : 0 ≤ B) (pr : productBound S v)
    (hc : ∀ y, cap S v B (g y)) (cx : ∀ i, cap S v B (x i))
    (chase : ∀ i, pursuit S v (2 * degree D * B) g (x i))
    (pick : D × D → X) :
    (Matrix.of fun j => gridrow grid (x (pick j))).det = 0 := by
  have hD : 0 ≤ (degree D : ℝ) := by positivity
  refine impossible S v (fun y => gridrow grid (g y))
    (by rw [Fintype.card_prod]; positivity) (by rwa [Fintype.card_prod,←pow_two])
    (Set.range (fun i => gridrow grid (x i))) (mul_nonneg hD hB) ?_ ?_ ?_ _
    (fun j => ⟨pick j,rfl⟩)
  · intro s A ok nz
    apply pr _ nz
    intro p hp
    have r (i j) : (v p).filter.high 0 (A i j) := by
      by_cases hi : i ∈ s
      · obtain ⟨y,e⟩ := ok.1 i hi
        rw [←e]
        simpa [gridrow] using basis_low le_rfl ((hc y).outside _ hp) grid j
      · obtain ⟨a,e⟩ := ok.2 i hi
        rw [←e]
        simpa [gridrow] using basis_low le_rfl ((cx a).outside _ hp) grid j
    simpa using det_fee (v p) A (fun _ => 0) r
  · intro y
    obtain ⟨t,ht,f⟩ := (hc y).localize
    refine ⟨fun p => degree D * t p,?_,fun p hp j =>
      basis_low (f _ hp).1 (f _ hp).2 grid j⟩
    rw [←mul_sum]
    simpa using mul_le_mul_of_nonneg_left ht hD
  · rintro _ ⟨i,rfl⟩
    exact (cx i).paid grid (chase i)

def lift {A : Subring K} (x : Pt A) : Pt K := (x.1,x.2)
def specializeAt {A : Subring K} (ev : A →+* F) (x : Pt A) : Pt F :=
  (ev x.1,ev x.2)

theorem anchor_plane [Fintype Y] [CharZero F] (grid : D → ℕ)
    (inj : Function.Injective grid) {A : Subring K} (ev : A →+* F)
    (g : Y → Pt K) (x : X → Pt A)
    (hn : 0 < Fintype.card D) (few : 2 * Fintype.card Y ≤ Fintype.card D ^2)
    {B : ℝ} (hB : 0 ≤ B) (pr : productBound S v)
    (hc : ∀ y, cap S v B (g y)) (cx : ∀ i, cap S v B (lift (x i)))
    (chase : ∀ i, pursuit S v (2 * degree D * B) g (lift (x i))) :
    ∃ G : Pt F → F, Plane (degree D) G ∧ (∃ p, G p ≠ 0) ∧
      ∀ i, G (specializeAt ev (x i)) = 0 := by
  let a (i : D) : A := grid i
  let b := ev ∘ a
  have hb : Function.Injective b := by
    intro i j e
    apply inj
    have r : (grid i : F) = grid j := by simpa only [b,Function.comp,a,map_natCast] using e
    exact Nat.cast_injective r
  by_contra h
  have hits (w : D × D → F) (hw : w ≠ 0) :
      ∃ i, basis b b (specializeAt ev (x i)) ⬝ᵥ w ≠ 0 := by
    by_contra! no
    exact h ⟨_,plane_dot b b w,nonzero_dot hb hb hw,no⟩
  obtain ⟨pick,nz⟩ := fill_det _ hits
  let p := x ∘ pick
  have nonzero : (ev.mapMatrix (cleared a a p)).det ≠ 0 := by
    rw [map_cleared]
    exact nz
  have t := lift_nonzero ev _ nonzero
  rw [map_cleared] at t
  have ea : A.subtype ∘ a = fun i => (grid i:K) := by
    funext i
    simp only [Function.comp_apply,a,map_natCast]
  rw [ea] at t
  exact t (gridImpossible grid g (fun i => lift (x i)) hn few hB pr hc cx chase pick)

end
end Erdos104C4
