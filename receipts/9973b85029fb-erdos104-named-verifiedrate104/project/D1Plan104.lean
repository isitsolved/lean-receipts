import D1Reduce104

/-! Rectangular coefficient matrices with an optional hypersurface equation.
The generators are scaled by one common power of the leading coefficient.
This keeps them regular away from the original support of the height budget. -/
namespace Erdos104D1
open Finset Erdos104.OrderDet
noncomputable section

def box (b : ℕ) : Finset Idx := range (b+1) ×ˢ range (b+1)

theorem boxed (b : ℕ) (i : Idx) : i ∈ box b ↔ i.1 ≤ b ∧ i.2 ≤ b := by
  simp only [box,mem_product,mem_range,Nat.lt_succ_iff]

theorem wt_box {b : ℕ} {i j : Idx} (hi : i ∈ box b) (hj : j ∈ box b)
    (eq : wt b i = wt b j) : i=j := by
  have h : i.1 ≤ b := ((boxed b i).mp hi).1
  have k : j.1 ≤ b := ((boxed b j).mp hj).1
  unfold wt at eq
  rcases lt_trichotomy i.2 j.2 with l | l | l
  · have := Nat.mul_le_mul_left (b+1) l
    rw [Nat.mul_succ] at this
    omega
  · rw [l] at eq
    exact Prod.ext (by omega) l
  · have := Nat.mul_le_mul_left (b+1) l
    rw [Nat.mul_succ] at this
    omega

variable {K : Type*} [Field K]

def plot (G : Finset Idx) (a : Idx → K) (x y : K) :=
  ∑ j ∈ G, a j * eval2 x y j

def low (v : LocalOrder K) (G : Finset Idx) (a : Idx → K) (g : ℝ) :=
  ∀ i ∈ G, v.filter.high (-g) (a i)

theorem divide_high {v : LocalOrder K} {x y : K} (ny : y ≠ 0) {z : ℝ}
    (e : v.filter.high z x) : v.filter.high (z - (v.ord y:ℝ)) (x/y) := by
  rw [div_eq_mul_inv,sub_eq_add_neg]
  exact v.filter.mul e (.inr (by simp [v.inv ny]))

structure Plan (G J H : Finset Idx) (r : Idx → K) (N : ℕ) where
  lead : K
  nz : lead ≠ 0
  val : Idx → Idx → K
  price : ∀ (v : LocalOrder K) (g : ℝ), 0 ≤ g → low v H r g →
    v.filter.high (-g) lead ∧ ∀ i ∈ G, ∀ j, v.filter.high (-(N:ℝ)*g) (val i j)
  approx : ∀ (v : LocalOrder K) (g : ℝ), 0 ≤ g → low v H r g →
    ∀ x y p h, 0 ≤ p → v.filter.high (-p) x → v.filter.high (-p) y →
    v.filter.high h (plot H r x y) → ∀ i ∈ G,
      v.filter.high (h-(N+1:ℝ)*(p+g+(v.ord lead:ℝ)))
        (eval2 x y i - (plot J (val i) x y) / lead^N)

def Plan.empty (K : Type*) [Field K] (G : Finset Idx) :
    Plan G G ∅ (fun _ => (0:K)) 0 where
  lead := 1
  nz := one_ne_zero
  val i j := if j=i then 1 else 0
  price := by
    intro v g hg _
    refine ⟨v.filter.down (by linarith) v.filter.one,?_⟩
    intro i _ j
    rw [Nat.cast_zero,neg_zero,zero_mul]
    split
    · exact v.filter.one
    exact v.filter.zero _
  approx := by
    intro v g _ _ x y p h _ _ _ _ i hi
    simp only [plot,ite_mul,one_mul,zero_mul,sum_ite_eq',if_pos hi,pow_zero,
      div_one,sub_self]
    exact v.filter.zero _

def depth (b t : ℕ) := (b+2)*t

private theorem sum_over (a : Finset Idx) (f : Idx → K) (z : K) :
    (∑ i ∈ a, f i) / z = ∑ i ∈ a, f i / z := by
  simp only [div_eq_mul_inv,Finset.sum_mul]

theorem makePlan {b : ℕ} (t : ℕ) (r : Idx → K) (nz : ∃ i ∈ box b, r i ≠ 0) :
    Nonempty (Plan (box t) (strip b (depth b t)) (box b) r (depth b t)) := by
  classical
  let T := (box b).filter fun j => r j ≠ 0
  obtain ⟨i,hi,z⟩ := nz
  obtain ⟨q,hq,best⟩ := T.exists_max_image (wt b) ⟨i,mem_filter.mpr ⟨hi,z⟩⟩
  have qb := (mem_filter.mp hq).1
  have qn := (mem_filter.mp hq).2
  let H : Rule K b := {
    top := q, fst := ((boxed b q).mp qb).1, snd := ((boxed b q).mp qb).2
    more := T.erase q
    c := fun j => -(r j/r q)
    lt := by
      intro j hj
      obtain ⟨ne,tj⟩ := mem_erase.mp hj
      exact lt_of_le_of_ne (best j tj) (fun e => ne (wt_box (mem_filter.mp tj).1 qb e)) }
  have ev (x y : K) : H.value x y = plot (box b) r x y / r q := by
    have rem : plot (box b) r x y = ∑ j ∈ T, r j * eval2 x y j := by
      symm
      apply sum_subset (filter_subset _ _)
      intro j hj not
      rw [show r j = 0 by by_contra u; exact not (mem_filter.mpr ⟨hj,u⟩),zero_mul]
    rw [rem,←add_sum_erase _ _ hq,add_div,mul_div_cancel_left₀ _ qn,sum_over]
    dsimp only [Rule.value,H]
    simp_rw [neg_mul,Finset.sum_neg_distrib,sub_neg_eq_add,div_mul_eq_mul_div]
  let N := depth b t
  have le (j) (hj : j ∈ box t) : wt b j ≤ N := by
    obtain ⟨a,c⟩ := (boxed _ _).mp hj
    simpa only [N,depth,wt,show (b+2)*t = t+(b+1)*t by ring] using
      Nat.add_le_add a (Nat.mul_le_mul_left (b+1) c)
  choose! a h using fun j (hj : j ∈ box t) => H.reduce N j (le j hj)
  have aux (v : LocalOrder K) (g : ℝ) (ok : low v (box b) r g) :
      0 ≤ g+(v.ord (r q):ℝ) ∧ H.costs v.filter (g+(v.ord (r q):ℝ)) := by
    have a0 : -g ≤ (v.ord (r q):ℝ) := Or.resolve_left (ok q qb) qn
    refine ⟨by linarith,?_⟩
    intro j hj
    have bj := (mem_filter.mp (mem_erase.mp hj).2).1
    apply v.filter.neg
    rw [neg_add,←sub_eq_add_neg]
    exact divide_high qn (ok j bj)
  refine ⟨r q,qn,fun j k => a j k * r q ^ N,?_,?_⟩
  · intro v g _ ok
    refine ⟨ok q qb,?_⟩
    intro j hj k
    obtain ⟨g0,rc⟩ := aux v g ok
    have z1 := (h j hj v.filter _ g0 rc).1 k
    have z2 : v.filter.high (v.ord (r q)) (r q) := .inr le_rfl
    apply v.filter.down _ (v.filter.mul z1 (v.filter.power z2 N))
    have nm : (wt b j:ℝ) ≤ N := by exact_mod_cast le j hj
    linarith only [mul_le_mul_of_nonneg_right nm g0]
  intro v g hg ok x y p a0 p0 hx hy hi j hj
  obtain ⟨g0,rc⟩ := aux v g ok
  have z1 := divide_high qn hi
  rw [←ev] at z1
  have res := (h j hj v.filter _ g0 rc).2 x y p _ p0 hx hy z1
  have rem : plot (strip b N) (fun k => a j k * r q ^ N) x y / r q ^ N =
      ∑ k ∈ strip b N, a j k * eval2 x y k := by
    rw [plot,sum_over]
    apply sum_congr rfl
    intro k _
    rw [mul_right_comm,mul_div_cancel_right₀ _ (pow_ne_zero N qn)]
  rw [rem]
  apply v.filter.down _ res
  have nm : (wt b j:ℝ) ≤ N := by exact_mod_cast le j hj
  change a0-((N:ℝ)+1)*(p+g+_) ≤ _
  linarith only [mul_le_mul_of_nonneg_right nm (add_nonneg g0 p0),p0,
    hg]

end
end Erdos104D1
#print axioms Erdos104D1.makePlan
