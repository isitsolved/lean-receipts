import N18.Triple.Laws

/-!
# A cut inequality for three product measures

Each of the three products describes two offers. Their common
mixture index is part of the shared randomness. The transmitted
bit only chooses between the two offers.
-/
namespace N18.Triple
open Set Finset
noncomputable section
variable {K : Type} [Fintype K] {p : ℝ} {xs ys : Finset Direction}

def budget (v b : R3) := 1 - mass v - b ⬝ᵥ (W-v)

/-- The vector used in the integral test may depend on the second-offer
mass of the cut. It only needs to increase the indicated linear objective. -/
def Supports (v : R3) (P : R3 → R3 → Prop) :=
  ∀ t : R3, ∃ y b, v ⬝ᵥ (t-b) ≤ y ⬝ᵥ (t-b) ∧ P y b

def cost (q e : K → R3) (m : K → ℝ) (v b : R3) : ℝ :=
  ∑ k, max (m k - v ⬝ᵥ e k - b ⬝ᵥ q k) 0

theorem box_of (q : K → R3) (hq : ∀ k i, 0 ≤ q k i) (nq : ∑ k, q k = W)
    (A : Set K) : Box (∑ k, A.indicator q k) := by
  intro i
  rw [Finset.sum_apply]
  constructor
  · refine sum_nonneg fun k _ => ?_
    by_cases h : k ∈ A <;> simp [h,hq]
  · rw [← nq,Finset.sum_apply]
    refine sum_le_sum fun k _ => ?_
    by_cases h : k ∈ A <;> simp [h,hq]

theorem cut (q e : K → R3) (m : K → ℝ)
    (hq : ∀ k i, 0 ≤ q k i) (nq : ∑ k, q k = W) (ne : ∑ k, e k = 1)
    (nm : ∑ k, m k = 1)
    (test : ∀ v, Box v → Supports v (fun y b => cost q e m y b ≤ budget y b))
    (A : Set K) :
    (∑ k, A.indicator q k) ⬝ᵥ (∑ k, A.indicator e k) ≤ ∑ k, A.indicator m k := by
  let v := ∑ k, A.indicator q k
  obtain ⟨y,b,hy,hb⟩ := test v (box_of _ hq nq A) (∑ k, A.indicator e k)
  have he (k) : (m k - y ⬝ᵥ e k - b ⬝ᵥ q k) + y ⬝ᵥ A.indicator e k +
      b ⬝ᵥ A.indicator q k - A.indicator m k ≤ max (m k - y ⬝ᵥ e k - b ⬝ᵥ q k) 0 := by
    by_cases ha : k ∈ A
    · simp only [Set.indicator_of_mem ha]
      linarith only [le_max_right (m k - y ⬝ᵥ e k - b ⬝ᵥ q k) 0]
    · simpa only [Set.indicator_of_notMem ha,dotProduct_zero,add_zero,sub_zero] using
        (le_max_left (m k - y ⬝ᵥ e k - b ⬝ᵥ q k) 0)
  have ht := (Finset.sum_le_sum (s := Finset.univ) (fun k _ => he k)).trans hb
  simp only [sum_add_distrib,sum_sub_distrib,← dotProduct_sum,nq,ne,nm,budget,
    dotProduct_sub,dotProduct_one,mass] at ht
  change v ⬝ᵥ (∑ k, A.indicator e k) ≤ _
  rw [dotProduct_sub,dotProduct_sub,dotProduct_comm v b,dotProduct_comm y b] at hy
  unfold v at *
  linarith only [ht,hy]

theorem pair_offers (rep : K → Direction → Bool) (m : Direction → K × Bool → ℝ)
    (hm : ∀ u ∈ xs, ∀ i, 0 ≤ m u i)
    (nm : ∀ u ∈ xs, ∑ i, m u i = 1)
    (law_eq : ∀ u ∈ xs, ∀ v ∈ ys, ∀ a b,
      ∑ i, m u i * (if (i.2,rep i.1 v) = (a,b) then 1 else 0) = born p u v a b)
    (q e : K → R3) (hq : ∀ k i, 0 ≤ q k i) (he : ∀ k i, 0 ≤ e k i)
    (nq : ∑ k, q k = W) (ne : ∑ k, e k = 1)
    (test : ∀ u ∈ xs, ∀ v, Box v → Supports v (fun y b => cost q e (payload (m u)) y b ≤ budget y b)) :
    Nonempty (Offers p xs ys) := by
  refine ⟨{
    K := K
    I := K × K
    prob := fun j => q j.1 ⬝ᵥ e j.2
    nonneg := fun j => sum_nonneg (fun i _ => mul_nonneg (hq j.1 i) (he j.2 i))
    norm := ?_
    offer := fun j b => if b then j.1 else j.2
    reply := rep
    mass := m
    pos := hm
    one := nm
    forced := ?_
    law := law_eq
  }⟩
  · rw [Fintype.sum_prod_type]
    simp only [← dotProduct_sum,ne]
    rw [← sum_dotProduct,nq,dotProduct_one]
    exact mass_W
  · intro u hu A
    rw [payload_set]
    apply le_trans _ (cut q e _ hq nq ne (by rw [payload_sum,nm u hu]) (test u hu) A)
    rw [Fintype.sum_prod_type,sum_dotProduct]
    refine sum_le_sum fun i _ => ?_
    rw [dotProduct_sum]
    refine sum_le_sum fun j _ => ?_
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;>
      simp [Set.indicator,Bool.forall_bool,hi,hj]

#print axioms pair_offers
end
end N18.Triple


