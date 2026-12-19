import N18.Triple.Cells
import N18.Triple.Cut

/-! # The integral condition implies a one-bit simulation -/
namespace N18.Triple
open Radial Coupled MeasureTheory
open scoped Classical
noncomputable section

def upper (p : ℝ) (u : Direction) (v b : R3) (x : E) :=
  topFee p u x - lift (fun L Z => v ⬝ᵥ N (bias p) L Z) x - lift (fun L Z => b ⬝ᵥ Q L Z) x

def lower (p : ℝ) (u : Direction) (v : R3) (x : E) :=
  remainder p u x - lift (fun L Z => v ⬝ᵥ S (bias p) L Z) x

def price (p : ℝ) (u : Direction) (v b : R3) (x : E) :=
  max (lower p u v x) 0 + max (upper p u v b x) 0

def average (p : ℝ) (u : Direction) (v b : R3) :=
  (∫ x, price p u v b x) / (2*total pole)

theorem upper_int (p : ℝ) (u : Direction) (v b : R3) : Integrable (upper p u v b) :=
  ((topFee_int p u).sub (dot_mean (f := N (bias p)) (north_mean _) v).int).sub
    (dot_mean (f := Q) first_mean b).int

theorem lower_int (p : ℝ) (u : Direction) (v : R3) : Integrable (lower p u v) :=
  (remainder_int p u).sub (dot_mean (f := S (bias p)) (south_mean _) v).int

theorem price_int (p : ℝ) (u : Direction) (v b : R3) : Integrable (price p u v b) :=
  (lower_int _ _ _).pos_part.add (upper_int _ _ _ _).pos_part

variable {p : ℝ} (d : Finset Direction)

theorem compare_cell (hp : 1/2 < p) (hq : p < 1) (u : Direction) (k : Pattern d)
    (hz : pole ∈ d) (hu : ∀ s, steer hp hq u s ∈ d) (v b : R3) :
    (∑ j : Bool, max (payload ((toProbes d).bornMass hp hq u) (k,j) -
      v ⬝ᵥ secondDraw d (bias p) (k,j) - b ⬝ᵥ firstDraw d (k,j)) 0)
      ≤ weight d k (price p u v b) / 2 := by
  have hn := (dot_mean (f := N (bias p)) (north_mean _) v).int
  have hs := (dot_mean (f := S (bias p)) (south_mean _) v).int
  have hq' := (dot_mean (f := Q) first_mean b).int
  have wt : weight d k (upper p u v b) =
      weight d k (topFee p u) - weight d k (lift (fun L Z => v ⬝ᵥ N (bias p) L Z)) -
        weight d k (lift (fun L Z => b ⬝ᵥ Q L Z)) := by
    unfold upper
    erw [weight_sub d k ((topFee_int p u).sub hn) hq',weight_sub d k (topFee_int p u) hn]
  have wb : weight d k (lower p u v) =
      weight d k (remainder p u) - weight d k (lift (fun L Z => v ⬝ᵥ S (bias p) L Z)) := by
    unfold lower
    erw [weight_sub d k (remainder_int p u) hs]
  have h := add_le_add (weight_pospart d k (lower_int p u v))
    (weight_pospart d k (upper_int p u v b))
  rw [← add_div,← weight_add d k (lower_int p u v).pos_part (upper_int p u v b).pos_part] at h
  rw [wt,wb] at h
  apply le_trans _ h
  rw [Fintype.sum_bool,paired_fee d hp hq u k hz hu,paired_fee d hp hq u k hz hu]
  cases hj : answer d k pole <;>
    simp only [firstDraw,secondDraw,hj,Bool.false_eq_true,Bool.true_eq_false,↓reduceIte,
      contents_dot d (f := Q) first_mean,contents_dot d (f := N _) (north_mean _),
      contents_dot d (f := S _) (south_mean _),dotProduct_zero,sub_zero,sub_div] <;>
    first | exact le_rfl | exact (add_comm _ _).le

theorem cost_le (hp : 1/2 < p) (hq : p < 1) (u : Direction)
    (hz : pole ∈ d) (hu : ∀ s, steer hp hq u s ∈ d) (v b : R3) :
    cost (firstDraw d) (secondDraw d (bias p)) (payload ((toProbes d).bornMass hp hq u)) v b
      ≤ average p u v b := by
  rw [cost,Fintype.sum_prod_type]
  refine (Finset.sum_le_sum (fun k _ => compare_cell d hp hq u k hz hu v b)).trans ?_
  erw [← Finset.sum_div,weight_total d (price_int _ _ _ _),average]
  exact le_of_eq (by ring)

theorem of_average (hp : 1/2 < p) (hq : p < 1) (hc : 0.18 ≤ bias p) (hupp : bias p ≤ 0.2)
    (test : ∀ u : Direction, ∀ v, Box v → Supports v (fun y b => average p u y b ≤ budget y b)) : OneBit p := by
  classical
  apply of_offers
  intro xs ys
  let t (i : Direction × Bool) := steer hp hq i.1 i.2
  let d := insert pole (ys ∪ (xs ×ˢ Finset.univ).image t)
  have h (u : Direction) (hu : u ∈ xs) (j : Bool) : steer hp hq u j ∈ d := by
    have hj : t (u,j) ∈ (xs ×ˢ Finset.univ).image t :=
      Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨hu,Finset.mem_univ _⟩)
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hj)
  let P := toProbes d
  refine pair_offers P.response (P.bornMass hp hq)
    (fun u _ => P.bornMass_nonneg hp hq u)
    (fun u hu => P.bornMass_unit hp hq u (h u hu))
    (fun u hu v hv => P.bornMass_law hp hq u (h u hu) v (by simp [d,hv]))
    (firstDraw d) (secondDraw d (bias p)) (firstDraw_pos d) (secondDraw_pos d hc hupp)
    (firstDraw_sum d) (secondDraw_sum d _) ?_
  intro u hu v hv t
  obtain ⟨y,b,hy,hb⟩ := test u v hv t
  exact ⟨y,b,hy,(cost_le d hp hq u (by simp [d]) (h u hu) y b).trans hb⟩

#print axioms of_average
end
end N18.Triple

