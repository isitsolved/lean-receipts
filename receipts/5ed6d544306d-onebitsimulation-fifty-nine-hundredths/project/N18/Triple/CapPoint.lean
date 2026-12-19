import N18.Triple.Heights

/-! # Two caps on a common axis control both positive parts -/
namespace N18.Triple
noncomputable section
set_option maxHeartbeats 1000000

private theorem cap_majorant {x y a u v j r : ℝ} (ha : a ≤ max x y)
    (hy : y+j ≤ 0) (hu : u ≤ j) (hv : v ≤ j) (hw : u+v ≤ j+r) :
    max (a+u) 0 + max (a+v) 0 ≤ max (x+j) 0 + max (x+r) 0 := by
  have h1 := le_max_left (x+j) 0
  have h2 := le_max_left (x+r) 0
  have h3 := le_max_right (x+j) 0
  have h4 := le_max_right (x+r) 0
  rcases max_choice x y with hx|hx <;> rw [hx] at ha <;>
    rcases max_choice (a+u) 0 with h|h <;> rcases max_choice (a+v) 0 with k|k <;>
    rw [h,k] <;> linarith

theorem roof_bound {c L Z X T : ℝ} (hc : 0.18 ≤ c) (hu : c ≤ 0.2)
    (hz : 0 ≤ Z) (hl : Z ≤ L)
    (ht : |T| ≤ L-(1-c^2)*(L-X)-c^2/2*Extension.gap L Z) :
    max |T| (c*Z) - roof L Z ≤ max ((1-c^2)*(X-L)) (-0.78*L) := by
  have hg : 0 ≤ Extension.gap L Z := by
    have hh : max (2*Z-L) 0 ≤ Z := max_le (by linarith) hz
    unfold Extension.gap
    linarith only [hh,hl]
  have hg' : Extension.gap L Z ≤ L := by
    unfold Extension.gap
    linarith only [le_max_right (2*Z-L) 0,hz]
  have hh : 0.0162 ≤ c^2/2 := by nlinarith
  unfold roof
  rcases max_choice |T| (c*Z) with h|h <;> rw [h]
  · apply le_trans _ (le_max_left _ _)
    linarith only [ht,mul_le_mul_of_nonneg_right hh hg]
  · apply le_trans _ (le_max_right _ _)
    linarith only [mul_le_mul_of_nonneg_right hu hz,hg',hl,hz]

theorem cap_point {c L Z X T : ℝ} {v n q s : R3} (hc : 0.18 ≤ c) (hu : c ≤ 0.2)
    (hz : 0 ≤ Z) (hl : Z ≤ L)
    (ht : |T| ≤ L-(1-c^2)*(L-X)-c^2/2*Extension.gap L Z)
    (h : Caps L Z q n s) (hv : Box v) (he' : 0.998 ≤ mass v) :
    let e := 1-mass v
    let b := fun _ : Idx => 1-1.8*e
    let R := max (|T|-c*Z) 0
    max (R - v ⬝ᵥ (s - fun _ => (c-0.18)*Z)) 0 +
    max (R+2*c*Z - v ⬝ᵥ (n + fun _ => (c-0.18)*Z) - b ⬝ᵥ q) 0 ≤
    max ((1-c^2)*(X-L)+1.61*e*L) 0 + max ((1-c^2)*(X-L)+0.9*e*L) 0 := by
  let d := W-v
  let e := 1-mass v
  let b : R3 := fun _ => 1-1.8*e
  have hd : ∀ i, 0 ≤ d i := fun i => sub_nonneg.mpr (hv i).2
  have hm : mass d = e := by rw [show d=W-v by rfl,mass_sub,mass_W]
  have he : 0 ≤ e := sub_nonneg.mpr (mass_box hv).2
  have he₁ : e ≤ 1/500 := by unfold e; linarith only [he']
  let A := max |T| (c*Z) - roof L Z
  let U := d ⬝ᵥ n + e*(Z/50 + 9/5*mass q) - (mass q + W ⬝ᵥ n - 9/50*Z - roof L Z)
  let V := d ⬝ᵥ s - (W ⬝ᵥ s + 9/50*Z - roof L Z)
  have hc' : U ≤ 1.61*e*L ∧ V ≤ 1.61*e*L ∧ U+V ≤ 2.51*e*L := by
    have hg := missing h hd (hm.le.trans he₁)
    rw [hm] at hg
    exact hg
  have hr : max (|T|-c*Z) 0 = max |T| (c*Z) - c*Z := by
    simp only [max_def]
    split_ifs <;> linarith
  have hu₁ : max (|T|-c*Z) 0 - v ⬝ᵥ (s - fun _ => (c-0.18)*Z) ≤ A+V := by
    unfold A V d
    rw [hr,dotProduct_sub,dot_const,sub_dotProduct]
    have h' := mul_nonneg he (mul_nonneg (sub_nonneg.mpr hc) hz)
    unfold e at h'
    linarith only [h']
  have hu₂ : max (|T|-c*Z) 0+2*c*Z - v ⬝ᵥ (n + fun _ => (c-0.18)*Z) -
      b ⬝ᵥ q ≤ A+U := by
    unfold A U d b
    rw [hr,dotProduct_add,dot_const,sub_dotProduct,dotProduct_comm _ q,dot_const]
    have h' := mul_nonneg he (mul_nonneg (sub_nonneg.mpr hu) hz)
    unfold e at *
    linarith only [h']
  apply le_trans (add_le_add (max_le_max hu₁ le_rfl) (max_le_max hu₂ le_rfl))
  exact cap_majorant (roof_bound hc hu hz hl ht)
    (by linarith only [mul_le_mul_of_nonneg_right he₁ (hz.trans hl),hz.trans hl])
    hc'.2.1 hc'.1 (by linarith only [hc'.2.2])

#print axioms cap_point
end
end N18.Triple
