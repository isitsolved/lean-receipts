import RealCubeIntersections

namespace RealCube
noncomputable section

def coords : (d : ℕ) → Point d → Fin d → ℝ
  | 0, _ => Fin.elim0
  | d+1, x => Fin.cons x.1 (coords d x.2)

theorem coords_inj (d : ℕ) : Function.Injective (coords d) := by
  induction d with
  | zero => intro a b _; exact @Subsingleton.elim Unit _ a b
  | succ d ih =>
    intro a b hab
    apply Prod.ext
    · exact congrFun hab 0
    · apply ih; funext i; exact congrFun hab i.succ

def diff (d : ℕ) (x y : Point d) : Finset (Fin d) :=
  Finset.univ.filter (fun i => coords d x i ≠ coords d y i)

theorem diff_card_succ (d : ℕ) (a b : Point (d+1)) :
    (diff (d+1) a b).card = (if a.1=b.1 then 0 else 1) + (diff d a.2 b.2).card := by
  classical
  have sumform (n : ℕ) (x y : Point n) : (diff n x y).card =
      ∑ i : Fin n, (if coords n x i ≠ coords n y i then 1 else 0 : ℕ) := by
    symm; exact Finset.sum_boole _ _
  rw [sumform, Fin.sum_univ_succ, sumform]
  simp [coords,ite_not]

private theorem end_inter_one {x y h : ℝ} (hh : 0<h) (hne : x≠y) :
    (({x,x+h} : Finset ℝ) ∩ {y,y+h}).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with ⟨h₁|h₁,h₂|h₂⟩ <;> rcases hb with ⟨h₃|h₃,h₄|h₄⟩ <;>
    first | linarith | exact False.elim (hne (by linarith))

theorem inter_diff (d : ℕ) {h : ℝ} (hh : 0<h) (a b : Point d) :
    ((vertices d h a) ∩ (vertices d h b)).card * 2^(diff d a b).card ≤ 2^d := by
  induction d with
  | zero => simp [vertices,diff]
  | succ d ih =>
    have prev :=  ih a.2 b.2
    rw [diff_card_succ]
    change (({a.1,a.1+h} ×ˢ vertices d h a.2) ∩ ({b.1,b.1+h} ×ˢ vertices d h b.2)).card * _ ≤ _
    rw [Finset.product_inter_product, Finset.card_product, pow_succ]
    by_cases same : a.1=b.1
    · rw [if_pos same,zero_add,same,Finset.inter_self,
        Finset.card_pair (by linarith : b.1 ≠ b.1+h), Nat.mul_assoc]
      omega
    · rw [if_neg same,Nat.add_comm 1, pow_succ]
      have le := end_inter_one hh same
      calc
        _ = (({a.1,a.1+h} ∩ {b.1,b.1+h} : Finset ℝ).card *
            (((vertices d h a.2 ∩ vertices d h b.2).card) * 2^(diff d a.2 b.2).card))*2 := by ring
        _ ≤ (1*(2^d))*2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul le prev)
        _ = _ := by simp

def weight (h : ℝ) (a b : Point 4) := (vertices 4 h a ∩ vertices 4 h b).card

def neighbor (h : ℝ) (a b : Point 4) : Prop := a≠b ∧ 4 < weight h a b

theorem neighbor_comm (h : ℝ) (a b : Point 4) : neighbor h a b ↔ neighbor h b a := by
  simp only [neighbor,weight,Finset.inter_comm (vertices 4 h a),ne_comm]

theorem weight_eight {h : ℝ} (hh : 0<h) {a b : Point 4} (hab : a≠b) : weight h a b ≤ 8 := by
  have bound := inter_diff 4 hh a b
  have nonempty : (diff 4 a b).Nonempty := by
    by_contra! none
    apply hab
    apply coords_inj
    funext i
    by_contra h
    have mem : i ∈ diff 4 a b := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    rw [none] at mem
    exact Finset.notMem_empty _ mem
  have hp := Finset.card_pos.mpr nonempty
  have powle : 2^1 ≤ (2:ℕ)^(diff 4 a b).card := Nat.pow_le_pow_right (by decide) hp
  have both := (Nat.mul_le_mul_left (weight h a b) powle).trans bound
  change weight h a b * 2 ≤ 16 at both
  omega

theorem member_coord {d : ℕ} {x a : Point d} {h : ℝ} (hm : x∈vertices d h a) (i : Fin d) :
    coords d x i = coords d a i ∨ coords d x i = coords d a i + h := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    obtain ⟨hf,ht⟩ := Finset.mem_product.mp hm
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [coords,Fin.cons_zero,Finset.mem_insert,Finset.mem_singleton] using hf
    · simpa only [coords,Fin.cons_succ] using ih ht j

theorem neighbor_across {h : ℝ} (hh : 0<h) {a b : Point 4} {i : Fin 4}
    (neigh : neighbor h a b) (cross : coords 4 a i < coords 4 b i) :
    coords 4 b i = coords 4 a i+h ∧ ∀ j≠i, coords 4 b j = coords 4 a j := by
  have big := neigh.2
  have hm : 0 < (vertices 4 h a ∩ vertices 4 h b).card := by change 0<weight h a b; omega
  obtain ⟨x,hx⟩ := Finset.card_pos.mp hm
  obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hx
  constructor
  · rcases member_coord ha i with t|t <;> rcases member_coord hb i with u|u <;> linarith
  · intro j hj
    by_contra bad
    have two : 2 ≤ (diff 4 a b).card := Finset.one_lt_card.mpr
      ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Ne.symm bad⟩,
       i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne_of_lt cross⟩,hj⟩
    have ple : 2^2 ≤ (2:ℕ)^(diff 4 a b).card := Nat.pow_le_pow_right (by decide) two
    have bnd := (Nat.mul_le_mul_left (weight h a b) ple).trans (inter_diff 4 hh a b)
    change weight h a b*4 ≤ 16 at bnd
    omega

end
end RealCube
