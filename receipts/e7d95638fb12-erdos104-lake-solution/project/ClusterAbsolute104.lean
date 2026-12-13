import Cluster104

/-! The finite absolute triangle estimate from large-correlation sparsity.
Only deleted first-role labels are charged. -/

namespace Erdos104.Cluster
open UnitCircleNetwork UnitCircleNetwork.Spectral UnitCircleNetwork.T4.QE Finset

variable {X Y Z I : Type} {L U : Finset X} {P : Finset Y} {Q : Finset Z}
    {H : X → Y → Z → Prop} {n : ℕ}

open Classical in
noncomputable def entries (L : Finset X) (P : Finset Y) (Q : Finset Z)
    (H : X → Y → Z → Prop) : Finset (X × Y × Z) :=
  (L ×ˢ P ×ˢ Q).filter (fun e => H e.1 e.2.1 e.2.2)

theorem mem_entries {x : X} {y : Y} {z : Z} :
    (x,y,z) ∈ entries L P Q H ↔ x ∈ L ∧ y ∈ P ∧ z ∈ Q ∧ H x y z := by
  simp [entries,and_assoc]

theorem entries_eq (L : Finset X) (P : Finset Y) (Q : Finset Z) (H : X → Y → Z → Prop) :
    (entries L P Q H).card = recordCount L.toList P.toList Q.toList H := by
  classical
  unfold recordCount selected
  rw [← List.toFinset_card_of_nodup
    ((cart_nd Q.nodup_toList (cart_nd P.nodup_toList L.nodup_toList)).filter _)]
  apply card_bij (fun e _ => (e.2.2,e.2.1,e.1))
  · rintro ⟨x,y,z⟩ hx
    simp only [List.mem_toFinset,List.mem_filter,cart,List.mem_flatMap,List.mem_map,
      Prod.mk.injEq,Finset.mem_toList,decide_eq_true_eq]
    obtain ⟨hx,hy,hz,hh⟩ := mem_entries.mp hx
    exact ⟨⟨z,hz,(y,x),⟨y,hy,x,hx,rfl⟩,rfl,rfl⟩,hh⟩
  · rintro ⟨a,b,c⟩ _ ⟨x,y,z⟩ _ h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨h.2.2,h.2.1,h.1⟩
  · rintro ⟨z,y,x⟩ he
    simp only [List.mem_toFinset,List.mem_filter,cart,List.mem_flatMap,List.mem_map,
      Prod.mk.injEq,Finset.mem_toList,decide_eq_true_eq] at he
    obtain ⟨⟨_,hz,_,⟨a,hy,b,hx,rfl⟩,rfl,eq⟩,hh⟩ := he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨_,mem_entries.mpr ⟨hx,hy,hz,hh⟩,rfl⟩

theorem latin_card (L : Finset X) (P : Finset Y) (Q : Finset Z) (h : Latin H) :
    (entries L P Q H).card ≤ L.card * P.card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun e => (e.1,e.2.1))
  · rintro ⟨x,y,z⟩ he
    obtain ⟨hx,hy,_⟩ := mem_entries.mp he
    exact mem_product.mpr ⟨hx,hy⟩
  · rintro ⟨x,y,z⟩ he ⟨a,b,c⟩ hf heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl,rfl⟩ := heq
    have hz := h.z (mem_entries.mp he).2.2.2 (mem_entries.mp hf).2.2.2
    rw [hz]

theorem label_card (L : Finset X) (cap : Nonempty (Labels X n)) : L.card ≤ n := by
  obtain ⟨A⟩ := cap
  have t := card_le_card_of_injOn (s:=L) (t:=univ) A.f
    (fun x _ => mem_univ _) A.inj.injOn
  simpa using t

theorem real_abs (x : ℝ) : absQ x = |x| := by
  unfold absQ
  split
  · exact (_root_.abs_of_nonneg (by assumption)).symm
  · exact (abs_of_neg (lt_of_not_ge (by assumption))).symm

theorem abs_agg {E : Form ℝ I} {f : I → X → ℝ} {g : I → Y → ℝ} {h : I → Z → ℝ}
    (mass : E.mass=1) (hf : ∀ t x, f t x ^ 2 ≤ 1)
    (hg : ∀ t y, g t y ^ 2 ≤ 1) (hh : ∀ t z, h t z ^ 2 ≤ 1)
    (x : X) (y : Y) (z : Z) : |agg E f g h z y x| ≤ 1 := by
  have single (a : ℝ) (ha : a^2 ≤ 1) : |a| ≤ 1 := by
    simpa using sq_le_sq.mp (show a^2 ≤ (1:ℝ)^2 by simpa using ha)
  have hw (t) : |f t x * g t y * h t z| ≤ 1 := by
    rw [_root_.abs_mul,_root_.abs_mul]
    exact mul_le_one₀ (mul_le_one₀ (single _ (hf t x)) (abs_nonneg _) (single _ (hg t y)))
      (abs_nonneg _) (single _ (hh t z))
  unfold agg
  apply abs_le.mpr
  constructor
  · exact (show (-1:ℝ) = E.v (fun _ => -1) by rw [E.const,mass,mul_one]).le.trans
      (E.mono fun t => (abs_le.mp (hw t)).1)
  · exact (E.mono fun t => (abs_le.mp (hw t)).2).trans mass.le

/-- Charge deleted first-role labels, retained entries above threshold, and
the remaining test values separately. All three charges use actual records. -/
theorem sum_split [DecidableEq X] (U : Finset X) (lat : Latin H)
    (hl : L.card ≤ n) (hp : P.card ≤ n)
    (u : X → Y → Z → ℝ) (top : ∀ x y z, |u x y z| ≤ 1)
    {b : ℝ} (hb : 0 < b)
    (high : b*(entries (L \ U) P Q
      (fun x y z => H x y z ∧ b⁻¹ ≤ |u x y z|)).card < (n:ℝ)^2) :
    ∑ e ∈ entries L P Q H, |u e.1 e.2.1 e.2.2| ≤ (n:ℝ)*U.card + 2*(n:ℝ)^2/b := by
  classical
  let A := entries L P Q H
  let K := fun x y z => H x y z ∧ b⁻¹ ≤ |u x y z|
  let B := entries (L \ U) P Q K
  let w := fun e : X × Y × Z => |u e.1 e.2.1 e.2.2|
  have point (e : X × Y × Z) (he : e ∈ A) :
      w e ≤ (if e.1 ∈ U then (1:ℝ) else 0) + (if e ∈ B then (1:ℝ) else 0) + b⁻¹ := by
    obtain ⟨x,y,z⟩ := e
    obtain ⟨hx,hy,hz,hh⟩ := mem_entries.mp he
    have low : 0 ≤ b⁻¹ := inv_nonneg.mpr hb.le
    by_cases hbad : x ∈ U
    · simp only [hbad,if_true,w]
      split <;> linarith only [top x y z,low]
    simp only [hbad,if_false,zero_add,w]
    by_cases hi : b⁻¹ ≤ |u x y z|
    · have hm : (x,y,z) ∈ B := mem_entries.mpr
        ⟨mem_sdiff.mpr ⟨hx,hbad⟩,hy,hz,hh,hi⟩
      rw [if_pos hm]
      exact (top x y z).trans (le_add_of_nonneg_right low)
    · split <;> linarith only [hi]
  have da : (A.filter (fun e => e.1 ∈ U)) ⊆ entries U P Q H := by
    rintro ⟨x,y,z⟩ he
    obtain ⟨he,hu⟩ := mem_filter.mp he
    exact mem_entries.mpr ⟨hu,(mem_entries.mp he).2⟩
  have hda : ((A.filter (fun e => e.1 ∈ U)).card:ℝ) ≤ n*(U.card:ℝ) := by
    rw [mul_comm (n:ℝ)]
    exact_mod_cast (card_le_card da).trans ((latin_card U P Q lat).trans
      (Nat.mul_le_mul_left _ hp))
  have hbA : (A.filter fun e => e ∈ B) ⊆ B := fun _ he => (mem_filter.mp he).2
  have hdb : ((A.filter fun e => e ∈ B).card:ℝ) ≤ (n:ℝ)^2/b := by
    refine (Nat.cast_le.mpr (card_le_card hbA)).trans ?_
    rw [le_div_iff₀ hb,mul_comm]
    exact high.le
  have ha : (A.card:ℝ) ≤ (n:ℝ)^2 := by
    rw [_root_.sq]
    exact_mod_cast (latin_card L P Q lat).trans (Nat.mul_le_mul hl hp)
  have hdc : A.card * b⁻¹ ≤ (n:ℝ)^2/b := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right ha (inv_nonneg.mpr hb.le)
  have all := sum_le_sum point
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter] at all
  simp only [sum_const,nsmul_eq_mul,mul_one] at all
  exact (all.trans (add_le_add (add_le_add hda hdb) hdc)).trans_eq (by ring)

/-- Finite real version of V (9). For any desired accuracy b>1 we have a
fixed cutoff, independent of all labels, test weights, and the subsequent
choice of the deleted first-role set. The right hand side is ≤3n²/b as
soon as at most n/b first labels were removed. -/
theorem absolute {F : Type} [Lean.Grind.Field F] [Lean.Grind.IsCharP F 0]
    {S : Chords.RealSlice F} (closed : Chords.T3Fiber.Closed F) (big : Large F)
    (nonreal : ∃ z, ¬Grid.Real S z) {b B ξ : ℝ}
    (hb : 1 < b) (hB : 0 ≤ B) (gap : ξ < (threshold b)^2) :
    ∃ N : ℕ, ∀ {X Y Z I : Type} [DecidableEq X] {n : ℕ} {H : X → Y → Z → Prop}
      {J : Chords.Realization F H}, Table J S n → N ≤ n →
      ∀ (L : Finset X) (P : Finset Y) (Q : Finset Z) (U : Finset X)
        (T : List I) (w : I → ℝ) (hw : ∀ t, 0 ≤ w t), (Form.count T).v w = 1 →
      ∀ (f : I → X → ℝ) (g : I → Y → ℝ) (h : I → Z → ℝ),
      (∀ t x, f t x ^ 2 ≤ 1) → (∀ t y, g t y ^ 2 ≤ 1) → (∀ t z, h t z ^ 2 ≤ 1) →
      Flat (L \ U) ((Form.count T).weight w hw) f B ξ →
      (∑ e ∈ entries L P Q H, |agg ((Form.count T).weight w hw) f g h e.2.2 e.2.1 e.1|) ≤
        (n:ℝ) * U.card + 2*(n:ℝ)^2/b := by
  have hb0 := zero_lt_one.trans hb
  obtain ⟨N,small⟩ := sparse closed big nonreal hb0.le hb hB gap
  refine ⟨N,?_⟩
  intro X Y Z I inst n H J table hn L P Q U T w hw unit f g h hf hg hh flat
  let E := (Form.count T).weight w hw
  let u := fun x y z => agg E f g h z y x
  have mass : E.mass = 1 := (Form.weight_mass _ _ _).trans unit
  apply sum_split U table.lat (label_card L table.xs) (label_card P table.ys) u
    (abs_agg mass hf hg hh) hb0
  rw [entries_eq]
  refine small table hn (fun _ _ _ a => a.1) _ _ _
    (L \ U).nodup_toList P.nodup_toList Q.nodup_toList T w hw unit f g h hf hg hh ?_ ?_
  · rwa [toList_toFinset]
  · intro x y z hk
    rw [real_abs]
    exact hk.2

/-- Integrate the absolute layerwise sum instead. The chosen sign can depend
on the whole layer and is put on the second role, leaving Flat unchanged. -/
theorem layers {F : Type} [Lean.Grind.Field F] [Lean.Grind.IsCharP F 0]
    {S : Chords.RealSlice F} (closed : Chords.T3Fiber.Closed F) (big : Large F)
    (nonreal : ∃ z, ¬Grid.Real S z) {b B ξ : ℝ}
    (hb : 1 < b) (hB : 0 ≤ B) (gap : ξ < (threshold b)^2) :
    ∃ N : ℕ, ∀ {X Y Z I : Type} [DecidableEq X] {n : ℕ} {H : X → Y → Z → Prop}
      {J : Chords.Realization F H}, Table J S n → N ≤ n →
      ∀ (L : Finset X) (P : Finset Y) (Q : Finset Z) (U : Finset X)
        (T : List I) (w : I → ℝ) (hw : ∀ t, 0 ≤ w t), (Form.count T).v w = 1 →
      ∀ (f : I → X → ℝ) (g : I → Y → ℝ) (h : I → Z → ℝ),
      (∀ t x, f t x ^ 2 ≤ 1) → (∀ t y, g t y ^ 2 ≤ 1) → (∀ t z, h t z ^ 2 ≤ 1) →
      Flat (L \ U) ((Form.count T).weight w hw) f B ξ →
      ((Form.count T).weight w hw).v
        (fun t => |∑ e ∈ entries L P Q H, f t e.1 * g t e.2.1 * h t e.2.2|) ≤
        (n:ℝ) * U.card + 2*(n:ℝ)^2/b := by
  obtain ⟨N,all⟩ := absolute closed big nonreal hb hB gap
  refine ⟨N,?_⟩
  intro X Y Z I inst n H J table hn L P Q U T w hw unit f g h hf hg hh flat
  let E := (Form.count T).weight w hw
  let A := entries L P Q H
  let u := fun t => ∑ e ∈ A, f t e.1 * g t e.2.1 * h t e.2.2
  let G := fun t y => signQ (u t) * g t y
  have hg' (t y) : G t y ^ 2 ≤ 1 := by
    unfold G signQ
    split <;> simpa using hg t y
  have each (t) : |u t| = ∑ e ∈ A, f t e.1 * G t e.2.1 * h t e.2.2 := by
    rw [← real_abs,← signQ_abs]
    change signQ (u t) * (∑ e ∈ A, f t e.1 * g t e.2.1 * h t e.2.2) = _
    rw [mul_sum]
    apply sum_congr rfl
    intro e _
    unfold G
    ring
  calc
    E.v (fun t => |u t|) = ∑ e ∈ A, agg E f G h e.2.2 e.2.1 e.1 := by
      rw [show (fun t => |u t|) = _ from funext each]
      exact (flip_sum E A (fun t e => f t e.1 * G t e.2.1 * h t e.2.2)).symm
    _ ≤ _ := (sum_le_sum (fun _ _ => le_abs_self _)).trans
      (all table hn L P Q U T w hw unit f G h hf hg' hh flat)

end Erdos104.Cluster

#print axioms Erdos104.Cluster.absolute
#print axioms Erdos104.Cluster.layers
