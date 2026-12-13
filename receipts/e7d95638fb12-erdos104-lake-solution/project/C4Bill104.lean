import C4Contact104
import C4Cusp104

/-! C4 assembly on an actual three-role table. -/

namespace Erdos104C4
open Finset Erdos104.OrderDet UnitCircleNetwork
open UnitCircleNetwork.Chords UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
open UnitCircleNetwork.T4.QE.Velocity UnitCircleNetwork.T4.QE.Packets

noncomputable section
open scoped Classical

variable {K F X Y Z : Type} [Field K] [Field F] [CharZero F] {A : Subring K}
    {P I : Type*} {S : Finset P} {v : P → LocalOrder K} {B : ℝ}
    {L : Finset I} {w : I → ℝ} {sl : RealSlice F} {H : X → Y → Z → Prop}
    {J : Realization F H} {n : ℕ}
    {s : Steps L w S B} {ev : A →+* F} {R : I → Y → Z → Prop}
    {U : Finset X} {V : Finset Y} {W : Finset Z}

def bill (L : Finset I) (w : I → ℝ) (U : Finset X) (V : Finset Y) (W : Finset Z)
    (E : I → X → Y → Z → Prop) :=
  ∑ x ∈ U, ∑ y ∈ V, ∑ z ∈ W, mass L w (fun i => E i x y z)

abbrev turn (E : I → X → Y → Z → Prop) :=
  fun i y z x => E i x y z

def proj (E : I → X → Y → Z → Prop) :=
  fun i y z => ∃ x, E i x y z

theorem bill_turn (E : I → X → Y → Z → Prop) :
    bill L w U V W E = bill L w V W U (turn E) := by
  rw [bill,bill,sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_comm]

variable {E G : I → X → Y → Z → Prop}

theorem bill_mono (pos : ∀ i ∈ L, 0 ≤ w i) (sub : ∀ i ∈ L, ∀ x y z, E i x y z → G i x y z) :
    bill L w U V W E ≤ bill L w U V W G :=
  sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun z _ =>
    mass_mono pos (fun i hi h => sub i hi x y z h)

theorem bill_or (pos : ∀ i ∈ L, 0 ≤ w i) :
    bill L w U V W (fun i x y z => E i x y z ∨ G i x y z) ≤
    bill L w U V W E + bill L w U V W G := by
  simp only [bill,←sum_add_distrib]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun z _ => ?_
  rw [mass_or (fun i => E i x y z) (fun i => G i x y z)]
  exact add_le_add_right (mass_mono pos fun _ _ h => h.1) _

theorem bill_any {D : Type} [Fintype D] (pos : ∀ i ∈ L, 0 ≤ w i)
    (T : D → I → X → Y → Z → Prop) :
    bill L w U V W (fun i x y z => ∃ j, T j i x y z) ≤
      ∑ j, bill L w U V W (T j) := by
  have h (t : Finset D) :
      bill L w U V W (fun i x y z => ∃ j ∈ t, T j i x y z) ≤
      ∑ j ∈ t, bill L w U V W (T j) := by
    induction t using Finset.induction_on with
    | empty => simp [bill,mass]
    | @insert j t hj ih =>
      rw [sum_insert hj]
      refine (bill_mono pos ?_).trans ((bill_or (E:=T j)
        (G:=fun i x y z => ∃ a ∈ t, T a i x y z) pos).trans (add_le_add_right ih _))
      intro i _ x y z
      rintro ⟨a,ha,r⟩
      rcases mem_insert.mp ha with rfl|h
      · exact Or.inl r
      · exact Or.inr ⟨a,h,r⟩
  simpa using h univ

theorem bill_star (E : I → X → Y → Z → Prop) :
    bill L w U V W E = ∑ i ∈ L, w i * ∑ x ∈ U,
      (((V ×ˢ W).filter (fun a => E i x a.1 a.2)).card : ℝ) := by
  simp only [bill,mass,← sum_boole, sum_product,mul_sum,mul_ite,mul_one,mul_zero]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro x _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_comm]

theorem bill_pair (lat : Latin H) (pos : ∀ i ∈ L, 0 ≤ w i)
    (ok : ∀ i ∈ L, ∀ x y z, E i x y z → H x y z) :
    bill L w U V W E ≤ total L w V W (proj E) := by
  rw [bill_turn,bill,total]
  refine sum_le_sum fun y _ => sum_le_sum fun z _ => ?_
  by_cases a : ∃ t, H t y z
  · obtain ⟨t,ht⟩ := a
    have g (x) (_ : x ∈ U) : mass L w (fun i => turn E i y z x) ≤
        if x=t then fee L w (proj E) y z else 0 := by
      by_cases e : x=t
      · rw [if_pos e]
        exact mass_mono pos (fun _ _ h => ⟨x,h⟩)
      · rw [if_neg e]
        exact le_of_eq (sum_eq_zero fun i hi =>
          if_neg fun h => e (lat.x (ok _ hi _ _ _ h) ht))
    apply (sum_le_sum g).trans
    rw [sum_ite_eq']
    split_ifs
    · exact le_rfl
    · exact mass_nn pos _
  · apply le_trans _ (mass_nn pos _)
    exact le_of_eq (sum_eq_zero fun x _ => sum_eq_zero fun i hi =>
      if_neg fun h => a ⟨x,ok _ hi _ _ _ h⟩)

theorem FewNeighbors.weak {d t : ℕ} (sp : FewNeighbors L V W R d n) (h : t ≤ d)
    {T : I → Y → Z → Prop} (sub : ∀ i ∈ L, ∀ y z, T i y z → R i y z) :
    FewNeighbors L V W T t n := by
  have u := Nat.pow_le_pow_left h 2
  constructor
  · exact fun y hy i hi => (Nat.mul_le_mul u
      (card_le_card (show W.filter (T i y) ⊆ W.filter (R i y) from
        fun z h => mem_filter.mpr ((mem_filter.mp h).imp_right (sub i hi y z))))).trans (sp.1 y hy i hi)
  · exact fun z hz i hi => (Nat.mul_le_mul u
      (card_le_card (show V.filter (flip T i z) ⊆ V.filter (flip R i z) from
        fun y h => mem_filter.mpr ((mem_filter.mp h).imp_right (sub i hi y z))))).trans (sp.2 z hz i hi)

theorem FewNeighbors.rev {d : ℕ} (sp : FewNeighbors L V W R d n) :
    FewNeighbors L W V (flip R) d n := ⟨sp.2,sp.1⟩

theorem bill_damage_left {d : ℕ} (pos : ∀ i ∈ L, 0 ≤ w i) (hV : V.card ≤ n)
    (sp : FewNeighbors L V W R d n) {O : I → Y → Prop}
    (bad : ∀ i ∈ L, ∀ y z, R i y z → O i y)
    (hB : 0 ≤ B) (cost : ∀ y, mass L w (fun i => O i y) ≤ B) :
    (d:ℝ)^2 * total L w V W R ≤ (n:ℝ)^2*B := by
  have k (y) (hy : y ∈ V) : (d:ℝ)^2 * ∑ z ∈ W, fee L w R y z ≤ n*B := by
    have g (z) (_ : z ∈ W) : fee L w R y z ≤
        mass L w (fun i => R i y z ∧ O i y) :=
      mass_mono pos (fun i hi h => ⟨h,bad _ hi y z h⟩)
    apply (mul_le_mul_of_nonneg_left (sum_le_sum g) (sq_nonneg (d:ℝ))).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (cost y) (Nat.cast_nonneg n))
    simp only [mass]
    rw [sum_comm,mul_sum,mul_sum]
    refine sum_le_sum ?_
    intro i hi
    by_cases e : O i y
    · simp only [e,and_true,if_true]
      rw [←sum_filter,sum_const,nsmul_eq_mul,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast sp.1 y hy i hi) (pos i hi)
    · simp [e]
  rw [total,mul_sum]
  refine (sum_le_sum k).trans ?_
  rw [sum_const,nsmul_eq_mul,pow_two, mul_assoc (n:ℝ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hV) (by positivity)

theorem total_swap (R : I → Y → Z → Prop) :
    total L w V W R = total L w W V (flip R) := by
  rw [total,sum_comm]
  rfl

theorem proj_active (ok : ∀ i ∈ L, ∀ x y z, E i x y z → H x y z) :
    active L H (proj E) := by
  rintro i hi y z ⟨x,hx⟩
  exact ⟨x,ok i hi x y z hx⟩

/-- A gate contains each charged pair at the original and half depths. -/
structure Gates (L : Finset I) (U : Finset X) (V : Finset Y) (W : Finset Z) (d n : ℕ) where
  qr : I → Y → Z → Prop
  rp : I → Z → X → Prop
  pq : I → X → Y → Prop
  capQ : FewNeighbors L V W qr d n
  capR : FewNeighbors L W U rp d n
  capP : FewNeighbors L U V pq d n

theorem bill_cap {e b : ℝ} (pos : ∀ i ∈ L, 0 ≤ w i)
    (g : bill L w U V W E ≤ e) (j : bill L w U V W G ≤ b) :
    bill L w U V W (fun i x y z => E i x y z ∨ G i x y z) ≤ e+b :=
  (bill_or pos).trans (add_le_add g j)

theorem scaled_damage {d : ℕ} {C : ℝ}
    (hd : 0 < d) (budget : C ≤ (d:ℝ)^2 * B) {a : ℝ}
    (h : (d:ℝ)^2 * a ≤ (n:ℝ)^2*C) : a ≤ (n:ℝ)^2*B := by
  have d0 : (0:ℝ) < d := by exact_mod_cast hd
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (d:ℝ)^2 by positivity)
  refine h.trans ((mul_le_mul_of_nonneg_left budget (sq_nonneg (n:ℝ))).trans_eq ?_)
  ring

theorem activeBill {e : ℝ}
    (lat : Latin H) (pos : ∀ i ∈ L, 0 ≤ w i) (ok : ∀ i ∈ L, ∀ x y z, E i x y z → H x y z)
    (cap : total L w V W (proj E) ≤ e) :
    bill L w U V W E ≤ e := (bill_pair lat pos ok).trans cap

theorem activeStars {F : Type} [Lean.Grind.Field F] [Lean.Grind.IsCharP F 0]
    {S : RealSlice F} (D : Grid.Split S) (big : Large F) {e : ℝ} (he : 0 < e) :
    ∃ k₀ N₀ : ℕ, ∀ {k : ℕ}, k₀ ≤ k →
      ∀ {X Y Z : Type} {H : X → Y → Z → Prop} {J : Realization F H} {n : ℕ},
      N₀ ≤ n → Table J S n → D2.Off J →
      ∀ {I : Type*} {L : Finset I} {w : I → ℝ}, (∀ i ∈ L, 0 ≤ w i) →
      ∀ (U : Finset X) (V : Finset Y) (W : Finset Z) (R : I → X → Y → Z → Prop),
        (∀ i ∈ L, ∀ x y z, R i x y z → H x y z) →
        ∀ {B : ℝ}, 0 ≤ B →
        (∀ x, mass L w (fun i => ∃ y z, R i x y z) ≤ B) →
        (∀ x a b c, ¬D2.ordered J (x,a,b,c) →
          (k:ℝ) * mass L w (fun i => R i x a.1 a.2 ∧ R i x b.1 b.2 ∧ R i x c.1 c.2) ≤ B) →
        bill L w U V W R ≤ e * n^2 * B := by
  obtain ⟨k₀,N₀,p⟩ := rare_stars D big he
  refine ⟨k₀,N₀,?_⟩
  intro k hk X Y Z H J n hn t o I L w pos U V W R ok B hB support fee
  rw [bill_star]
  apply p hk hn t o L w pos U _ _ hB
  · intro x _
    apply le_trans _ (support x)
    apply mass_mono pos
    rintro i _ ⟨⟨y,z⟩,h⟩
    exact ⟨y,z,(mem_filter.mp h).2⟩
  · rintro x _ ⟨a,b,c⟩ h
    apply le_trans _ (fee x a b c h)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    refine mass_mono pos ?_
    intro i _ h
    obtain ⟨a,b,c⟩ := mem_triples.mp h
    exact ⟨(mem_filter.mp a).2,(mem_filter.mp b).2,(mem_filter.mp c).2⟩
  · exact fun x _ i hi a ha => ok i hi x a.1 a.2 (mem_filter.mp ha).2

end
end Erdos104C4

#print axioms Erdos104C4.activeStars
