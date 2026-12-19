import C4Stars104

/-! Deterministic paid anchors for sparse C1 contact. No independent random
sampling or degree pruning is required. -/

namespace Erdos104C4
open Finset
open scoped Classical
noncomputable section

variable {I X Y : Type*} {L : Finset I} {w : I → ℝ}

theorem mass_nn (pos : ∀ i ∈ L, 0 ≤ w i) (P : I → Prop) : 0 ≤ mass L w P :=
  sum_nonneg (fun i hi => by split_ifs; exact pos i hi; exact le_rfl)

theorem mass_or (P Q : I → Prop) :
    mass L w (fun i => P i ∨ Q i) =
    mass L w P + mass L w (fun i => Q i ∧ ¬P i) := by
  rw [mass,mass,mass,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split_ifs <;> first | rfl | simp_all

def hit (R : I → X → Y → Prop) (x : X) (A : Finset Y) (i : I) :=
  ∃ y ∈ A, R i x y

def load (L : Finset I) (w : I → ℝ) (R : I → X → Y → Prop) (A : Finset Y) (x : X) :=
  mass L w (hit R x A)

def fee (L : Finset I) (w : I → ℝ) (R : I → X → Y → Prop) (x : X) (y : Y) :=
  mass L w (fun i => R i x y)

theorem load_insert (R : I → X → Y → Prop) (A : Finset Y) (x : X) (y : Y) :
    load L w R (insert y A) x = load L w R A x +
      mass L w (fun i => R i x y ∧ ¬hit R x A i) := by
  have he : hit R x (insert y A) = fun i => hit R x A i ∨ R i x y := by
    funext i
    simp only [hit, mem_insert]
    apply propext
    constructor
    · rintro ⟨z,rfl|h,r⟩
      · exact Or.inr r
      · exact Or.inl ⟨z,h,r⟩
    · rintro (⟨z,h,r⟩ | r)
      · exact ⟨z,Or.inr h,r⟩
      · exact ⟨y,Or.inl rfl,r⟩
  rw [load,he,mass_or]
  rfl

theorem light_gain (pos : ∀ i ∈ L, 0 ≤ w i) (R : I → X → Y → Prop) (A : Finset Y)
    (x : X) (y : Y) {B T : ℝ} (small : fee L w R x y ≤ B) :
    (if load L w R A x ≤ T then mass L w (fun i => R i x y ∧ ¬hit R x A i) else 0) ≤
    min (T+B) (load L w R (insert y A) x) - min (T+B) (load L w R A x) := by
  rw [load_insert]
  have mt := mass_mono pos (P:=fun i => R i x y ∧ ¬hit R x A i)
    (Q:=fun i => R i x y) (fun _ _ h => h.1)
  have h0 : 0 ≤ mass L w (fun i => R i x y ∧ ¬hit R x A i) := mass_nn pos _
  split_ifs with h
  · rw [min_eq_right (add_le_add h (mt.trans small))]
    exact le_sub_iff_add_le.mpr ((add_le_add le_rfl (min_le_right _ _)).trans_eq (add_comm _ _))
  · exact sub_nonneg.mpr (min_le_min le_rfl (le_add_of_nonneg_right h0))

theorem mass_card (pos : ∀ i ∈ L, 0 ≤ w i)
    (Y₀ : Finset Y) (R : I → Y → Prop) (Q : I → Prop)
    {A : ℝ} (h : ∀ i ∈ L, Q i → ((Y₀.filter (R i)).card : ℝ) ≤ A) :
    ∑ y ∈ Y₀, mass L w (fun i => R i y ∧ Q i) ≤ A * mass L w Q := by
  rw [mass,mul_sum]
  simp only [mass]
  rw [sum_comm]
  refine sum_le_sum ?_
  intro i hi
  by_cases e : Q i
  · simp only [e, and_true, if_true]
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (h i hi e) (pos _ hi)
  · simp [e]

theorem split_hit (R : I → X → Y → Prop) (x : X) (y : Y) (A : Finset Y) :
    fee L w R x y =
      mass L w (fun i => R i x y ∧ hit R x A i) +
      mass L w (fun i => R i x y ∧ ¬hit R x A i) := by
  rw [fee,mass,mass,mass,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases e : hit R x A i <;> simp [e]

theorem paid_anchors (pos : ∀ i ∈ L, 0 ≤ w i)
    (X₀ : Finset X) (Y₀ : Finset Y) (R : I → X → Y → Prop)
    {B T s c : ℝ} (hB : 0 ≤ B) (hT : 0 ≤ T) (hs : 0 ≤ s) (hc : 0 ≤ c)
    (small : ∀ x ∈ X₀, ∀ y ∈ Y₀, fee L w R x y ≤ B)
    (sparse : ∀ x ∈ X₀, ∀ i ∈ L, ((Y₀.filter (R i x)).card : ℝ) ≤ s) :
    ∃ A ⊆ Y₀, c * A.card ≤ X₀.card * (T+B) ∧
      ∑ x ∈ X₀, ∑ y ∈ Y₀,
        (if load L w R A x ≤ T then fee L w R x y else 0) ≤
          X₀.card * (s*T) + Y₀.card * c := by
  let G (A : Finset Y) (x : X) := min (T+B) (load L w R A x)
  let score (A : Finset Y) := (∑ x ∈ X₀, G A x) - c*A.card
  obtain ⟨A,hA,hmax⟩ := Y₀.powerset.exists_max_image score
    ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  have sub := mem_powerset.mp hA
  refine ⟨A,sub,?_,?_⟩
  · have h0 : 0 ≤ score ∅ := by
      simp only [score,card_empty,Nat.cast_zero,mul_zero,sub_zero]
      exact sum_nonneg (fun _ _ => le_min (add_nonneg hT hB) (mass_nn pos _))
    have a := sub_nonneg.mp (h0.trans (hmax ∅ (mem_powerset.mpr (empty_subset _))))
    refine a.trans ?_
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum
      (s:=X₀) (f:=G A) (g:=fun _ => T+B) (fun _ _ => min_le_left _ _)
  let cold (x : X) (y : Y) :=
    if load L w R A x ≤ T then mass L w (fun i => R i x y ∧ ¬hit R x A i) else 0
  have low (x) (hx : x ∈ X₀) :
      ∑ y ∈ Y₀, (if load L w R A x ≤ T then fee L w R x y else 0) ≤
        s*T + ∑ y ∈ Y₀, cold x y := by
    by_cases e : load L w R A x ≤ T
    · simp only [e, if_true, cold]
      simp_rw [fun y => split_hit (L:=L) (w:=w) R x y A]
      rw [sum_add_distrib]
      exact add_le_add_left ((mass_card pos Y₀ (fun i => R i x) (hit R x A)
        (fun i hi _ => sparse x hx i hi)).trans (mul_le_mul_of_nonneg_left e hs)) _
    · simp [cold,e,mul_nonneg hs hT]
  have up (y) (hy : y ∈ Y₀) : ∑ x ∈ X₀, cold x y ≤ c := by
    refine (sum_le_sum (s:=X₀) (g:=fun x => G (insert y A) x - G A x)
      (fun x hx => light_gain pos R A x y (small x hx y hy))).trans ?_
    rw [sum_sub_distrib]
    have k := hmax (insert y A) (mem_powerset.mpr (insert_subset hy sub))
    have r : ((insert y A).card:ℝ) ≤ A.card + (1:ℝ) := by
      exact_mod_cast card_insert_le y A
    have t := mul_le_mul_of_nonneg_left r hc
    dsimp only [score] at k
    linarith only [k,t]
  refine (sum_le_sum low).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_comm]
  apply add_le_add_right
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum up

def flip (R : I → X → Y → Prop) (i : I) (y : Y) (x : X) := R i x y

def both (L : Finset I) (w : I → ℝ) (R : I → X → Y → Prop) (A : Finset Y)
    (E : Finset X) (T : ℝ) (p : X × Y) :=
  T < load L w R A p.1 ∧ T < load L w (flip R) E p.2 ∧ ∃ i ∈ L, R i p.1 p.2

def total (L : Finset I) (w : I → ℝ) (X₀ : Finset X) (Y₀ : Finset Y)
    (R : I → X → Y → Prop) :=
  ∑ x ∈ X₀, ∑ y ∈ Y₀, fee L w R x y

theorem charge_side (pos : ∀ i ∈ L, 0 ≤ w i)
    (X₀ : Finset X) (Y₀ : Finset Y) (R : I → X → Y → Prop)
    {B : ℝ} (hB : 0 < B) {d n : ℕ} (hd : 0<d) (hn : 0<n)
    (hX : X₀.card ≤ n) (hY : Y₀.card ≤ n)
    (small : ∀ x ∈ X₀, ∀ y ∈ Y₀, fee L w R x y ≤ B)
    (sparse : ∀ x ∈ X₀, ∀ i ∈ L, d^2 * (Y₀.filter (R i x)).card ≤ n) :
    ∃ A ⊆ Y₀, A.card ≤ d^2 ∧
      d * (∑ x ∈ X₀, ∑ y ∈ Y₀,
        if load L w R A x ≤ d*B then fee L w R x y else 0) ≤
          3 * (n:ℝ)^2 * B := by
  have d0 : (0:ℝ) < d := by exact_mod_cast hd
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  let s := (n:ℝ)/d^2
  let c := (2*(n:ℝ)*B)/d
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hs' (x) (hx : x ∈ X₀) (i) (hi : i ∈ L) :
      ((Y₀.filter (R i x)).card : ℝ) ≤ s := by
    apply (le_div_iff₀ (by positivity : (0:ℝ) < (d:ℝ)^2)).mpr
    rw [mul_comm]
    exact_mod_cast sparse x hx i hi
  have hX' : (X₀.card : ℝ) ≤ n := by exact_mod_cast hX
  have hY' : (Y₀.card : ℝ) ≤ n := by exact_mod_cast hY
  obtain ⟨A,hA,j,k⟩ := paid_anchors pos X₀ Y₀ R hB.le
    (show (0:ℝ) ≤ d*B by positivity) hs hc.le small hs'
  refine ⟨A,hA,?_,?_⟩
  · have r : c * (A.card:ℝ) ≤ c * (d:ℝ)^2 := by
      calc
        _ ≤ (n:ℝ)*(d*B+B) := j.trans (mul_le_mul_of_nonneg_right hX' (by positivity))
        _ ≤ (n:ℝ)*(d*B+d*B) := mul_le_mul_of_nonneg_left
          (add_le_add_right (le_mul_of_one_le_left hB.le d1) _) n0.le
        _ = _ := by
          rw [pow_two,← mul_assoc,show c*(d:ℝ)=2*n*B from div_mul_cancel₀ _ d0.ne']
          ring
    exact_mod_cast le_of_mul_le_mul_left r hc
  · apply (mul_le_mul_of_nonneg_left k d0.le).trans
    refine (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right hX' (show 0 ≤ s*(d*B) by positivity))
      (mul_le_mul_of_nonneg_right hY' hc.le)) d0.le).trans_eq ?_
    calc
      _ = (d^2*s : ℝ)*n*B + n*(c*d) := by ring
      _ = _ := by
        rw [show (d:ℝ)^2*s=n from mul_div_cancel₀ _ (pow_ne_zero 2 d0.ne'),
          show c*(d:ℝ)=2*n*B from div_mul_cancel₀ _ d0.ne']
        ring

theorem sparse_fee {X Y : Type} (pos : ∀ i ∈ L, 0 ≤ w i)
    (X₀ : Finset X) (Y₀ : Finset Y) (R : I → X → Y → Prop)
    {B : ℝ} (hB : 0 < B) {d n m : ℕ} (hd : 0<d) (hn : 0<n)
    (hX : X₀.card ≤ n) (hY : Y₀.card ≤ n)
    (small : ∀ x ∈ X₀, ∀ y ∈ Y₀, fee L w R x y ≤ B)
    (sparse : ∀ x ∈ X₀, ∀ i ∈ L, d^2 * (Y₀.filter (R i x)).card ≤ n)
    (other : ∀ y ∈ Y₀, ∀ i ∈ L, d^2 * (X₀.filter (flip R i y)).card ≤ n)
    (trap : ∀ A ⊆ Y₀, A.card ≤ d^2 → ∀ E ⊆ X₀, E.card ≤ d^2 →
      UnitCircleNetwork.AtMost (both L w R A E (d*B)) m) :
    d * total L w X₀ Y₀ R ≤ 6*(n:ℝ)^2*B + d*m*B := by
  obtain ⟨A,hA,ca,ba⟩ := charge_side pos X₀ Y₀ R hB hd hn hX hY small sparse
  obtain ⟨E,hE,ce,be⟩ := charge_side pos Y₀ X₀ (flip R) hB hd hn hY hX
    (fun y hy x hx => small x hx y hy) other
  let P := both L w R A E (d*B)
  have cm := atMost_finset (trap A hA ca E hE ce) ((X₀ ×ˢ Y₀).filter P)
    (fun _ k => (mem_filter.mp k).2)
  have c : (∑ x ∈ X₀, ∑ y ∈ Y₀, if P (x,y) then B else 0) ≤ m*B := by
    have t := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr cm) hB.le
    simpa only [← nsmul_eq_mul, ←sum_const,sum_filter,sum_product] using t
  have pt (x) (hx : x ∈ X₀) (y) (hy : y ∈ Y₀) : fee L w R x y ≤
      (if load L w R A x ≤ d*B then fee L w R x y else 0) +
      (if load L w (flip R) E y ≤ d*B then fee L w (flip R) y x else 0) +
      (if P (x,y) then B else 0) := by
    have hp : 0 ≤ fee L w R x y := mass_nn pos _
    have hq : fee L w (flip R) y x = fee L w R x y := rfl
    rw [hq]
    by_cases h : ∃ i ∈ L, R i x y
    · have f : d*B < load L w R A x → d*B < load L w (flip R) E y → P (x,y) :=
        fun a b => ⟨a,b,h⟩
      have k := small x hx y hy
      split_ifs <;> first | linarith only [hp,k,hB] | exact False.elim (by grind)
    · have z : fee L w R x y = 0 :=
        sum_eq_zero (fun i hi => if_neg (fun k => h ⟨i,hi,k⟩))
      rw [z]
      split_ifs <;> linarith only [hB]
  have cost := sum_le_sum (s:=X₀) (fun x hx => sum_le_sum (s:=Y₀) (pt x hx))
  simp only [sum_add_distrib] at cost
  rw [sum_comm] at be
  apply (mul_le_mul_of_nonneg_left cost (show (0:ℝ) ≤ d by positivity)).trans
  have price := mul_le_mul_of_nonneg_left c (show (0:ℝ) ≤ d by positivity)
  linarith only [ba,be,price]

/-- A single anchor degree and layer sparsity threshold suffice.
The width scale B may already include the absolute contact constant. -/
theorem sparse_limit {e : ℝ} (he : 0 < e) :
    ∃ d : ℕ, 0 < d ∧ ∀ {t M : ℕ}, 0 < t → ∃ N : ℕ,
      ∀ {X Y : Type} {I : Type*} {L : Finset I} {w : I → ℝ}
      (X₀ : Finset X) (Y₀ : Finset Y) (R : I → X → Y → Prop)
      {B : ℝ} {n : ℕ}, 0 < B → 0 < n → N ≤ n → X₀.card ≤ n → Y₀.card ≤ n →
      (∀ i ∈ L, 0 ≤ w i) →
      (∀ x ∈ X₀, ∀ y ∈ Y₀, fee L w R x y ≤ B) →
      (∀ x ∈ X₀, ∀ i ∈ L, d^2 * (Y₀.filter (R i x)).card ≤ n) →
      (∀ y ∈ Y₀, ∀ i ∈ L, d^2 * (X₀.filter (flip R i y)).card ≤ n) →
      (∀ A ⊆ Y₀, A.card ≤ d^2 → ∀ E ⊆ X₀, E.card ≤ d^2 →
        ∃ m : ℕ, UnitCircleNetwork.AtMost (both L w R A E (d*B)) m ∧
          m^t*n ≤ M^t*(n^2)^t) →
      total L w X₀ Y₀ R ≤ e * n^2 * B := by
  obtain ⟨d,large⟩ := exists_nat_gt (12/e)
  have d0 : (0:ℝ) < d := lt_trans (by positivity) large
  have hd := Nat.cast_pos.mp d0
  refine ⟨d,hd,?_⟩
  intro t M ht
  obtain ⟨N,hN⟩ := powerSmall ht M (show 0 < e/2 by positivity)
  refine ⟨N,?_⟩
  intro X Y I L w X₀ Y₀ R B n hb hn big hX hY pos small sparse other trap
  let m := Nat.floor (e/2 * (n:ℝ)^2)
  have g (A) (a : A ⊆ Y₀) (c : A.card ≤ d^2) (E) (b : E ⊆ X₀) (f : E.card ≤ d^2) :
      UnitCircleNetwork.AtMost (both L w R A E (d*B)) m := by
    obtain ⟨q,h,l⟩ := trap A a c E b f
    apply h.increase
    have smallq := hN hn big l
    rw [Nat.cast_pow] at smallq
    exact Nat.le_floor smallq
  have cm : (m:ℝ) ≤ e/2 * (n:ℝ)^2 := Nat.floor_le (by positivity)
  have c : (6:ℝ) ≤ d * (e/2) := by linarith only [(div_lt_iff₀ he).mp large]
  apply le_of_mul_le_mul_left _ d0
  refine (sparse_fee pos X₀ Y₀ R hb hd hn hX hY small sparse other g).trans ?_
  refine (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c (by positivity :
      0 ≤ (n:ℝ)^2)) hb.le)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cm d0.le) hb.le)).trans_eq ?_
  ring

end
end Erdos104C4
