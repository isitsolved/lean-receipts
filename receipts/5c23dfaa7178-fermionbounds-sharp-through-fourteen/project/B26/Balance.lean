import B26.Paired

/-!
A trace inequality for real quadratic forms. We only ever need vectors
supported on one or two coordinates. No diagonalization is necessary.
-/
namespace B26.Balance
open Finset
noncomputable section

private theorem root {a b : ℝ} (ha : 0 < a) (hb : b < 0) (g : ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧ a*t^2 + g*t + b = 0 := by
  have h : g^2 ≤ g^2 - 4*a*b := by nlinarith [mul_neg_of_pos_of_neg ha hb]
  have e := Real.sq_sqrt ((sq_nonneg g).trans h)
  refine ⟨(-g+Real.sqrt (g^2-4*a*b))/(2*a), div_nonneg ?_ (by positivity), ?_⟩
  · have hx := Real.sqrt_le_sqrt h
    rw [Real.sqrt_sq_eq_abs] at hx
    linarith [le_abs_self g]
  · field_simp
    rw [show 4*a = a*4 by ring] at e
    linarith

private theorem slope {a b x y g h : ℝ} (ha : 0 < a) (hb : b < 0)
    (he : ∀ t : ℝ, a*t^2 + g*t + b = 0 → x*t^2 + h*t + y ≤ 0) :
    y ≤ x/a*b := by
  have hx : x/a*a = x := div_mul_cancel₀ _ ha.ne'
  rcases le_total 0 (h - x/a*g) with hm | hm
  · obtain ⟨t,ht,ht'⟩ := root ha hb g
    have step := congrArg (fun s => x/a*s) ht'
    linarith [he t ht', mul_nonneg hm ht, congrArg (fun r => r*t^2) hx]
  · obtain ⟨t,ht,ht'⟩ := root ha hb (-g)
    have step := congrArg (fun s => x/a*s) ht'
    linarith [he (-t) (by linarith), mul_nonpos_of_nonpos_of_nonneg hm ht,
      congrArg (fun r => r*t^2) hx]

variable {ι : Type*} [Fintype ι]
/-- If a trace-zero diagonal d and the associated restrictions to coordinate
planes have the prescribed sign implication, the same holds for the trace. -/
theorem trace_le (d q : ι → ℝ) (hd : ∑ i, d i = 0)
    (hz : ∀ i, d i = 0 → q i ≤ 0)
    (hp : ∀ i j, i ≠ j → ∃ g h : ℝ, ∀ t : ℝ,
      d i*t^2 + g*t + d j = 0 → q i*t^2 + h*t + q j ≤ 0) :
    ∑ i, q i ≤ 0 := by
  classical
  by_cases h : (univ.filter (fun i => 0 < d i)).Nonempty
  · obtain ⟨i,hi,hmax⟩ := exists_max_image _ (fun i => q i/d i) h
    have hi' := (mem_filter.mp hi).2
    have aux : ∀ j, q j ≤ q i/d i*d j := by
      intro j
      rcases lt_trichotomy (d j) 0 with hn | hn | hn
      · have hne : i ≠ j := fun e => by subst j; linarith
        obtain ⟨g,k,he⟩ := hp i j hne
        exact slope hi' hn he
      · simpa [hn] using hz j hn
      · exact (div_le_iff₀ hn).mp (hmax j (mem_filter.mpr ⟨mem_univ j,hn⟩))
    exact (sum_le_sum (s := univ) fun j _ => aux j).trans_eq (by rw [← mul_sum,hd,mul_zero])
  · have hneg : ∀ i, d i ≤ 0 := fun i => le_of_not_gt fun hi =>
      h ⟨i,mem_filter.mpr ⟨mem_univ i,hi⟩⟩
    apply sum_nonpos
    intro i _
    apply hz
    by_contra e
    have hh := sum_lt_sum (s := univ) (f := d) (g := fun _ => (0:ℝ))
      (fun j _ => hneg j) ⟨i,mem_univ i,lt_of_le_of_ne (hneg i) e⟩
    simp [hd] at hh

variable [DecidableEq ι]
def unitVec (i : ι) : ι → ℝ := fun j => if i = j then 1 else 0

def IsQuad (f : (ι → ℝ) → ℝ) :=
  ∀ i j, i ≠ j → ∃ b : ℝ, ∀ t : ℝ, f (t • unitVec i + unitVec j) =
    f (unitVec i)*t^2 + b*t + f (unitVec j)

def len (e : ι → ℝ) := ∑ i, (e i)^2

@[simp] lemma len_unit (i : ι) : len (unitVec i) = 1 := by
  simp [len,unitVec,ite_pow]

lemma len_quad : IsQuad (len (ι := ι)) := by
  intro i j hij
  refine ⟨0,fun t => ?_⟩
  rw [len_unit, len_unit]
  have he (k : ι) : ((t • unitVec i + unitVec j) k)^2 =
      (if i = k then t^2 else 0) + (if j = k then 1 else 0) := by
    by_cases h : i = k
    · subst k; simp [unitVec,hij.symm]
    · by_cases h' : j = k <;> simp [unitVec,h,h']
  unfold len
  simp_rw [he]
  simp [sum_add_distrib]

private lemma support_line {u y z t C Y : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hC : 0 ≤ C) (hu : u^2 ≤ C*y*z) :
    2*u*t*Y - t^2*y - C*Y^2*z ≤ 0 := by
  rcases hy.eq_or_lt with h|h
  · have e : u=0 := by rw [← h,mul_zero,zero_mul] at hu; nlinarith
    rw [e,← h]
    simpa using (mul_nonneg (mul_nonneg hC (sq_nonneg Y)) hz)
  · apply le_of_mul_le_mul_left _ h
    linarith [sq_nonneg (u*Y - t*y),mul_le_mul_of_nonneg_right hu (sq_nonneg Y)]

/-- Average a bound which is initially only known on directions with
exactly the mean first quadratic form. -/
theorem balanced (x y z u : (ι → ℝ) → ℝ) {μ C : ℝ} (hC : 0 ≤ C)
    (hx : IsQuad x) (hy : IsQuad y) (hz : IsQuad z) (hu : IsQuad u)
    (hy0 : ∀ e, 0 ≤ y e) (hz0 : ∀ e, 0 ≤ z e)
    (hm : ∑ i, x (unitVec i) = (Fintype.card ι:ℝ) * μ)
    (hY : 0 < ∑ i, y (unitVec i))
    (hloc : ∀ e, x e = μ * len e → u e ^ 2 ≤ C * y e * z e) :
    (∑ i, u (unitVec i))^2 ≤ C * (∑ i, y (unitVec i)) * ∑ i, z (unitVec i) := by
  let T := ∑ i, u (unitVec i)
  let Y := ∑ i, y (unitVec i)
  let D := fun e => x e - μ * len e
  let Q := fun e => 2*u e*T*Y - T^2*y e - C*Y^2*z e
  have hq : ∀ e, D e = 0 → Q e ≤ 0 := fun e h =>
    support_line (hy0 e) (hz0 e) hC (hloc e (sub_eq_zero.mp h))
  have hd : ∑ i, D (unitVec i) = 0 := by simp [D,sum_sub_distrib,hm]
  have hp : ∀ i j : ι, i ≠ j → ∃ g h : ℝ, ∀ t : ℝ,
      D (unitVec i)*t^2 + g*t + D (unitVec j) = 0 →
      Q (unitVec i)*t^2 + h*t + Q (unitVec j) ≤ 0 := by
    intro i j hij
    obtain ⟨b1,e1⟩ := hx i j hij
    obtain ⟨b2,e2⟩ := hy i j hij
    obtain ⟨b3,e3⟩ := hz i j hij
    obtain ⟨b4,e4⟩ := hu i j hij
    obtain ⟨b5,e5⟩ := len_quad i j hij
    refine ⟨b1-μ*b5,2*b4*T*Y-T^2*b2-C*Y^2*b3,?_⟩
    intro t ht
    have H : D (t • unitVec i + unitVec j) = 0 := by
      unfold D at ht ⊢
      rw [e1,e5]
      linarith only [ht]
    have I := hq _ H
    unfold Q at I ⊢
    rw [e2,e3,e4] at I
    linarith only [I]
  have H := trace_le _ _ hd (fun i => hq (unitVec i)) hp
  unfold Q at H
  simp only [sum_sub_distrib, ← sum_mul, ← mul_sum] at H
  apply le_of_mul_le_mul_left _ hY
  unfold T Y at H
  linarith only [H]

end
end B26.Balance
