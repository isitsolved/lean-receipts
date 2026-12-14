import SupportGroup8Endpoint

/-! §7. Rotation covariance detected by the root divisor of a
polynomial, including the simple zero at the origin. -/
noncomputable section
open Polynomial
namespace Trinomial.LabelSupport
variable {K : Type*} [Field K] {P D : K[X]} {w : K} {r : ℕ}

theorem rotation_of_multiplicity [IsAlgClosed K] (hw : w ≠ 0)
    (hz : rootMultiplicity 0 P = 1)
    (hm : ∀ t, rootMultiplicity (w*t) P = rootMultiplicity t P) :
    P.comp (C w * X) = C w * P := by
  classical
  let T := P.comp (C w * X)
  have hr : T.roots = P.roots := by
    apply Multiset.ext.mpr
    intro t
    rw [count_roots,count_roots]
    simpa only [map_zero,add_zero,T,hm] using
      rootMultiplicity_comp_C_mul_X_add_C P w 0 t (isUnit_iff_ne_zero.mpr hw)
  have hp : P ≠ 0 := by
    rintro rfl
    simp at hz
  have hs : C P.leadingCoeff * T = C T.leadingCoeff * P := by
    have ha := (IsAlgClosed.splits T).eq_prod_roots
    rw [hr] at ha
    calc
      _ = C P.leadingCoeff * (C T.leadingCoeff *
          (P.roots.map (fun x => X - C x)).prod) := congrArg (C P.leadingCoeff * ·) ha
      _ = _ := by
        rw [mul_left_comm]
        exact congrArg (C T.leadingCoeff * ·) (IsAlgClosed.splits P).eq_prod_roots.symm
  have h1 : P.coeff 1 ≠ 0 := by
    rw [rootMultiplicity_eq_natTrailingDegree'] at hz
    rw [← hz]
    exact mt trailingCoeff_eq_zero.mp hp
  have hc := congrArg (fun A : K[X] => A.coeff 1) hs
  simp only [T,coeff_C_mul,comp_C_mul_X_coeff,pow_one] at hc
  have hu : T.leadingCoeff = P.leadingCoeff*w := by
    apply mul_right_cancel₀ h1
    rw [← hc,mul_assoc,mul_comm w]
  rw [hu,map_mul,mul_assoc] at hs
  exact mul_left_cancel₀ (C_ne_zero.mpr (leadingCoeff_ne_zero.mpr hp)) hs

lemma rotate_power (hp : P.comp (C w * X) = C w * P) (x : K) (n : ℕ) :
    P.eval (w^n*x) = w^n * P.eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := congrArg (eval (w^n*x)) hp
    rw [eval_comp,eval_mul,eval_C,eval_X,eval_mul,eval_C,ih] at h
    rw [pow_succ',mul_assoc,mul_assoc w (w^n) (P.eval x)]
    exact h

lemma equal_fiber_scale [NeZero r] (hw : IsPrimitiveRoot w r) {x y : K}
    (hx : x ≠ 0) (he : x^r = y^r) : ∃ n : ℕ, y = w^n*x := by
  have hd : (y/x)^r = 1 := by rw [div_pow,he,div_self (he ▸ pow_ne_zero _ hx)]
  obtain ⟨i,_,hi⟩ := hw.eq_pow_of_pow_eq_one hd
  exact ⟨i,by rw [hi,div_mul_cancel₀ _ hx]⟩

/-- Extend a function on a set to the image of the r-th power map,
with arbitrary values off that image. -/
theorem descend_power {α β : Type*} [Monoid α] [Nonempty β]
    (r : ℕ) (S : α → Prop) (f : α → β)
    (hf : ∀ x y, S x → S y → x^r = y^r → f x = f y) :
    ∃ V : α → β, ∀ x, S x → f x = V (x^r) := by
  classical
  have h (a : α) : ∃ b : β, ∀ x, S x → x^r = a → f x = b := by
    by_cases hh : ∃ y, S y ∧ y^r = a
    · obtain ⟨y,hy,rfl⟩ := hh
      exact ⟨f y,fun x hx he => hf x y hx hy he⟩
    · exact ⟨Classical.arbitrary β,fun x hx he => (hh ⟨x,hx,he⟩).elim⟩
  choose V hV using h
  exact ⟨V,fun x hx => hV _ x hx rfl⟩

theorem rotation_shape [NeZero r] (hw : IsPrimitiveRoot w r)
    (hp : P.comp (C w * X) = C w * P) :
    ∃ V : K → K, ∀ x, x ≠ 0 → P.eval x = x * V (x^r) := by
  obtain ⟨V,hV⟩ := descend_power r (fun x : K => x ≠ 0) (fun x => P.eval x / x)
    (by
      intro x y hx _ he
      obtain ⟨i,rfl⟩ := equal_fiber_scale hw hx he
      rw [rotate_power hp,mul_div_mul_left _ _ (pow_ne_zero _ (hw.ne_zero (NeZero.ne r)))])
  refine ⟨V,fun x hx => ?_⟩
  rw [← hV x hx,mul_div_cancel₀ _ hx]

#print axioms rotation_of_multiplicity
#print axioms rotation_shape
end Trinomial.LabelSupport
