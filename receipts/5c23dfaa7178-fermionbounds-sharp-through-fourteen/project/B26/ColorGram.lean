import B26.ColorSymmetric
import B26.ColorAverage

/-!
# Integer form of the three symmetric tensor test

A vector consists of integer multiples of products of symmetric tensors.
Each pair of such products contributes a sum over triples of tables.
The Fischer factorial divided by the three separate factorials is an
integer, the product of the cellwise multinomial coefficients.
-/

namespace B26.Color
open Finset MvPolynomial
open scoped ComplexConjugate

def Row.fac (r : Row) := r.a.factorial * r.b.factorial * r.c.factorial
def Tab.fac (t : Tab) := t.u.fac * t.v.fac * t.w.fac
def mixN (x y z : Tab) : ℕ := (x+y+z).fac / (x.fac * y.fac * z.fac)

def sumWith {α β : Type} (comb : β → β → β) (neutral : β) (xs : List α) (f : α → β) : β :=
  match xs with
  | [] => neutral
  | a::t => comb (f a) (sumWith comb neutral t f)

abbrev TestVec := List (Tab × ℤ)

def gramWith {β : Type} (op : β → β → β) (zero : β) (f : Tab → ℤ → β) (a : TestVec) : β :=
  sumWith op zero a fun i => sumWith op zero a fun j =>
    sumWith op zero (tables i.1.u j.1.u) fun x =>
      sumWith op zero (tables i.1.v j.1.v) fun y =>
        sumWith op zero (tables i.1.w j.1.w) fun z =>
          f (x+y+z) (i.2 * j.2 * (mixN x y z : ℤ))

noncomputable section

lemma sumWith_add {α β : Type} [AddMonoid β] (l : List α) (f : α → β) :
    sumWith (·+·) 0 l f = (l.map f).sum := by
  induction l <;> simp_all [sumWith]

lemma sumWith_fin {α β : Type} [AddCommMonoid β] (l : List α) (f : α → β) :
    sumWith (·+·) 0 l f = ∑ i : Fin l.length, f (l.get i) := by
  rw [sumWith_add, ← List.sum_ofFn]
  congr 1
  conv_lhs =>
    arg 2
    rw [← List.ofFn_get l]
  rw [List.map_ofFn]
  rfl

lemma sumWith_tables {β : Type} [AddCommMonoid β] (r s : Row) (f : Tab → β) :
    sumWith (·+·) 0 (tables r s) f = ∑ t ∈ (tables r s).toFinset, f t := by
  rw [sumWith_add, List.sum_toFinset _ (tables_nodup ..)]

lemma Tab.fac_weight (t : Tab) : t.fac = weight t.key := by
  simp [fac, Row.fac, weight, Fintype.prod_prod_type, Fin.prod_univ_succ, Tab.entry,
    Row.get, mul_assoc]

lemma weight_two_dvd (a b : Index) :
    weight a * weight b ∣ weight (a+b) := by
  unfold weight
  rw [← prod_mul_distrib]
  exact prod_dvd_prod_of_dvd _ _ fun _ _ => Nat.factorial_mul_factorial_dvd_factorial_add _ _

lemma mixN_mul (x y z : Tab) :
    mixN x y z * (weight x.key * weight y.key * weight z.key) = weight (x+y+z).key := by
  simp only [mixN, Tab.fac_weight, Tab.key_add]
  apply Nat.div_mul_cancel
  exact dvd_trans (mul_dvd_mul_right (weight_two_dvd ..) _) (weight_two_dvd ..)

lemma fischer_mono (P : Poly Three) (m : Index) (z : ℂ) :
    fischer P (monomial m z) = weight m * coeff m P * z := by
  rw [fischer_comm, fischer_eq_sum _ _ {m} support_monomial_subset, sum_singleton,
    coeff_monomial, if_pos rfl, mul_right_comm]

lemma fischer_smul (P Q : Poly Three) (z : ℂ) :
    fischer P (z • Q) = z * fischer P Q := by
  simp only [fischer, coeff_smul, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

def triTest (n : Row) : Form Three Tab := fun b c =>
  symTest n.a b.u c.u * symTest n.b b.v c.v * symTest n.c b.w c.w

lemma triTest_pos (n : Row) : Represented (triTest n) :=
  (((symTest_pos n.a).pull Tab.u).mul ((symTest_pos n.b).pull Tab.v)).mul
    ((symTest_pos n.c).pull Tab.w)

def realCoeff (P : Poly Three) (t : Tab) : ℝ := (coeff t.key P).re

lemma fischer_piece (P : Poly Three) (x y z : Tab) (v w : ℤ) :
    (fischer P ((conj (v : ℂ) * (w : ℂ)) •
      (monomial x.key (weight x.key : ℂ)⁻¹ * monomial y.key (weight y.key : ℂ)⁻¹ *
        monomial z.key (weight z.key : ℂ)⁻¹))).re =
      ((v * w * (mixN x y z : ℤ) : ℤ) : ℝ) * realCoeff P (x+y+z) := by
  have a : (weight x.key : ℂ) ≠ 0 := by exact_mod_cast (weight_pos _).ne'
  have b : (weight y.key : ℂ) ≠ 0 := by exact_mod_cast (weight_pos _).ne'
  have c : (weight z.key : ℂ) ≠ 0 := by exact_mod_cast (weight_pos _).ne'
  rw [monomial_mul, monomial_mul, fischer_smul, fischer_mono,
    ← Tab.key_add, ← Tab.key_add, ← mixN_mul, map_intCast]
  have e : ↑v * (w : ℂ) * ((↑(mixN x y z * (weight x.key * weight y.key * weight z.key)) : ℂ)
      * coeff (x+y+z).key P * ((weight x.key : ℂ)⁻¹ * (weight y.key : ℂ)⁻¹ *
        (weight z.key : ℂ)⁻¹)) =
      (↑(v * w * (mixN x y z : ℤ) : ℤ) : ℂ) * coeff (x+y+z).key P := by
    push_cast
    field_simp
  rw [e]
  simp [realCoeff, Complex.mul_re]

lemma fischer_tri (P : Poly Three) (n : Row) (u v : Tab) (a b : ℤ) (h : u.rows = n) :
    (fischer P ((conj (a : ℂ) * (b : ℂ)) • triTest n u v)).re =
    sumWith (·+·) 0 (tables u.u v.u) fun x =>
      sumWith (·+·) 0 (tables u.v v.v) fun y =>
        sumWith (·+·) 0 (tables u.w v.w) fun z =>
          ((a * b * (mixN x y z : ℤ) : ℤ) : ℝ) * realCoeff P (x+y+z) := by
  subst n
  simp only [triTest, symTest, Tab.rows, if_true]
  rw [sum_mul, sum_mul]
  simp only [smul_sum, fischer_rsum, Complex.re_sum, sumWith_tables]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum (s := (tables u.v v.v).toFinset), sum_mul]
  simp only [mul_sum, smul_sum, fischer_rsum, Complex.re_sum, fischer_piece]

/-- Each elementary test has a fixed total for each of its three slots. -/
theorem gram_nonneg {P : Poly Three} (hp : Positive P) (n : Row) (a : TestVec)
    (ha : ∀ i ∈ a, i.1.rows = n) :
    0 ≤ gramWith (·+·) 0 (fun t w => (w : ℝ) * realCoeff P t) a := by
  let f := fun i : Fin a.length => (a.get i).1
  have h := hp ((triTest_pos n).pull f) (fun i => ((a.get i).2 : ℂ))
  simp only [applyForm, fischer_rsum, Complex.re_sum, f] at h
  unfold gramWith
  rw [sumWith_fin]
  refine h.trans (le_of_eq (sum_congr rfl fun i _ => ?_))
  rw [sumWith_fin]
  exact sum_congr rfl fun _ _ => fischer_tri _ _ _ _ _ _ (ha _ (List.get_mem ..))

end
end B26.Color
