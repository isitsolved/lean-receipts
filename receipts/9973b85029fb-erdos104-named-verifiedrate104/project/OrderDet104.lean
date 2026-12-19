import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Local valuation lower bound from rank loss of an integral approximation.
No integrality of the individual factors in a low-rank expansion is required. -/

namespace Erdos104.OrderDet
open Finset Matrix
variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Only lower cuts are needed. Zero lies in every cut; the numerical
value of a valuation at zero is never queried. -/
structure Filtration (K : Type*) [Field K] where
  high : ℝ → K → Prop
  zero : ∀ t, high t 0
  one : high 0 1
  neg : ∀ {t x}, high t x → high t (-x)
  down : ∀ {t u x}, t ≤ u → high u x → high t x
  add : ∀ {t x y}, high t x → high t y → high t (x+y)
  mul : ∀ {t u x y}, high t x → high u y → high (t+u) (x*y)

variable (v : Filtration K)

theorem Filtration.sum {A : Type*} (s : Finset A) (f : A → K) {t : ℝ}
    (h : ∀ i ∈ s, v.high t (f i)) : v.high t (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using v.zero t
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact v.add (h a (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

theorem Filtration.prod {A : Type*} (s : Finset A) (f : A → K) {t : ℝ}
    (h : ∀ i ∈ s, v.high t (f i)) : v.high (s.card*t) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using v.one
  | @insert a s ha ih =>
    rw [prod_insert ha,card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      add_comm (_*t)]
    exact v.mul (h a (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

theorem Filtration.power {x : K} {t : ℝ} (h : v.high t x) (k : ℕ) :
    v.high (k*t) (x^k) := by
  simpa using v.prod (range k) (fun _ => x) (fun _ _ => h)

theorem Filtration.signed {x : K} {t : ℝ} (h : v.high t x) (u : ℤˣ) :
    v.high t ((u.val:K)*x) := by
  obtain rfl|rfl := Int.units_eq_one_or u
  · simpa using h
  · simpa using v.neg h

def mix (E A : Matrix ι ι K) (T : Finset ι) : Matrix ι ι K :=
  Matrix.of fun i j => if j ∈ T then E i j else A i j

theorem mix_product (E A : Matrix ι ι K) (T : Finset ι) (σ : Equiv.Perm ι) :
    (∏ j, mix E A T (σ j) j) =
      (∏ j ∈ T, E (σ j) j) * ∏ j ∈ Tᶜ, A (σ j) j := by
  rw [← prod_mul_prod_compl T]
  congr 1
  · exact prod_congr rfl fun i hi => if_pos hi
  · exact prod_congr rfl fun i hi => if_neg (mem_compl.mp hi)

theorem det_expansion (E A : Matrix ι ι K) :
    (E+A).det = ∑ T : Finset ι, (mix E A T).det := by
  simp only [det_apply',Matrix.add_apply,Fintype.prod_add,mul_sum,mix_product]
  rw [sum_comm]

theorem unchanged_rank (E A : Matrix ι ι K) (T : Finset ι)
    (h : (mix E A T).det ≠ 0) :
    Fintype.card ι ≤ T.card + A.rank := by
  let B := A.submatrix id (Subtype.val : ↥(Tᶜ) → ι)
  have cols : Bᵀ.row = (mix E A T).col ∘ (Subtype.val : ↥(Tᶜ) → ι) := by
    funext j i
    change A i j = if (j:ι) ∈ T then E i j else A i j
    exact (if_neg (mem_compl.mp j.property)).symm
  have indep : LinearIndependent K Bᵀ.row := by
    rw [cols]
    exact (linearIndependent_cols_of_det_ne_zero h).comp _ Subtype.val_injective
  have eq := indep.rank_matrix
  rw [rank_transpose,Fintype.card_coe] at eq
  have le : B.rank ≤ A.rank := rank_submatrix_le A _ _
  rw [← card_add_card_compl T, ← eq]
  exact Nat.add_le_add_left le _

/-- Every nonvanishing mixed determinant needs at least Δ error columns.
N, Δ and the depth in this statement are compared without integer rounding. -/
theorem approx (M A : Matrix ι ι K) {t Δ : ℝ} (ht : 0 ≤ t)
    (integral : ∀ i j, v.high 0 (M i j))
    (error : ∀ i j, v.high t (M i j - A i j))
    (loss : (A.rank:ℝ) + Δ ≤ Fintype.card ι) :
    v.high (Δ*t) M.det := by
  let E := M-A
  have ha (i j) : v.high 0 (A i j) := by
    have h := v.add (integral i j) (v.neg (v.down ht (error i j)))
    rwa [show M i j + -(M i j - A i j) = A i j by ring] at h
  have hsum : M.det = ∑ T : Finset ι, (mix E A T).det := by
    rw [← det_expansion,show E + A = M from sub_add_cancel M A]
  rw [hsum]
  apply v.sum
  intro T _
  by_cases zero : (mix E A T).det = 0
  · rw [zero]
    exact v.zero _
  have base : (Fintype.card ι:ℝ) ≤ T.card + (A.rank:ℝ) := by
    exact_mod_cast unchanged_rank E A T zero
  have cap : Δ ≤ (T.card:ℝ) := by linarith only [base,loss]
  rw [det_apply']
  apply v.sum
  intro σ _
  apply v.signed
  rw [mix_product]
  have hp := v.prod T (fun j => E (σ j) j) (fun j _ => error (σ j) j)
  have hq := v.prod Tᶜ (fun j => A (σ j) j) (fun j _ => ha (σ j) j)
  have he := v.mul hp hq
  rw [mul_zero,add_zero] at he
  exact v.down (mul_le_mul_of_nonneg_right cap ht) he

variable {κ : Type*} [Fintype κ]

omit [Fintype ι] in
private theorem kronecker (T : Finset ι) (i : ι) (f : ι → K) :
    (∑ j : ↥T, (if i = j.val then (1:K) else 0) * f j.val) =
      if i ∈ T then f i else 0 := by
  simp only [ite_mul,one_mul,zero_mul]
  rw [← Finset.sum_subtype T (fun _ => Iff.rfl) (fun j => if i = j then f j else 0)]
  exact sum_ite_eq T i f

/-- If a rectangular block factors through κ up to order t, the complement
of its rows and the complement of its columns cost at most one rank each.
There is no condition on individual entries of the two factors. -/
theorem block (M : Matrix ι ι K) (I J : Finset ι) (u : ι → κ → K) (w : κ → ι → K)
    {t Δ : ℝ} (ht : 0 ≤ t) (integral : ∀ i j, v.high 0 (M i j))
    (close : ∀ i ∈ I, ∀ j ∈ J, v.high t (M i j - ∑ k, u i k * w k j))
    (gap : (Fintype.card ι:ℝ) + Fintype.card κ + Δ ≤ (I.card:ℝ) + J.card) :
    v.high (Δ*t) M.det := by
  let Z (i j : ι) := ∑ k, u i k * w k j
  let D := fun i j => M i j - Z i j
  let P : Matrix ι (↥Iᶜ ⊕ ↥Jᶜ ⊕ κ) K := Matrix.of fun i a =>
    Sum.elim (fun x : ↥Iᶜ => if i = x.val then (1:K) else 0)
      (Sum.elim (fun y : ↥Jᶜ => if i ∈ I then D i y.val else 0) (u i)) a
  let Q : Matrix (↥Iᶜ ⊕ ↥Jᶜ ⊕ κ) ι K := Matrix.of fun a j =>
    Sum.elim (fun x : ↥Iᶜ => D x.val j)
      (Sum.elim (fun y : ↥Jᶜ => if j = y.val then (1:K) else 0) (fun k => w k j)) a
  have form (i j) : (P * Q) i j = (if i ∈ Iᶜ then D i j else 0) +
      ((if j ∈ Jᶜ then (if i ∈ I then D i j else 0) else 0) + Z i j) := by
    rw [Matrix.mul_apply,Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp only [P,Q,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr]
    have ha := kronecker Iᶜ i (fun x => D x j)
    have hb := kronecker Jᶜ j (fun y => if i ∈ I then D i y else 0)
    rw [ha,← hb]
    congr 2
    exact sum_congr rfl fun _ _ => mul_comm _ _
  apply approx v M (P*Q) ht integral
  · intro i j
    rw [form]
    by_cases hi : i ∈ I
    · by_cases hj : j ∈ J
      · simpa [hi,hj,Z] using close i hi j hj
      · simp [hi,hj,D,v.zero]
    · simp [hi,D,v.zero]
  · have h := (rank_mul_le_left P Q).trans (rank_le_card_width P)
    simp only [Fintype.card_sum,Fintype.card_coe] at h
    have hh : ((P*Q).rank:ℝ) ≤ Iᶜ.card + (Jᶜ.card + (Fintype.card κ:ℝ)) := by
      exact_mod_cast h
    have hi : (I.card:ℝ) + Iᶜ.card = Fintype.card ι := by exact_mod_cast card_add_card_compl I
    have hj : (J.card:ℝ) + Jᶜ.card = Fintype.card ι := by exact_mod_cast card_add_card_compl J
    linarith only [hh,hi,hj,gap]

end Erdos104.OrderDet

/-! The two discrepancy orientations of the actual normalized Cauchy matrix.
Rows use a D²-index; columns are ordered pairs of D independent anchors. -/

namespace Erdos104.OrderDet
open Finset Matrix

variable {K : Type*} [Field K]

private theorem geometric {a x : K} (ha : a ≠ 0) (hs : a+x ≠ 0) (k : ℕ) :
    (a+x)⁻¹ - (∑ t : Fin k, (-x)^t.val * (a⁻¹)^(t.val+1)) =
      (a+x)⁻¹ * (-x/a)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← sub_sub,ih,pow_succ (-x/a),div_eq_mul_inv,mul_pow,pow_succ]
    field_simp
    ring

variable {D : Type*} [Fintype D] [DecidableEq D]
local notation "P" => D × D

/-- The two coordinate differences have been split about arbitrary fixed
centers, so that each is an anchor term plus a row term. -/
def cauchy (r x y : P → K) (a b : D → K) : Matrix P P K :=
  Matrix.of fun i j => r i * (a j.1+x i)⁻¹ * (b j.2+y i)⁻¹

private def leftBasis {k : ℕ} (r x y : P → K) (a b : D → K)
    (p q : P → Fin k → K) (i : P) :
    (Fin k × D) ⊕ (Fin k × D) → K :=
  Sum.elim (fun l => r i * p i l.1 * (b l.2+y i)⁻¹)
    (fun l => r i * (a l.2+x i)⁻¹ * q i l.1)

private def rightBasis {k : ℕ} (p q : P → Fin k → K)
    (l : (Fin k × D) ⊕ (Fin k × D)) (j : P) : K :=
  Sum.elim (fun l : Fin k × D => if j.2 = l.2 then p j l.1 else 0)
    (fun l : Fin k × D => if j.1 = l.2 then q j l.1 else 0) l

private theorem basis_sum {k : ℕ} (r x y : P → K) (a b : D → K)
    (p q s t : P → Fin k → K) (i j : P) :
    (∑ l, leftBasis r x y a b p q i l * rightBasis s t l j) =
      r i * (∑ l, p i l * s j l) * (b j.2+y i)⁻¹ +
      r i * (a j.1+x i)⁻¹ * (∑ l, q i l * t j l) := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [leftBasis,rightBasis,Sum.elim_inl,Sum.elim_inr,mul_ite,mul_zero,
    Fintype.sum_ite_eq]
  rw [Finset.mul_sum,Finset.sum_mul,Finset.mul_sum]
  congr 1 <;> exact sum_congr rfl fun _ _ => by ring

variable (v : Filtration K)

private theorem lift_close {t : ℝ} {x a L : K} {k : ℕ}
    (ha : a ≠ 0) (hs : a+x ≠ 0) (ratio : v.high t (x/a))
    (regular : v.high 0 (L*(a+x)⁻¹)) :
    v.high (k*t) (L*(a+x)⁻¹ - L*(∑ l : Fin k, (-x)^l.val * (a⁻¹)^(l.val+1))) := by
  rw [← mul_sub,geometric ha hs,← mul_assoc,neg_div]
  have hv := v.mul regular (v.power (v.neg ratio) k)
  rwa [zero_add] at hv

private theorem conclude {r x y : P → K} {a b : D → K} {k : ℕ}
    {I J : Finset P} (p q s z : P → Fin k → K)
    {t Δ : ℝ} (ht : 0 ≤ t)
    (integral : ∀ i j, v.high 0 (cauchy r x y a b i j))
    (close : ∀ i ∈ I, ∀ j ∈ J,
      v.high (k*t) (cauchy r x y a b i j -
        (r i * (∑ l, p i l * s j l) * (b j.2+y i)⁻¹ +
         r i * (a j.1+x i)⁻¹ * (∑ l, q i l * z j l))))
    (gap : (Fintype.card P:ℝ) + 2*k*Fintype.card D + Δ ≤ (I.card:ℝ) + J.card) :
    v.high (Δ*(k*t)) (cauchy r x y a b).det := by
  apply block v _ I J (leftBasis r x y a b p q) (rightBasis s z)
    (mul_nonneg (Nat.cast_nonneg _) ht) integral
  · intro i hi j hj
    rw [basis_sum]
    exact close i hi j hj
  · rw [Fintype.card_sum,Fintype.card_prod (α:=Fin k) (β:=D),Fintype.card_fin]
    push_cast
    linarith only [gap]

/-- More rows in the intersection of the two inner disks than anchor
pairs in the product of the outer disks. Pairs outside both are charged
only once, on the first axis. -/
theorem rows {r x y : P → K} {a b : D → K} (k : ℕ)
    (I : Finset P) (U V : Finset D)
    {t Δ : ℝ} (ht : 0 ≤ t)
    (integral : ∀ i j, v.high 0 (cauchy r x y a b i j))
    (ax : ∀ i ∈ I, ∀ u ∉ U, a u ≠ 0 ∧ a u + x i ≠ 0 ∧ v.high t (x i/a u))
    (byy : ∀ i ∈ I, ∀ w ∉ V, b w ≠ 0 ∧ b w + y i ≠ 0 ∧ v.high t (y i/b w))
    (gap : (U.card:ℝ)*V.card + 2*k*Fintype.card D + Δ ≤ I.card) :
    v.high (Δ*(k*t)) (cauchy r x y a b).det := by
  let p := fun (i : P) (l : Fin k) => (-x i)^l.val
  let q := fun (i : P) (l : Fin k) => (-y i)^l.val
  let s := fun (j : P) (l : Fin k) => if j.1 ∈ U then 0 else (a j.1)⁻¹^(l.val+1)
  let z := fun (j : P) (l : Fin k) => if j.1 ∈ U then (b j.2)⁻¹^(l.val+1) else 0
  apply conclude v (I:=I) (J:=(U ×ˢ V)ᶜ) p q s z ht integral
  · intro i hi j hj
    by_cases hu : j.1 ∈ U
    · have hw : j.2 ∉ V := fun h => (mem_compl.mp hj) (mem_product.mpr ⟨hu,h⟩)
      obtain ⟨hb,hby,rat⟩ := byy i hi _ hw
      have reg := integral i j
      simp only [cauchy,Matrix.of_apply,p,q,s,z,hu,if_true,mul_zero,sum_const_zero,zero_mul,zero_add]
      exact lift_close v hb hby rat reg
    · obtain ⟨ha,hax,rat⟩ := ax i hi _ hu
      have reg : v.high 0 (r i * (b j.2 + y i)⁻¹ * (a j.1 + x i)⁻¹) := by
        rw [mul_right_comm]
        exact integral i j
      have h := lift_close v (k:=k) ha hax rat reg
      rw [mul_right_comm, mul_right_comm (r i) _ (∑ _ : Fin k, _)] at h
      simpa only [cauchy,Matrix.of_apply,p,q,s,z,hu,if_false,mul_zero,sum_const_zero,add_zero]
        using h
  · have hc := card_add_card_compl (U ×ˢ V)
    rw [card_product] at hc
    have h : (U.card:ℝ)*V.card + (↑((U ×ˢ V)ᶜ.card) : ℝ) = Fintype.card P := by
      exact_mod_cast hc
    linarith only [h,gap]

private theorem outside {t : ℝ} {x a L : K} {k : ℕ}
    (hx : x ≠ 0) (hs : a+x ≠ 0) (ratio : v.high t (a/x))
    (regular : v.high 0 (L*(a+x)⁻¹)) :
    v.high (k*t) (L*(a+x)⁻¹ - L*(∑ l : Fin k, (x⁻¹)^(l.val+1) * (-a)^l.val)) := by
  rw [add_comm a x] at hs regular ⊢
  simp_rw [mul_comm ((x⁻¹)^_)]
  exact lift_close v hx hs ratio regular

/-- More anchor pairs inside the two inner disks than rows in the
intersection of the two outer disks. Normalization is still by *rows*. -/
theorem columns {r x y : P → K} {a b : D → K} (k : ℕ)
    (U V : Finset P) (A B : Finset D)
    {t Δ : ℝ} (ht : 0 ≤ t)
    (integral : ∀ i j, v.high 0 (cauchy r x y a b i j))
    (ax : ∀ i ∉ U, ∀ u ∈ A, x i ≠ 0 ∧ a u + x i ≠ 0 ∧ v.high t (a u/x i))
    (byy : ∀ i ∉ V, ∀ w ∈ B, y i ≠ 0 ∧ b w + y i ≠ 0 ∧ v.high t (b w/y i))
    (gap : ((U ∩ V).card:ℝ) + 2*k*Fintype.card D + Δ ≤ (A.card:ℝ)*B.card) :
    v.high (Δ*(k*t)) (cauchy r x y a b).det := by
  let p := fun (i : P) (l : Fin k) => if i ∈ U then 0 else (x i)⁻¹^(l.val+1)
  let q := fun (i : P) (l : Fin k) => if i ∈ U then (y i)⁻¹^(l.val+1) else 0
  let s := fun (j : P) (l : Fin k) => (-a j.1)^l.val
  let z := fun (j : P) (l : Fin k) => (-b j.2)^l.val
  apply conclude v (I:=(U ∩ V)ᶜ) (J:=A ×ˢ B) p q s z ht integral
  · intro i hi j hj
    obtain ⟨ha,hb⟩ := mem_product.mp hj
    by_cases hu : i ∈ U
    · have hw : i ∉ V := fun h => (mem_compl.mp hi) (mem_inter.mpr ⟨hu,h⟩)
      obtain ⟨hy,hby,rat⟩ := byy i hw _ hb
      have reg := integral i j
      simp only [cauchy,Matrix.of_apply,p,q,s,z,hu,if_true,zero_mul,sum_const_zero,mul_zero,zero_add]
      exact outside v hy hby rat reg
    · obtain ⟨hx,hax,rat⟩ := ax i hu _ ha
      have reg : v.high 0 (r i * (b j.2 + y i)⁻¹ * (a j.1 + x i)⁻¹) := by
        rw [mul_right_comm]
        exact integral i j
      have h := outside v (k:=k) hx hax rat reg
      rw [mul_right_comm, mul_right_comm (r i) _ (∑ _ : Fin k, _)] at h
      simpa only [cauchy,Matrix.of_apply,p,q,s,z,hu,if_false,zero_mul,sum_const_zero,mul_zero,add_zero]
        using h
  · have h : ((U ∩ V).card:ℝ) + (↑((U ∩ V)ᶜ.card) : ℝ) = Fintype.card P := by
      exact_mod_cast card_add_card_compl (U ∩ V)
    rw [card_product,Nat.cast_mul]
    linarith only [h,gap]

end Erdos104.OrderDet

/-! Integer-valued local coordinates for the two G3 disk discrepancies. -/

namespace Erdos104.OrderDet
open Finset Matrix

variable {K : Type*} [Field K]

/-- An additive order on nonzero scalars. The value supplied at zero is
arbitrary; every inequality at zero is handled separately. -/
structure LocalOrder (K : Type*) [Field K] where
  ord : K → ℤ
  mul : ∀ {x y : K}, x ≠ 0 → y ≠ 0 → ord (x*y) = ord x + ord y
  add : ∀ {x y : K}, x ≠ 0 → y ≠ 0 → x+y ≠ 0 → min (ord x) (ord y) ≤ ord (x+y)

namespace LocalOrder

variable (v : LocalOrder K)

theorem one : v.ord 1 = 0 := by
  have h := v.mul one_ne_zero one_ne_zero
  rw [one_mul] at h
  omega

theorem neg (x : K) : v.ord (-x) = v.ord x := by
  by_cases hx : x = 0
  · simp [hx]
  have h := v.mul (neg_ne_zero.mpr hx) (neg_ne_zero.mpr hx)
  rw [neg_mul_neg,v.mul hx hx] at h
  omega

theorem inv {x : K} (hx : x ≠ 0) : v.ord (x⁻¹) = -v.ord x := by
  have h := v.mul hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx,v.one] at h
  omega

def filter : Filtration K where
  high t x := x=0 ∨ t ≤ (v.ord x : ℝ)
  zero _ := Or.inl rfl
  one := Or.inr (by simp [v.one])
  neg := by
    rintro t x (h|h)
    · exact Or.inl (by simp [h])
    · exact Or.inr (by rwa [v.neg])
  down := by
    rintro t u x h (hx|hx)
    · exact Or.inl hx
    · exact Or.inr (h.trans hx)
  add := by
    intro t x y hx hy
    obtain ex|ex := eq_or_ne x 0
    · simpa [ex] using hy
    obtain ey|ey := eq_or_ne y 0
    · simpa [ey] using hx
    obtain ez|ez := eq_or_ne (x+y) 0
    · exact Or.inl ez
    have hm : min (v.ord x:ℝ) (v.ord y:ℝ) ≤ (v.ord (x+y):ℝ) :=
      by exact_mod_cast v.add ex ey ez
    exact Or.inr ((le_min (hx.resolve_left ex) (hy.resolve_left ey)).trans hm)
  mul := by
    intro t u x y hx hy
    obtain ex|ex := eq_or_ne x 0
    · exact Or.inl (by simp [ex])
    obtain ey|ey := eq_or_ne y 0
    · exact Or.inl (by simp [ey])
    right
    rw [v.mul ex ey, Int.cast_add]
    exact add_le_add (hx.resolve_left ex) (hy.resolve_left ey)

/-- Open disk around zero; an offset may be exactly zero. -/
def inside (s : ℝ) (x : K) : Prop := x=0 ∨ s < (v.ord x:ℝ)

theorem ratio {x a : K} {s t : ℝ}
    (near : v.inside (s+t) x) (far : ¬v.inside s a) :
    a ≠ 0 ∧ v.filter.high t (x/a) := by
  have ha : a ≠ 0 := fun h => far (Or.inl h)
  refine ⟨ha,?_⟩
  obtain hx|hx := eq_or_ne x 0
  · exact Or.inl (by simp [hx])
  have hi := near.resolve_left hx
  have ho : (v.ord a:ℝ) ≤ s := le_of_not_gt (fun h => far (Or.inr h))
  right
  rw [div_eq_mul_inv,v.mul hx (inv_ne_zero ha),v.inv ha,Int.cast_add,Int.cast_neg]
  linarith only [hi,ho]

theorem prod {A : Type*} (s : Finset A) (f : A → K) (hf : ∀ i ∈ s, f i ≠ 0) :
    v.ord (∏ i ∈ s, f i) = ∑ i ∈ s, v.ord (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [v.one]
  | @insert i s hi ih =>
    have hr : ∀ j ∈ s, f j ≠ 0 := fun j hj => hf j (mem_insert_of_mem hj)
    rw [prod_insert hi,sum_insert hi,v.mul (hf i (mem_insert_self _ _)) (prod_ne_zero_iff.mpr hr),ih hr]

variable {D : Type*} [Fintype D] [DecidableEq D]
local notation "P" => D × D

/-- A genuine sample: both coordinate denominators are nonzero; its row
multiplier offsets the sum of the two valuation depths for every anchor pair. -/
structure Sample (v : LocalOrder K) (D : Type*) where
  r : D × D → K
  x : D × D → K
  y : D × D → K
  a : D → K
  b : D → K
  rn : ∀ i, r i ≠ 0
  xn : ∀ i u, a u + x i ≠ 0
  yn : ∀ i w, b w + y i ≠ 0
  budget : ∀ i j : D × D, v.ord (a j.1+x i) + v.ord (b j.2+y i) ≤ v.ord (r i)

namespace Sample
variable {v : LocalOrder K} (s : Sample v D)

def base : Matrix P P K := cauchy (fun _ => 1) s.x s.y s.a s.b

def matrix : Matrix P P K := cauchy s.r s.x s.y s.a s.b

omit [Fintype D] [DecidableEq D] in
theorem integral (i j) : v.filter.high 0 (s.matrix i j) := by
  right
  simp only [matrix,cauchy,Matrix.of_apply]
  have hx := s.xn i j.1
  have hy := s.yn i j.2
  rw [v.mul (mul_ne_zero (s.rn i) (inv_ne_zero hx)) (inv_ne_zero hy),
    v.mul (s.rn i) (inv_ne_zero hx),v.inv hx,v.inv hy]
  exact_mod_cast (show 0 ≤ v.ord (s.r i) + -v.ord (s.a j.1+s.x i) +
    -v.ord (s.b j.2+s.y i) by have := s.budget i j; omega)

theorem determinant : s.matrix.det = (∏ i, s.r i) * s.base.det := by
  have h : s.matrix = diagonal s.r * s.base := by
    ext i j
    rw [diagonal_mul]
    simp only [matrix,base,cauchy,Matrix.of_apply,one_mul,mul_assoc]
  rw [h,det_mul,det_diagonal]

theorem nonzero (h : s.base.det ≠ 0) : s.matrix.det ≠ 0 := by
  rw [s.determinant]
  exact mul_ne_zero (prod_ne_zero_iff.mpr (fun i _ => s.rn i)) h

theorem order (h : s.base.det ≠ 0) :
    v.ord s.matrix.det = (∑ i, v.ord (s.r i)) + v.ord s.base.det := by
  rw [s.determinant,v.mul (prod_ne_zero_iff.mpr (fun i _ => s.rn i)) h,
    v.prod _ _ (fun i _ => s.rn i)]

/-- Order lower bound from an excess of rows. Strict inner thresholds and
non-strict outside thresholds match open disks exactly. -/
theorem rowWitness (h : s.base.det ≠ 0) (k : ℕ) (I : Finset P) (U V : Finset D)
    {t α β Δ : ℝ} (ht : 0 ≤ t)
    (near : ∀ i ∈ I, v.inside (α+t) (s.x i) ∧ v.inside (β+t) (s.y i))
    (farX : ∀ u ∉ U, ¬v.inside α (s.a u))
    (farY : ∀ w ∉ V, ¬v.inside β (s.b w))
    (gap : (U.card:ℝ)*V.card + 2*k*Fintype.card D + Δ ≤ I.card) :
    Δ*(k*t) ≤ (v.ord s.matrix.det:ℝ) := by
  have hh : v.filter.high (Δ*(k*t)) s.matrix.det := by
    refine rows v.filter k I U V ht s.integral ?_ ?_ gap
    · intro i hi u hu
      obtain ⟨hn,hr⟩ := v.ratio (near i hi).1 (farX u hu)
      exact ⟨hn,s.xn i u,hr⟩
    · intro i hi w hw
      obtain ⟨hn,hr⟩ := v.ratio (near i hi).2 (farY w hw)
      exact ⟨hn,s.yn i w,hr⟩
  exact hh.resolve_left (s.nonzero h)

/-- Order lower bound from an excess of columns, with the same *row*
normalization as the previous case. -/
theorem columnWitness (h : s.base.det ≠ 0) (k : ℕ)
    (U V : Finset P) (A B : Finset D)
    {t α β Δ : ℝ} (ht : 0 ≤ t)
    (farX : ∀ i ∉ U, ¬v.inside α (s.x i))
    (farY : ∀ i ∉ V, ¬v.inside β (s.y i))
    (nearX : ∀ u ∈ A, v.inside (α+t) (s.a u))
    (nearY : ∀ w ∈ B, v.inside (β+t) (s.b w))
    (gap : ((U ∩ V).card:ℝ) + 2*k*Fintype.card D + Δ ≤ (A.card:ℝ)*B.card) :
    Δ*(k*t) ≤ (v.ord s.matrix.det:ℝ) := by
  have hh : v.filter.high (Δ*(k*t)) s.matrix.det := by
    refine columns v.filter k U V A B ht s.integral ?_ ?_ gap
    · intro i hi u hu
      obtain ⟨hn,hr⟩ := v.ratio (nearX u hu) (farX i hi)
      exact ⟨hn,s.xn i u,hr⟩
    · intro i hi w hw
      obtain ⟨hn,hr⟩ := v.ratio (nearY w hw) (farY i hi)
      exact ⟨hn,s.yn i w,hr⟩
  exact hh.resolve_left (s.nonzero h)

/-- The scaled determinant has nonnegative order even at places where
there is no discrepancy. -/
theorem nonnegative (h : s.base.det ≠ 0) : 0 ≤ v.ord s.matrix.det := by
  have hi : v.filter.high 0 s.matrix.det := by
    rw [det_apply']
    apply v.filter.sum
    intro σ _
    apply v.filter.signed
    have hm := v.filter.prod univ (fun j => s.matrix (σ j) j) (fun j _ => s.integral _ _)
    rwa [mul_zero] at hm
  exact_mod_cast (show (0:ℝ) ≤ (v.ord s.matrix.det:ℝ) from hi.resolve_left (s.nonzero h))

/-- Convert the two rank parameters into the explicit discrepancy cost. -/
theorem pay {d t δ m n z : ℝ} (hd : 0 ≤ d) (ht : 0 ≤ t) (size : 32 ≤ δ*d)
    (excess : m + δ*d^2/2 ≤ n)
    (test : ∀ (k : ℕ) (Δ : ℝ), m+2*k*d+Δ ≤ n → Δ*(k*t) ≤ z) :
    δ^2*d^3*t/128 ≤ z := by
  let k := ⌊δ*d/16⌋₊
  have hi : (k:ℝ) ≤ δ*d/16 := Nat.floor_le (by linarith only [size])
  have lo : δ*d/32 ≤ (k:ℝ) := by
    have ht' : δ*d/16 < (k:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [ht',size]
  have hh : m+2*k*d+δ*d^2/4 ≤ n := by
    have h0 : 0 ≤ δ*d := by linarith only [size]
    linarith only [excess,mul_le_mul_of_nonneg_right hi hd,mul_nonneg h0 hd]
  have hp : 0 ≤ δ*d^2/4 := by
    have h0 : 0 ≤ δ*d := by linarith only [size]
    linarith only [mul_nonneg h0 hd]
  have low := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right lo ht) hp
  exact (show δ^2*d^3*t/128 = (δ*d^2/4)*(δ*d/32*t) by ring).le.trans
    (low.trans (test k _ hh))

/-- G3 witness at one place with either sign of the empirical count gap.
No assumption is made that a sampled point cannot coincide with the disk center. -/
theorem discrepancy (h : s.base.det ≠ 0) {t α β δ : ℝ} (ht : 0 ≤ t)
    (size : 32 ≤ δ*Fintype.card D)
    (witness :
      (∃ (I : Finset P) (U V : Finset D),
        (∀ i ∈ I, v.inside (α+t) (s.x i) ∧ v.inside (β+t) (s.y i)) ∧
        (∀ u ∉ U, ¬v.inside α (s.a u)) ∧ (∀ w ∉ V, ¬v.inside β (s.b w)) ∧
        (U.card:ℝ)*V.card + δ*(Fintype.card D:ℝ)^2/2 ≤ I.card) ∨
      (∃ (U V : Finset P) (A B : Finset D),
        (∀ i ∉ U, ¬v.inside α (s.x i)) ∧ (∀ i ∉ V, ¬v.inside β (s.y i)) ∧
        (∀ u ∈ A, v.inside (α+t) (s.a u)) ∧ (∀ w ∈ B, v.inside (β+t) (s.b w)) ∧
        ((U ∩ V).card:ℝ) + δ*(Fintype.card D:ℝ)^2/2 ≤ (A.card:ℝ)*B.card)) :
    δ^2*(Fintype.card D:ℝ)^3*t/128 ≤ (v.ord s.matrix.det:ℝ) := by
  rcases witness with ⟨I,U,V,near,hx,hy,gap⟩ | ⟨U,V,A,B,hx,hy,nearX,nearY,gap⟩
  · exact pay (Nat.cast_nonneg _) ht size gap
      (fun k _ => s.rowWitness h k I U V ht near hx hy)
  · exact pay (Nat.cast_nonneg _) ht size gap
      (fun k _ => s.columnWitness h k U V A B ht hx hy nearX nearY)

end Sample
end LocalOrder
end Erdos104.OrderDet

namespace Erdos104.OrderDet.LocalOrder
open Finset Matrix

/-- Finite-place form of (12). Opposite local scaling may change the raw
coordinates and disk centers, but the unnormalized Cauchy matrix is common. -/
theorem ledger {K D X : Type*} [Field K] [Fintype D] [DecidableEq D]
    (places : Finset X) (v : X → LocalOrder K) (s : ∀ x, Sample (v x) D)
    (base : Matrix (D × D) (D × D) K) (nonzero : base.det ≠ 0)
    (common : ∀ x ∈ places, (s x).base = base)
    (formula : ∑ x ∈ places, (v x).ord base.det = 0) :
    (∑ x ∈ places, (v x).ord (s x).matrix.det) =
      ∑ x ∈ places, ∑ i, (v x).ord ((s x).r i) := by
  calc
    _ = ∑ x ∈ places, ((∑ i, (v x).ord ((s x).r i)) + (v x).ord base.det) := by
      apply sum_congr rfl
      intro x hx
      have eq := common x hx
      rw [(s x).order (by rwa [eq]),eq]
    _ = _ := by rw [sum_add_distrib,formula,add_zero]

end Erdos104.OrderDet.LocalOrder
