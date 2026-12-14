import RowDerivative8

/-! Carry-free convolution modulo Q for polynomials with weighted
coefficient divisibility. In the scaled coordinates Y=X^e/Q the first
e rows multiply with X^e=0 after reduction. -/
noncomputable section
open Polynomial Finset
namespace Trinomial.RowDerivative
variable {e Q u v i r d : ℕ} {A B : ℤ[X]}

def scaledCoeff (Q e u : ℕ) (A : ℤ[X]) (a : ℕ) : ℤ :=
  A.coeff a / (Q:ℤ)^(u-a/e)

def row (Q e u i : ℕ) (A : ℤ[X]) : (ZMod Q)[X] :=
  ∑ j ∈ range (u+1), monomial j (scaledCoeff Q e u A (e*j+i) : ZMod Q)

def regular (Q e u : ℕ) (A : ℤ[X]) :=
  A.natDegree < e*(u+1) ∧ ∀ a : ℕ, (Q:ℤ)^(u-a/e) ∣ A.coeff a

lemma scaled_zero (h : regular Q e u A) {a : ℕ} (ha : u < a/e) :
    scaledCoeff Q e u A a = 0 := by
  have hb : e*(u+1) ≤ a := (Nat.mul_le_mul_left e ha).trans (Nat.mul_div_le _ _)
  rw [scaledCoeff,coeff_eq_zero_of_natDegree_lt (h.1.trans_le hb),Int.zero_ediv]

lemma scaled_eq (h : regular Q e u A) (a : ℕ) :
    A.coeff a = (Q:ℤ)^(u-a/e) * scaledCoeff Q e u A a :=
  (Int.mul_ediv_cancel' (h.2 a)).symm

lemma row_coeff (he : 0 < e) (h : regular Q e u A) (i r : ℕ) :
    (row Q e u i A).coeff r = (scaledCoeff Q e u A (e*r+i) : ZMod Q) := by
  rw [row,finsetSum_coeff]
  simp only [coeff_monomial,sum_ite_eq',mem_range]
  split
  · rfl
  · rw [scaled_zero h (by rw [Nat.mul_add_div he]; exact Nat.lt_of_lt_of_le (by omega : u < r) (Nat.le_add_right _ _) : u < (e*r+i)/e),Int.cast_zero]

lemma no_carry {a b : ℕ} (hi : i < e) (hab : a+b=e*r+i) :
    a/e+b/e ≤ r ∧ (a/e+b/e = r ↔ a%e+b%e=i) := by
  have h : a/e+b/e ≤ r := by
    have ht : (a+b)/e = r := by
      rw [hab,Nat.mul_add_div (by omega : 0 < e),Nat.div_eq_of_lt hi,add_zero]
    exact Nat.div_add_div_le_add_div.trans_eq ht
  have h' : e*(a/e+b/e)+(a%e+b%e) = e*r+i := by
    rw [mul_add,add_add_add_comm,Nat.div_add_mod,Nat.div_add_mod,hab]
  refine ⟨h,⟨fun heq => ?_,fun heq => ?_⟩⟩
  · rw [heq] at h';omega
  · rw [heq] at h'
    exact Nat.mul_left_cancel (by omega : 0 < e) (Nat.add_right_cancel h')

def productTerm (Q e u v r : ℕ) (A B : ℤ[X]) (x : ℕ × ℕ) : ℤ :=
  (Q:ℤ)^(u-x.1/e+(v-x.2/e)-(u+v-r)) *
    (scaledCoeff Q e u A x.1 * scaledCoeff Q e v B x.2)

lemma productTerm_spec (hA : regular Q e u A) (hB : regular Q e v B)
    (hi : i < e) (x : ℕ × ℕ) (hx : x ∈ antidiagonal (e*r+i)) :
    A.coeff x.1*B.coeff x.2 = (Q:ℤ)^(u+v-r) * productTerm Q e u v r A B x := by
  have := (no_carry hi (mem_antidiagonal.mp hx)).1
  rw [scaled_eq hA,scaled_eq hB,productTerm,mul_mul_mul_comm,← pow_add,← mul_assoc ((Q:ℤ)^(u+v-r)), 
      ← pow_add,Nat.add_sub_of_le (by omega : u+v-r ≤ u-x.1/e+(v-x.2/e))]

lemma productTerm_reduced (hr : r ≤ u+v) (hA : regular Q e u A) (hB : regular Q e v B)
    (hi : i < e) (x : ℕ × ℕ) (hx : x ∈ antidiagonal (e*r+i)) :
    (productTerm Q e u v r A B x : ZMod Q) =
      if x.1%e+x.2%e=i then
        (scaledCoeff Q e u A x.1:ZMod Q) * (scaledCoeff Q e v B x.2:ZMod Q)
      else 0 := by
  obtain ⟨hle,hiff⟩ := no_carry hi (mem_antidiagonal.mp hx)
  unfold productTerm
  rw [Int.cast_mul,Int.cast_pow,Int.cast_natCast,ZMod.natCast_self,Int.cast_mul]
  by_cases ha : u < x.1/e
  · simp [scaled_zero hA ha]
  by_cases hb : v < x.2/e
  · simp [scaled_zero hB hb]
  split
  · have : u-x.1/e+(v-x.2/e)-(u+v-r) = 0 := by omega
    rw [this,pow_zero,one_mul]
  · have hne : u-x.1/e+(v-x.2/e)-(u+v-r) ≠ 0 := by omega
    rw [zero_pow hne,zero_mul]

lemma filtered_sum {R : Type*} [AddCommMonoid R] (hi : i < e) (r : ℕ) (f : ℕ → ℕ → R) :
    (∑ x ∈ antidiagonal (e*r+i) with x.1%e+x.2%e=i, f x.1 x.2) =
    ∑ b ∈ antidiagonal i, ∑ a ∈ antidiagonal r, f (e*a.1+b.1) (e*a.2+b.2) := by
  have he : 0 < e := by omega
  rw [← sum_product']
  apply sum_bij' (fun x _ => ((x.1%e,x.2%e),(x.1/e,x.2/e)))
    (fun y _ => (e*y.2.1+y.1.1,e*y.2.2+y.1.2))
  · intro x hx
    obtain ⟨h1,h2⟩ := mem_filter.mp hx
    exact mem_product.mpr ⟨mem_antidiagonal.mpr h2,
      mem_antidiagonal.mpr ((no_carry hi (mem_antidiagonal.mp h1)).2.mpr h2)⟩
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ h
    simp only [mem_product,mem_antidiagonal] at h
    simp only [mem_filter,mem_antidiagonal,Nat.mul_add_mod,
      Nat.mod_eq_of_lt (show a < e by omega),Nat.mod_eq_of_lt (show b < e by omega)]
    exact ⟨by rw [add_add_add_comm,← mul_add,h.1,h.2],h.1⟩
  · rintro ⟨a,b⟩ _
    simp only [Nat.div_add_mod]
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ h
    simp only [mem_product,mem_antidiagonal] at h
    have ha : a < e := by omega
    have hb : b < e := by omega
    simp [Nat.mul_add_div he,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb,
      Nat.div_eq_of_lt ha,Nat.div_eq_of_lt hb]
  · rintro ⟨a,b⟩ _
    simp only [Nat.div_add_mod]

theorem scaled_product (hQ : 0 < Q) (hi : i < e) (hA : regular Q e u A)
    (hB : regular Q e v B) (r : ℕ) (hr : r ≤ u+v) :
    (scaledCoeff Q e (u+v) (A*B) (e*r+i):ZMod Q) =
      (∑ b ∈ antidiagonal i, row Q e u b.1 A * row Q e v b.2 B).coeff r := by
  have he : 0 < e := by omega
  have hs : (A*B).coeff (e*r+i) = (Q:ℤ)^(u+v-r) *
      ∑ x ∈ antidiagonal (e*r+i), productTerm Q e u v r A B x := by
    rw [coeff_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl (productTerm_spec hA hB hi)
  rw [scaledCoeff,Nat.mul_add_div he,Nat.div_eq_of_lt hi,add_zero,hs,
      Int.mul_ediv_cancel_left _ (by positivity),Int.cast_sum]
  rw [sum_congr rfl (productTerm_reduced hr hA hB hi),← sum_filter]
  rw [finsetSum_coeff]
  simp only [coeff_mul,row_coeff he hA,row_coeff he hB]
  exact filtered_sum hi r (fun a b =>
    (scaledCoeff Q e u A a:ZMod Q) * (scaledCoeff Q e v B b:ZMod Q))

#print axioms scaled_product
end Trinomial.RowDerivative
