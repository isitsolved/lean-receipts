import B26.ColorTable

/-!
# Symmetric tensor tests

For prescribed margins r and s, the coefficient at a table T is 1/T!
where T! is the product of the factorials of the entries. The recurrence
adds a single tensor factor and sums over its colors on both sides.
-/

namespace B26.Color
open Finset MvPolynomial
open scoped ComplexConjugate
noncomputable section

lemma weight_pos (m : Index) : 0 < weight m :=
  prod_pos fun _ _ => Nat.factorial_pos _

lemma weight_inc (m : Index) (s : Three × Three) :
    weight (Finsupp.single s 1 + m) = (1 + m s) * weight m := by
  unfold weight
  conv_rhs =>
    lhs
    rw [← Fintype.prod_ite_eq s (fun u => 1 + m u)]
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun u _ => ?_
  by_cases h : s = u
  · subst u
    simp [Nat.add_comm 1, Nat.factorial_succ]
  · simp [h]

def symTest (n : ℕ) : Form Three Row := fun r s =>
  if r.size = n then
    ∑ t ∈ (tables r s).toFinset, monomial t.key (weight t.key : ℂ)⁻¹
  else 0

lemma coeff_symTest (n : ℕ) (r s : Row) (t : Tab) :
    coeff t.key (symTest n r s) =
      if t.rows = r ∧ t.cols = s ∧ t.rows.size = n then (weight t.key : ℂ)⁻¹ else 0 := by
  rw [symTest]
  split
  next h =>
    rw [coeff_sum]
    simp only [coeff_monomial, Tab.key_injective.eq_iff, sum_ite_eq',
      List.mem_toFinset, mem_tables]
    split_ifs with ha hb hc <;> simp_all
  next h =>
    rw [coeff_zero, if_neg]
    rintro ⟨rfl,_,he⟩
    exact h he

def Row.drop (r : Row) (i : Three) :=
  Row.ofFn fun j => r.get j - if i = j then 1 else 0

def live (r : Row) (i : Three) : ℂ := if r.get i = 0 then 0 else 1

lemma Row.next_iff (x y r : Row) (i : Three)
    (h : ∀ j, x.get j = (if i = j then 1 else 0) + y.get j) :
    x = r ↔ r.get i ≠ 0 ∧ y = r.drop i := by
  constructor
  · rintro rfl
    refine ⟨by simp [h],Row.get_injective ?_⟩
    funext j
    simp [drop, h]
  · rintro ⟨hi,rfl⟩
    apply Row.get_injective
    funext j
    rw [h, drop, get_ofFn]
    by_cases he : i = j
    · subst j
      simp only [ite_true]
      omega
    · simp [he]

lemma Row.size_next (x y : Row) (i : Three)
    (h : ∀ j, x.get j = (if i = j then 1 else 0) + y.get j) :
    x.size = y.size + 1 := by
  simp [Row.size_eq_sum, h, sum_add_distrib, add_comm]

lemma next_rows {u t : Tab} {i j : Three}
    (h : t.key = Finsupp.single (i,j) 1 + u.key) (k : Three) :
    t.rows.get k = (if i = k then 1 else 0) + u.rows.get k := by
  rw [Tab.rows_get, Tab.rows_get, h]
  simp only [Finsupp.add_apply, sum_add_distrib, Finsupp.single_apply, Prod.mk.injEq]
  by_cases e : i = k <;> simp [e]

lemma next_cols {u t : Tab} {i j : Three}
    (h : t.key = Finsupp.single (i,j) 1 + u.key) (k : Three) :
    t.cols.get k = (if j = k then 1 else 0) + u.cols.get k := by
  rw [Tab.cols_get, Tab.cols_get, h]
  simp only [Finsupp.add_apply, sum_add_distrib, Finsupp.single_apply, Prod.mk.injEq]
  by_cases e : j = k <;> simp [e]

lemma sym_step_coeff (n : ℕ) (r s : Row) (i j : Three) (t : Tab) :
    coeff t.key (C (conj (live r i) * live s j) *
      (Variables i j * symTest n (r.drop i) (s.drop j))) =
    (t.key (i,j) : ℂ) * coeff t.key (symTest (n+1) r s) := by
  rw [coeff_C_mul, Variables, coeff_X_mul']
  by_cases h : (i,j) ∈ t.key.support
  · let u := Tab.unpack (t.key - Finsupp.single (i,j) 1)
    have hu : u.key = t.key - Finsupp.single (i,j) 1 := Tab.key_unpack _
    have e : t.key = Finsupp.single (i,j) 1 + u.key := by
      rw [hu, add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr
        (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp h)))]
    rw [if_pos h, ← hu, coeff_symTest, coeff_symTest]
    simp only [Row.next_iff _ _ r i (next_rows e), Row.next_iff _ _ s j (next_cols e),
      Row.size_next _ _ i (next_rows e), Nat.add_right_cancel_iff]
    by_cases er : r.get i = 0
    · simp [live, er]
    by_cases es : s.get j = 0
    · simp [live, es]
    simp only [live, er, es, if_false, map_one, one_mul, ne_eq, not_false_eq_true,
      true_and]
    split
    · have he : (1 : ℂ) + (u.key (i,j) : ℂ) ≠ 0 := by
        exact_mod_cast (show 1 + u.key (i,j) ≠ 0 by omega)
      rw [e, weight_inc, Finsupp.add_apply, Finsupp.single_eq_same,
        Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_inv_rev]
      field_simp
    · simp
  · have z := Finsupp.notMem_support_iff.mp h
    rw [if_neg h, z, Nat.cast_zero, zero_mul, mul_zero]

lemma sym_step (n : ℕ) (r s : Row) :
    (↑(n+1 : ℕ) : Poly Three) * symTest (n+1) r s =
      ∑ i, ∑ j, C (conj (live r i) * live s j) *
        (Variables i j * symTest n (r.drop i) (s.drop j)) := by
  apply MvPolynomial.ext
  intro m
  obtain ⟨t,rfl⟩ : ∃ t : Tab, t.key = m := ⟨Tab.unpack m,Tab.key_unpack m⟩
  rw [← map_natCast (C : ℂ →+* Poly Three), coeff_C_mul]
  simp only [coeff_sum, sym_step_coeff, ← sum_mul, ← Nat.cast_sum, ← Tab.rows_get,
    ← Row.size_eq_sum]
  rw [coeff_symTest]
  split
  next e => rw [e.2.2]
  next => simp

lemma sym_zero (r s : Row) :
    symTest 0 r s =
      C (conj (if r = 0 then 1 else 0) * (if s = 0 then 1 else 0)) := by
  apply MvPolynomial.ext
  intro m
  obtain ⟨t,rfl⟩ : ∃ t : Tab, t.key = m := ⟨Tab.unpack m,Tab.key_unpack m⟩
  have e : t.key = 0 ↔ t = 0 := by rw [← Tab.key_zero, Tab.key_injective.eq_iff]
  rw [coeff_symTest, coeff_C]
  by_cases ht : t = 0
  · subst t
    by_cases hr : r = 0 <;> by_cases hs : s = 0 <;>
      simp [hr, hs, eq_comm, weight]
  · simp [ht, Ne.symm (mt e.mp ht)]

theorem symTest_pos (n : ℕ) : Represented (symTest n) := by
  induction n with
  | zero =>
    have h : symTest 0 = (fun r s =>
        C (conj (if r = 0 then 1 else 0) * (if s = 0 then 1 else 0))) := by
      funext r s
      exact sym_zero _ _
    rw [h]
    exact represented_constants (fun r => if r = 0 then 1 else 0)
  | succ n ih =>
    apply Represented.unscale (n := n+1) (Nat.succ_pos _)
    have a := single_pos.pull (Prod.fst : Three × Row → Three)
    have b := ih.pull (Prod.snd : Three × Row → Row)
    convert (a.mul b).mix (fun (r : Row) i => (i, r.drop i)) live using 1
    funext r s
    exact sym_step n r s

end
end B26.Color
