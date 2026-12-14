import RowAll8

/-! Both complete Newton sums and their transfer to the other factor,
including the unique extra root on that side. -/
noncomputable section
open Polynomial Finset
namespace Trinomial.FiniteApplication
variable {p N k d e h u v n : ℕ} {A B : ℤ[X]} {s : ℤ}

lemma tri_front (p k : ℕ) (s : ℤ) {i : ℕ} (hi : i < N) :
    (triZ p s N k).coeff ((triZ p s N k).natDegree-i) =
      if i = 0 then 1 else if i = 1 then -1 else 0 := by
  rw [(triZ_data p s N k).2,triZ,coeff_sub,coeff_sub,coeff_X_pow,coeff_X_pow,coeff_C]
  split_ifs <;> omega

lemma tri_back (p k : ℕ) (s : ℤ) {i : ℕ} (hi : 0 < i) (hi' : i < N) :
    (triZ p s N k).coeff i = 0 := by
  rw [triZ,coeff_sub,coeff_sub,coeff_X_pow,coeff_X_pow,coeff_C]
  split_ifs <;> omega

theorem total_power (p k : ℕ) (s : ℤ) (hn : 0 < n) (hl : n < N) :
    powerTrace (cpoly (triZ p s N k)).roots n = 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    have H := powerTrace_newton (triZ_data p s N k).1 hn
      (by rw [(triZ_data p s N k).2];omega)
    rw [tri_front p k s hl,← sum_erase_add _ _ (mem_range.mpr hn),
      tri_front p k s (by omega : 0 < N),tsub_zero] at H
    cases n with
    | zero =>
      norm_num at H
      exact eq_of_sub_eq_zero (by linear_combination H)
    | succ n =>
      have hh := ih (by omega) (by omega)
      rw [sum_eq_single_of_mem 1 (by simp) (by
        intro i hi hi1
        obtain ⟨hi0,hi'⟩ := mem_erase.mp hi
        have := mem_range.mp hi'
        rw [tri_front p k s (by omega : i < N),if_neg hi0,if_neg hi1,
          Int.cast_zero,zero_mul]),tri_front p k s (by omega : 1 < N),
          Nat.succ_sub_one,hh] at H
      norm_num at H
      exact eq_of_sub_eq_zero (by linear_combination H)

theorem total_inverse (hr : (p,s,N,k) ∈ remaining) (hn : 0 < n) (hl : n < N) :
    inverseTrace (cpoly (triZ p s N k)).roots n = 0 := by
  have hp : p.Prime := hr.1
  have h0 : (triZ p s N k).coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero]
    intro he
    have := constant_eval (p:=p) (k:=k) hr.2.2.1 hr.2.1
    rw [he,Int.natAbs_zero] at this
    exact (pow_pos hp.pos k).ne' this.symm
  have hh := inverseTrace_newton (triZ_data p s N k).1 h0 hn
    (by rw [(triZ_data p s N k).2];omega)
  rw [tri_back p k s hn hl,Int.cast_zero,mul_zero,zero_add,
    sum_eq_single_of_mem 0 (mem_range.mpr hn) (by
      intro i hi hi0
      have := mem_range.mp hi
      rw [tri_back p k s (by omega : 0 < i) (by omega),Int.cast_zero,zero_mul]),tsub_zero] at hh
  exact (mul_eq_zero.mp hh).resolve_left (by exact_mod_cast h0)

lemma RowPair.roots_add (f : RowPair p s N k A B d e h u v) :
    (cpoly (triZ p s N k)).roots = (cpoly A).roots + (cpoly B).roots := by
  have ha : (cpoly A).Monic := f.left.monic.map _
  have hb : (cpoly B).Monic := f.right.monic.map _
  rw [f.product,cpoly,Polynomial.map_mul]
  exact roots_mul (mul_ne_zero ha.ne_zero hb.ne_zero)

theorem RowPair.other_sums (hr : (p,s,N,k) ∈ remaining)
    (f : RowPair p s N k A B d e h u v) (hn : 0 < n) (hl : n < e) :
    sint B n = 1 - sint A n ∧ tint B n = -tint A n ∧
    inverseTrace (cpoly B).roots n = (tint B n:ℂ) := by
  have hN : n < N := hl.trans_le (by rw [f.splitN];exact Nat.le_mul_of_pos_left _ (by
    have := f.count; have := f.first; omega))
  have hs := total_power p k s hn hN
  have ht := total_inverse hr hn hN
  rw [f.roots_add,powerTrace,Multiset.map_add,Multiset.sum_add] at hs
  rw [f.roots_add,inverseTrace,Multiset.map_add,Multiset.sum_add] at ht
  change powerTrace (cpoly A).roots n + powerTrace (cpoly B).roots n = 1 at hs
  change inverseTrace (cpoly A).roots n + inverseTrace (cpoly B).roots n = 0 at ht
  rw [sint_eq f.left.monic,sint_eq f.right.monic] at hs
  rw [(f.all_congruences hr hn hl).1] at ht
  have heq : inverseTrace (cpoly B).roots n = ((-tint A n:ℤ):ℂ) := by
    rw [Int.cast_neg];exact eq_neg_of_add_eq_zero_right ht
  have hbe : inverseTrace (cpoly B).roots n = (tint B n:ℂ) := by
    have hh : ∃ t : ℤ, inverseTrace (cpoly B).roots n = (t:ℂ) := ⟨_,heq⟩
    rw [tint,dif_pos hh];exact hh.choose_spec
  refine ⟨?_,Int.cast_injective (α:=ℂ) (hbe.symm.trans heq),hbe⟩
  have : sint A n+sint B n = 1 := by exact_mod_cast hs
  omega

theorem RowPair.other_congruences (hr : (p,s,N,k) ∈ remaining)
    (f : RowPair p s N k A B d e h u v) (hn : 0 < n) (hl : n < e) :
    inverseTrace (cpoly B).roots n = (tint B n:ℂ) ∧
    (p:ℤ)^h ∣ sint B n - 1 ∧ (p:ℤ)^h ∣ (d:ℤ)*dint B n-v := by
  obtain ⟨h1,h2,h3⟩ := f.other_sums hr hn hl
  obtain ⟨_,h4,h5⟩ := f.all_congruences hr hn hl
  refine ⟨h3,by rw [h1,sub_right_comm,sub_self,zero_sub,dvd_neg];exact h4,?_⟩
  have hd : (d:ℤ) = u+v := by exact_mod_cast f.count
  rw [show (d:ℤ)*dint B n-v = -((d:ℤ)*dint A n-u) by unfold dint;rw [h1,h2,hd];ring,dvd_neg]
  exact h5

#print axioms total_power
#print axioms total_inverse
#print axioms RowPair.other_congruences
end Trinomial.FiniteApplication
