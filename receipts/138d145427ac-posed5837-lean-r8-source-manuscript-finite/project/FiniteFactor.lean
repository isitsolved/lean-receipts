import FiniteExceptions
import GeneralFactor

/-! §2. Selection by evaluation at 1, directly in the original variable.
No p-adic hypothesis and no restriction on the sign or the prime. -/
noncomputable section
open Polynomial
namespace Trinomial.FiniteApplication
variable {p N k : ℕ} {s : ℤ}

lemma sign_abs (hs : s = 1 ∨ s = -1) : s.natAbs = 1 := by omega

lemma constant_eval (hN : 0 < N) (hs : s = 1 ∨ s = -1) :
    ((triZ p s N k).eval 0).natAbs = p^k := by
  simp [triZ,zero_pow hN.ne',Int.natAbs_mul,Int.natAbs_pow,sign_abs hs]

lemma unit_choice {x y : ℤ} (hp : p.Prime) (h : x.natAbs*y.natAbs = p^k)
    (hnd : ¬ ((p:ℤ) ∣ x ∧ (p:ℤ) ∣ y)) : x.natAbs = 1 ∨ y.natAbs = 1 := by
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hp).mp (show x.natAbs ∣ p^k from ⟨_,h.symm⟩)
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hp).mp (show y.natAbs ∣ p^k from ⟨_,h.symm.trans (mul_comm _ _)⟩)
  cases i with
  | zero => exact Or.inl (by simpa using hi)
  | succ i =>
    cases j with
    | zero => exact Or.inr (by simpa using hj)
    | succ j =>
      exfalso
      apply hnd
      constructor <;> apply Int.natCast_dvd.mpr
      · rw [hi,pow_succ];exact dvd_mul_left _ _
      · rw [hj,pow_succ];exact dvd_mul_left _ _

structure Side (p : ℕ) (s : ℤ) (N k : ℕ) (A : ℤ[X]) : Prop where
  monic : A.Monic
  pos : 0 < A.natDegree
  small : A.natDegree ≤ N
  dvd : A ∣ triZ p s N k

lemma factor_pair (hr : (p,s,N,k) ∈ remaining) :
    ∃ A B, Side p s N k A ∧ Side p s N k B ∧ triZ p s N k = A*B := by
  obtain ⟨_,_,_,_,_,hred⟩ := hr
  obtain ⟨hm,hd⟩ := triZ_data p s N k
  obtain ⟨A,B,hA,hB,ha,hb,hab⟩ := exists_monic_int_factors_of_not_irreducible hm
    (by omega) (by rw [triZ_rat];exact hred)
  rw [hab,natDegree_mul hA.ne_zero hB.ne_zero] at hd
  exact ⟨A,B,⟨hA,ha,by omega,⟨B,hab⟩⟩,⟨hB,hb,by omega,⟨A,hab.trans (mul_comm _ _)⟩⟩,hab⟩

theorem unit_at_one (hr : (p,s,N,k) ∈ remaining) :
    ∃ A, Side p s N k A ∧ (A.eval 1).natAbs = 1 := by
  obtain ⟨A,B,hA,hB,hab⟩ := factor_pair hr
  obtain ⟨hp,hs,_,_,_,_⟩ := hr
  have h : (A.eval 1).natAbs*(B.eval 1).natAbs = p^k := by
    rw [← Int.natAbs_mul,← eval_mul,← hab]
    simp [triZ,sign_abs hs,Int.natAbs_mul,Int.natAbs_pow]
  have hd : (A*B).derivative.eval 1 = 1 := by
    rw [← hab]
    rw [triZ,derivative_sub,derivative_C,sub_zero]; simp [derivative_sub,derivative_X_pow]
  have hnd : ¬ ((p:ℤ) ∣ A.eval 1 ∧ (p:ℤ) ∣ B.eval 1) := by
    rintro ⟨hx,hy⟩
    apply hp.not_dvd_one
    apply Int.ofNat_dvd.mp
    rw [Nat.cast_one,← hd,derivative_mul,eval_add,eval_mul,eval_mul]
    exact dvd_add (dvd_mul_of_dvd_right hy _) (dvd_mul_of_dvd_left hx _)
  rcases unit_choice hp h hnd with ha | hb
  · exact ⟨A,hA,ha⟩
  · exact ⟨B,hB,hb⟩

lemma unit_at_zero_of_two (hr : (p,s,N,k) ∈ remaining) (h : p^k = 2) :
    ∃ A, Side p s N k A ∧ (A.eval 0).natAbs = 1 := by
  obtain ⟨A,B,hA,hB,hab⟩ := factor_pair hr
  obtain ⟨_,hs,hN,_,_,_⟩ := hr
  have ht := constant_eval (p:=p) (k:=k) hN hs
  rw [hab,eval_mul,Int.natAbs_mul,h] at ht
  by_cases ha : (A.eval 0).natAbs = 1
  · exact ⟨A,hA,ha⟩
  have hd : (A.eval 0).natAbs ∣ 2 := ⟨_,ht.symm⟩
  have hh := (Nat.prime_two.eq_one_or_self_of_dvd _ hd).resolve_left ha
  rw [hh] at ht
  exact ⟨B,hB,by omega⟩

def cpoly (A : ℤ[X]) := A.map (Int.castRingHom ℂ)
lemma eval_abs (A : ℤ[X]) (a : ℤ) :
    ‖(cpoly A).eval (a:ℂ)‖ = ((A.eval a).natAbs:ℝ) := by
  have he : (cpoly A).eval (a:ℂ) = ((A.eval a:ℤ):ℂ) := by
    exact (eval_map_apply (Int.castRingHom ℂ) a)
  rw [he,Complex.norm_intCast]
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]

theorem side_eq {A : ℤ[X]} (ha : Side p s N k A) {z : ℂ} (hz : z ∈ (cpoly A).roots) :
    z^N*(z-1) = (s:ℂ)*(p:ℂ)^k := by
  have h0 := ((mem_roots (ha.monic.map (Int.castRingHom ℂ)).ne_zero).mp hz).eq_zero
  obtain ⟨B,hb⟩ := ha.dvd
  have hf : (cpoly (triZ p s N k)).eval z = 0 := by
    rw [hb,cpoly,Polynomial.map_mul,eval_mul]
    exact (congrArg (· * (cpoly B).eval z) h0).trans (zero_mul _)
  rw [cpoly,triZ,Polynomial.map_sub,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_pow,map_X,map_C,eval_sub,eval_sub,eval_pow,eval_pow,eval_X,eval_C] at hf
  simp at hf
  rw [pow_succ] at hf
  linear_combination hf

lemma norm_eq {z : ℂ} (hs : s = 1 ∨ s = -1) (hz : z^N*(z-1) = (s:ℂ)*(p:ℂ)^k) :
    ‖z‖^N*‖z-1‖ = (p:ℝ)^k := by
  have h := congrArg norm hz
  rcases hs with rfl | rfl <;> simpa [norm_mul,norm_pow] using h

lemma prod_norm (A : ℤ[X]) (hm : A.Monic) (a : ℤ) :
    ((A.eval a).natAbs:ℝ) = ((cpoly A).roots.map (fun z => ‖(a:ℂ)-z‖)).prod := by
  have he := (IsAlgClosed.splits (cpoly A)).eval_eq_prod_roots_of_monic
    (hm.map (Int.castRingHom ℂ)) (a:ℂ)
  rw [← eval_abs,he]
  have h (t : Multiset ℂ) : ‖t.prod‖ = (t.map (fun z : ℂ => ‖z‖)).prod := by
    induction t using Multiset.induction_on with
    | empty => simp
    | cons b t ih => simp [ih]
  rw [h,Multiset.map_map]
  rfl

lemma roots_size (A : ℤ[X]) (hm : A.Monic) : (cpoly A).roots.card = A.natDegree := by
  rw [← (IsAlgClosed.splits (cpoly A)).natDegree_eq_card_roots]
  exact hm.natDegree_map _

lemma nearby {A : ℤ[X]} (ha : Side p s N k A) (a : ℤ) (hv : (A.eval a).natAbs = 1) :
    ∃ z ∈ (cpoly A).roots, ‖z-(a:ℂ)‖ ≤ 1 := by
  by_contra! hn
  have hp := prod_norm A ha.monic a
  rw [hv,Nat.cast_one] at hp
  have gt (t : Multiset ℂ) (ht : 0 < t.card) (h : ∀ z ∈ t, 1 < ‖z-(a:ℂ)‖) :
      1 < (t.map (fun z => ‖(a:ℂ)-z‖)).prod := by
    induction t using Multiset.induction_on with
    | empty => simp at ht
    | cons z t ih =>
      have hz := h z (Multiset.mem_cons_self _ _)
      rw [norm_sub_rev] at hz
      rw [Multiset.map_cons,Multiset.prod_cons]
      by_cases h0 : t = 0
      · simpa [h0] using hz
      have hh := ih (Nat.pos_of_ne_zero (fun e => h0 (Multiset.card_eq_zero.mp e))) (fun w hw => h w (Multiset.mem_cons_of_mem hw))
      exact one_lt_mul_of_lt_of_le hz hh.le
  exact (gt _ (by rw [roots_size A ha.monic];exact ha.pos) hn).ne hp

#print axioms unit_at_one
#print axioms side_eq
#print axioms nearby
end Trinomial.FiniteApplication
