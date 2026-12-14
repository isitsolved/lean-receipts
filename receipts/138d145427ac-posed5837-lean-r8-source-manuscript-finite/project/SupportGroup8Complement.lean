import SupportGroup8Transform

/-! §7. Identify the complementary factor after transformation. Its
normalization is monic, and each of its complex roots comes from B. -/
noncomputable section
open Polynomial Trinomial.LabelSupport
namespace Trinomial.FiniteApplication
variable {p H E L N k u v Q : ℕ} {s : ℤ} {A B A₁ B₁ : ℤ[X]}

lemma transformed_data (hs : s = 1 ∨ s = -1) (hl : 0 < L) :
    (transformed L E Q s).natDegree = E*L+1 ∧
    (transformed L E Q s).leadingCoeff = s^E := by
  have hs0 : s ≠ 0 := by omega
  have hi : (1:ℤ[X]).natDegree < (C s * X^L).natDegree := by
    rw [natDegree_one,natDegree_C_mul hs0,natDegree_X_pow]
    exact hl
  have hbase : (1 + C s * X^L).natDegree = L := by
    rw [natDegree_add_eq_right_of_natDegree_lt hi,natDegree_C_mul hs0,natDegree_X_pow]
  have hb : (1 + C s * X^L) ≠ 0 := by
    intro h
    rw [h,natDegree_zero] at hbase
    omega
  have hdeg : (X * (1 + C s * X^L)^E).natDegree = E*L+1 := by
    rw [natDegree_mul X_ne_zero (pow_ne_zero E hb),natDegree_pow,hbase,natDegree_X,add_comm]
  have hlt : (C (Q:ℤ)).natDegree < (X * (1 + C s * X^L)^E).natDegree := by
    rw [natDegree_C,hdeg]; omega
  unfold transformed
  constructor
  · rw [natDegree_sub_eq_left_of_natDegree_lt hlt,hdeg]
  · rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree hlt),leadingCoeff_mul,leadingCoeff_X,
      one_mul,leadingCoeff_pow,leadingCoeff_add_of_degree_lt (degree_lt_degree hi),
      leadingCoeff_mul,leadingCoeff_C,leadingCoeff_X_pow,mul_one]

lemma RowPair.separate (hr : (p,s,N,k) ∈ remaining) (f : RowPair p s N k A B L E H u v)
    {z : ℂ} (hz : z ∈ (cpoly B).roots) : z ∉ (cpoly A).roots := by
  intro ha
  have he : (derivative (cpoly (triZ p s N k))).eval z = 0 := by
    rw [f.product,cpoly,Polynomial.map_mul,derivative_mul,eval_add,eval_mul,eval_mul]
    have hA := (mem_roots (f.left.monic.map (Int.castRingHom ℂ)).ne_zero).mp ha
    have hB := (mem_roots (f.right.monic.map (Int.castRingHom ℂ)).ne_zero).mp hz
    rw [IsRoot.def] at hA hB
    rw [hA,hB,mul_zero,zero_mul,zero_add]
  have hn : 0 < N := hr.2.2.1
  simp only [cpoly,triZ,Polynomial.map_sub,Polynomial.map_pow,map_C,map_X,derivative_sub,
    derivative_C,derivative_X_pow] at he
  simp at he
  have hnorm := (open_annulus hr (side_eq f.right hz)).1
  have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hnorm)
  have hpow : z^(N-1)*z = z^N := by rw [← pow_succ,Nat.sub_add_cancel hn]
  have hd : ((N:ℂ)+1)*z = N := by
    apply mul_right_cancel₀ (pow_ne_zero N hz0)
    linear_combination z*he + (N:ℂ)*hpow
  have hy := congrArg norm hd
  rw [norm_mul,← Nat.cast_add_one,Complex.norm_natCast,Complex.norm_natCast,
    Nat.cast_add_one] at hy
  nlinarith [show 0 ≤ (N:ℝ) by positivity]

lemma yRoots_simple (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A)
    (hN : N=L*E) (hk : k=L*H) : (yRoots A (p^H) E).Nodup := by
  apply Multiset.Nodup.map_on _ (simple_roots hr ha)
  intro a ha' b hb hab
  change auxY (p^H) E a = auxY (p^H) E b at hab
  have he := (auxY_formula hr ha hN hk ha').2.2
  rw [hab,← (auxY_formula hr ha hN hk hb).2.2] at he
  exact sub_left_injective he

theorem RowPair.complement (hr : (p,s,N,k) ∈ remaining)
    (f : RowPair p s N k A B L E H u v) (g : TransformedFactors A s L E (p^H) A₁ B₁) :
    (C (s^E) * B₁).Monic ∧ (cpoly (C (s^E)*B₁)).roots = yRoots B (p^H) E := by
  have hl : 0 < L := Nat.pos_of_mul_pos_right ((show 0 < N from hr.2.2.1).trans_eq f.splitN)
  obtain ⟨hd,hc⟩ := transformed_data (Q:=p^H) (E:=E) hr.2.1 hl
  have hsq : s*s = 1 := by rcases (show s=1 ∨ s= -1 from hr.2.1) with rfl|rfl <;> norm_num
  have hs0 : s ≠ 0 := left_ne_zero_of_mul (hsq.symm ▸ one_ne_zero)
  rw [← g.product,leadingCoeff_mul,g.monic.leadingCoeff,one_mul] at hc
  have hm : (C (s^E)*B₁).Monic := by
    rw [Monic,leadingCoeff_mul,leadingCoeff_C,hc,← mul_pow,hsq,one_pow]
  refine ⟨hm,?_⟩
  have hB : B₁ ≠ 0 := by
    intro h
    exact hm.ne_zero (by rw [h,mul_zero])
  have ha : A₁.natDegree = A.natDegree := by
    rw [← roots_size A₁ g.monic,g.roots,yRoots,Multiset.card_map,roots_size A f.left.monic]
  rw [← g.product,natDegree_mul g.monic.ne_zero hB,ha,f.degA,f.count,mul_add] at hd
  symm
  apply Multiset.eq_of_le_of_card_le
  · apply (Multiset.le_iff_subset (yRoots_simple hr f.right f.splitN f.splitk)).mpr
    intro t ht
    obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp ht
    let y := auxY (p^H) E z
    have hx : 1 + (s:ℂ)*y^L = z := by
      rw [← (auxY_formula hr f.right f.splitN f.splitk hz).2.2]
      ring
    have hF : (transformed L E (p^H) s).eval₂ (Int.castRingHom ℂ) y = 0 := by
      rw [transformed,eval₂_sub,eval₂_mul,eval₂_X,eval₂_pow,eval₂_add,eval₂_one,
        eval₂_mul,eval₂_C,eval₂_pow,eval₂_X,eval₂_C,Int.coe_castRingHom]
      simp only [Int.cast_natCast]
      rw [hx,sub_eq_zero]
      exact (auxY_formula hr f.right f.splitN f.splitk hz).2.1
    have hA : A₁.eval₂ (Int.castRingHom ℂ) y ≠ 0 := by
      intro hzero
      apply f.separate hr hz
      have hdiv := eval₂_dvd (Int.castRingHom ℂ) y g.pullback
      rw [hzero,zero_dvd_iff,eval₂_comp,eval₂_add,eval₂_one,eval₂_mul,eval₂_C,eval₂_pow,
        eval₂_X,Int.coe_castRingHom] at hdiv
      rw [hx] at hdiv
      rw [cpoly,mem_roots (f.left.monic.map (Int.castRingHom ℂ)).ne_zero,IsRoot.def,eval_map]
      exact hdiv
    rw [← g.product,eval₂_mul] at hF
    rw [cpoly,mem_roots (hm.map (Int.castRingHom ℂ)).ne_zero,IsRoot.def,eval_map,eval₂_mul]
    exact mul_eq_zero_of_right _ ((mul_eq_zero.mp hF).resolve_left hA)
  · rw [roots_size _ hm,natDegree_C_mul (pow_ne_zero E hs0),yRoots,Multiset.card_map,
      roots_size _ f.right.monic,f.degB]
    omega

#print axioms RowPair.complement
end Trinomial.FiniteApplication
