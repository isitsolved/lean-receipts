import TraceWindow

/-! §2. Simple roots and a discriminant bound for either side.  The
ordered-pair product omits the diagonal and counts every unordered pair twice. -/
noncomputable section
open Polynomial
open scoped Classical
namespace Trinomial.FiniteApplication
variable {p N k : ℕ} {s : ℤ} {A : ℤ[X]}

theorem simple_roots (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A) :
    (cpoly A).roots.Nodup := by
  apply nodup_roots
  refine Separable.of_dvd (f:=cpoly (triZ p s N k)) ?_
    (Polynomial.map_dvd (Int.castRingHom ℂ) ha.dvd)
  rw [separable_def, isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
  intro z
  by_cases h : aeval z (cpoly (triZ p s N k)) = 0
  · right
    intro h'
    have hn : 0 < N := hr.2.2.1
    simp only [cpoly,triZ,Polynomial.map_sub,Polynomial.map_pow,map_C,map_X,
      derivative_sub,derivative_C,derivative_X_pow] at h h'
    simp at h h'
    have he : z^N*(z-1) = (s:ℂ)*(p:ℂ)^k := by
      rw [pow_succ] at h
      linear_combination h
    have hz := (open_annulus hr he).1
    have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hz)
    have hpow : z^(N-1)*z = z^N := by rw [← pow_succ,Nat.sub_add_cancel hn]
    have hd : ((N:ℂ)+1)*z = N := by
      apply mul_right_cancel₀ (pow_ne_zero N hz0)
      linear_combination z*h' + (N:ℂ)*hpow
    have hy := congrArg norm hd
    rw [norm_mul,← Nat.cast_add_one,Complex.norm_natCast,Complex.norm_natCast,
      Nat.cast_add_one] at hy
    nlinarith [show 0 ≤ (N:ℝ) by positivity]
  · exact Or.inl h

def nodes (A : ℤ[X]) := (cpoly A).roots.toFinset

lemma nodes_val (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A) :
    (nodes A).val = (cpoly A).roots := by
  rw [nodes,Multiset.toFinset_val,Multiset.dedup_eq_self.mpr (simple_roots hr ha)]

lemma nodes_card (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A) :
    (nodes A).card = A.natDegree := by
  rw [← Finset.card_val,nodes_val hr ha,roots_size A ha.monic]

def discrPower (K : Type) [Field K] (A : ℤ[X]) (p k N : ℕ) :=
  let Z := (A.map (Int.castRingHom K)).roots
  (Z.map fun x => (Z.map fun y => if x=y then 1 else (p:K)^k*(x⁻¹-y⁻¹)^N).prod).prod

lemma discrPower_map {K L : Type} [Field K] [Field L] [IsAlgClosed K]
    (f : K →+* L) (A : ℤ[X]) (p k N : ℕ) :
    f (discrPower K A p k N) = discrPower L A p k N := by
  have he : (A.map (Int.castRingHom K)).map f = A.map (Int.castRingHom L) := by
    rw [Polynomial.map_map,RingHom.ext_int (f.comp _) (Int.castRingHom L)]
  unfold discrPower
  rw [← he,(IsAlgClosed.splits _).roots_map]
  simp only [map_multiset_prod,Multiset.map_map,Function.comp_def,apply_ite f,map_one,
    map_mul,map_pow,map_natCast,map_sub,map_inv₀,f.injective.eq_iff]

lemma discrPower_rat (A : ℤ[X]) (p k N : ℕ) :
    ∃ r : ℚ, discrPower ℂ A p k N = (r:ℂ) := by
  let K := algebraicClosure ℚ ℂ
  have : IsAlgClosure ℚ K := algebraicClosure.isAlgClosure ℚ ℂ
  have : IsGalois ℚ K := IsAlgClosure.isGalois ℚ K
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed ℚ
  have h : discrPower K A p k N ∈ Set.range (algebraMap ℚ K) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro f
    exact discrPower_map f.toAlgHom.toRingHom A p k N
  obtain ⟨r,hr⟩ := h
  refine ⟨r,?_⟩
  rw [← discrPower_map K.val.toRingHom A p k N,← hr]
  change K.val (r:K) = (r:ℂ)
  rw [map_ratCast]

lemma discrPower_prod (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A)
    {R : ℂ} (hR : R^N = (p:ℂ)^k) :
    discrPower ℂ A p k N =
      (∏ x ∈ nodes A, ∏ y ∈ nodes A, if x=y then (1:ℂ) else R*x⁻¹-R*y⁻¹)^N := by
  simp only [← Finset.prod_pow,ite_pow,one_pow,← mul_sub,mul_pow,hR]
  simp only [Finset.prod_eq_multiset_prod,nodes_val hr ha,cpoly,discrPower]

theorem discrPower_int (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A) :
    ∃ a : ℤ, a ≠ 0 ∧ discrPower ℂ A p k N = (a:ℂ) := by
  obtain ⟨r,he⟩ := discrPower_rat A p k N
  obtain ⟨R,hpos,hR⟩ := scale_exists hr
  have hR' : (R:ℂ)^N = (p:ℂ)^k := by exact_mod_cast hR
  let a := fun x y : ℂ => if x=y then (1:ℂ) else (R:ℂ)*x⁻¹-R*y⁻¹
  have hi : IsIntegral ℤ (r:ℂ) := by
    rw [← he,discrPower_prod hr ha hR']
    apply IsIntegral.pow
    apply IsIntegral.prod
    intro x hx
    apply IsIntegral.prod
    intro y hy
    simp only [nodes, Multiset.mem_toFinset] at hx hy
    split
    · exact isIntegral_one
    · exact (scaled_inverse_integral hr ha hR' hx).sub (scaled_inverse_integral hr ha hR' hy)
  obtain ⟨m,hm⟩ := integral_rat hi
  rw [← hm,Rat.cast_intCast] at he
  refine ⟨m,?_,he⟩
  have hR0 : (R:ℂ) ≠ 0 := by exact_mod_cast (lt_trans zero_lt_one hpos).ne'
  have hne : (∏ x ∈ nodes A, ∏ y ∈ nodes A, a x y) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro x _
    apply Finset.prod_ne_zero_iff.mpr
    intro y _
    unfold a
    split
    · exact one_ne_zero
    · exact sub_ne_zero.mpr (fun eq => ‹x ≠ y› (inv_injective (mul_left_cancel₀ hR0 eq)))
  intro h
  rw [h,Int.cast_zero,discrPower_prod hr ha hR'] at he
  exact pow_ne_zero N hne he

theorem separation_product (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A)
    {R : ℂ} (hR : R^N = (p:ℂ)^k) :
    1 ≤ ∏ x ∈ nodes A, ∏ y ∈ nodes A, if x=y then (1:ℝ) else ‖R*x⁻¹-R*y⁻¹‖ := by
  obtain ⟨m,hm,he⟩ := discrPower_int hr ha
  have h := congrArg norm he
  rw [discrPower_prod hr ha hR,norm_pow,Complex.norm_intCast] at h
  simp only [norm_prod,apply_ite norm,norm_one] at h
  apply le_of_pow_le_pow_left₀ hr.2.2.1.ne'
  · exact Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by split <;> positivity
  rw [one_pow,h]
  exact_mod_cast (show (1:ℤ) ≤ |m| by have := abs_pos.mpr hm; omega)

#print axioms simple_roots
#print axioms separation_product
end Trinomial.FiniteApplication
