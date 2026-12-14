import SupportGroup8Factor
import TransformedGap
import RootSeparation
import RowSelection8

/-! §7. Descend the factor with roots Y = Q/X^E from ℂ to ℤ by its
elementary symmetric functions. Divisibility by both the transformed
polynomial and the pulled-back factor follows by simple roots. -/
noncomputable section
open Polynomial Trinomial.LabelSupport
namespace Trinomial.FiniteApplication
variable {p H E L N k : ℕ} {s : ℤ} {A B : ℤ[X]}

lemma integral_root_polynomial {Y : Multiset ℂ}
    (hi : ∀ i, i ≤ Y.card → ∃ a : ℤ, Y.esymm i = (a:ℂ)) :
    ∃ P : ℤ[X], P.Monic ∧ (cpoly P).roots = Y := by
  let T := (Y.map (fun y => X - C y)).prod
  have hm : T.Monic := monic_multisetProd_X_sub_C Y
  have hr : T.roots = Y := roots_multiset_prod_X_sub_C Y
  have hd : T.natDegree = Y.card := (IsAlgClosed.splits T).natDegree_eq_card_roots.trans
    (congrArg Multiset.card hr)
  have hT : T ∈ lifts (Int.castRingHom ℂ) := by
    apply (lifts_iff_coeff_lifts T).mpr
    intro i
    by_cases h : i ≤ T.natDegree
    · obtain ⟨a,ha⟩ := hi (T.natDegree-i) (by omega)
      refine ⟨(-1:ℤ)^(T.natDegree-i)*a,?_⟩
      rw [coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits T) h,hr,ha,hm.leadingCoeff]
      simp
    · exact ⟨0,by rw [map_zero,coeff_eq_zero_of_natDegree_lt (by omega)]⟩
  obtain ⟨P,hP⟩ := (mem_lifts T).mp hT
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  refine ⟨P,hinj.monic_map_iff.mpr (by rw [hP]; exact hm),?_⟩
  rw [cpoly,hP,hr]

lemma divides_from_complex_roots {P T : ℤ[X]} (hm : P.Monic)
    (hn : (cpoly P).roots.Nodup)
    (h : ∀ t ∈ (cpoly P).roots, T.eval₂ (Int.castRingHom ℂ) t = 0) : P ∣ T := by
  have hd : cpoly P ∣ cpoly T := by
    by_cases ht : cpoly T = 0
    · rw [ht]; exact dvd_zero _
    apply (IsAlgClosed.splits (cpoly P)).dvd_of_roots_le_roots
      (hm.map (Int.castRingHom ℂ)).ne_zero
    apply (Multiset.le_iff_subset hn).mpr
    intro t ht'
    rw [mem_roots ht,IsRoot.def,cpoly,eval_map]
    exact h t ht'
  apply (modByMonic_eq_zero_iff_dvd hm).mp
  apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
  rw [Polynomial.map_zero,map_modByMonic _ hm,modByMonic_eq_zero_iff_dvd (hm.map _)]
  exact hd

/-- Both identities are useful locally: the second proves the unit
constant without requiring any choice of a local root or embedding. -/
structure TransformedFactors (A : ℤ[X]) (s : ℤ) (L E Q : ℕ) (A₁ B₁ : ℤ[X]) : Prop where
  monic : A₁.Monic
  product : A₁ * B₁ = transformed L E Q s
  pullback : A₁ ∣ A.comp (1 + C s * X^L)
  roots : (cpoly A₁).roots = yRoots A Q E
  constant : A₁.coeff 0 = 1 ∨ A₁.coeff 0 = -1

theorem transformed_factors (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A)
    (hu : (A.eval 1).natAbs = 1) (hN : N=L*E) (hk : k=L*H) :
    ∃ A₁ B₁, TransformedFactors A s L E (p^H) A₁ B₁ := by
  obtain ⟨P,hm,hP⟩ := integral_root_polynomial (yRoots_integral hr ha hu hN hk).1
  have hl : 0 < L := Nat.pos_of_mul_pos_right ((show 0 < N from hr.2.2.1).trans_eq hN)
  let y := auxY (p^H) E
  have hy (z : ℂ) (hz : z ∈ (cpoly A).roots) : 1 + (s:ℂ) * y z ^ L = z := by
    rw [← (auxY_formula hr ha hN hk hz).2.2]
    ring
  have hn : (cpoly P).roots.Nodup := by
    rw [hP,yRoots]
    apply Multiset.Nodup.map_on _ (simple_roots hr ha)
    intro a ha' b hb hab
    change y a = y b at hab
    exact (hy a ha').symm.trans (by rw [hab,hy b hb])
  have hd : P ∣ transformed L E (p^H) s := by
    apply divides_from_complex_roots hm hn
    intro t ht
    rw [hP] at ht
    obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp ht
    rw [transformed,eval₂_sub,eval₂_mul,eval₂_X,eval₂_pow,eval₂_add,eval₂_one,
      eval₂_mul,eval₂_C,eval₂_pow,eval₂_X,eval₂_C,Int.coe_castRingHom]
    simp only [Int.cast_natCast]
    change y z * (1 + (s:ℂ) * y z ^ L)^E - ((p^H:ℕ):ℂ) = 0
    rw [hy z hz,sub_eq_zero]
    exact (auxY_formula hr ha hN hk hz).2.1
  have hd' : P ∣ A.comp (1 + C s * X^L) := by
    apply divides_from_complex_roots hm hn
    intro t ht
    rw [hP] at ht
    obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp ht
    rw [eval₂_comp,eval₂_add,eval₂_one,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X]
    change A.eval₂ (Int.castRingHom ℂ) (1 + (s:ℂ)*y z ^ L) = 0
    rw [hy z hz,← eval_map]
    exact (mem_roots (ha.monic.map (Int.castRingHom ℂ)).ne_zero).mp hz
  obtain ⟨B₁,hB⟩ := hd
  refine ⟨P,B₁,hm,hB.symm,hd',hP,?_⟩
  have hd0 := eval_dvd (x:=0) hd'
  rw [eval_comp,eval_add,eval_one,eval_mul,eval_pow,eval_X,zero_pow hl.ne',
    mul_zero,add_zero,← coeff_zero_eq_eval_zero] at hd0
  have hunit := Int.natAbs_dvd_natAbs.mpr hd0
  rw [hu] at hunit
  have := Nat.eq_one_of_dvd_one hunit
  omega

theorem RowPair.transformed_factors {u v : ℕ} (hr : (p,s,N,k) ∈ remaining)
    (f : RowPair p s N k A B L E H u v) :
    ∃ A₁ B₁, TransformedFactors A s L E (p^H) A₁ B₁ :=
  FiniteApplication.transformed_factors hr f.left f.unit f.splitN f.splitk

#print axioms integral_root_polynomial
#print axioms transformed_factors
#print axioms RowPair.transformed_factors
end Trinomial.FiniteApplication
