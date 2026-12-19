import CapAuxX101
namespace CapAuxScale101
open Filter Classical
noncomputable section

open CapScaleVal101 CapVal101 CapAD101 WithZero Valuation.HasExtension
open Finset Module
set_option maxHeartbeats 1500000
variable {K L:Type} [Field K] [Field L] [Algebra RF K] [Algebra RF L]
  [FiniteDimensional RF K] [FiniteDimensional RF L] [Algebra K L] [IsScalarTower RF K L]

def fac (K:Type) [Field K] [Algebra RF K] := (finrank RF K).factorial
def D (K:Type) [Field K] [Algebra RF K] [FiniteDimensional RF K]
    (x:K) (p:Option ℂ) (σ:K→ₐ[RF]AC) := debt (place (tower (rational ℂ) AC K (p,σ))) x

theorem compare {Γ:Type} [LinearOrderedCommGroupWithZero Γ]
    (w:Valuation RF ℤᵐ⁰) (v:Valuation AC Γ) [w.HasExtension v] (σ:L→ₐ[RF]AC) (x:K) :
    pull w v σ (algebraMap K L x)^fac K = pull w v (σ.comp (IsScalarTower.toAlgHom RF K L)) x^fac L := by
  rw [pull_apply,pull_apply,←map_pow,←map_pow,←val_map_eq_iff w v,
    map_pow (algebraMap RF AC),map_pow (algebraMap RF AC),v.map_pow,v.map_pow,rep_spec,rep_spec,pow_right_comm]
  rfl

omit [FiniteDimensional RF K] [FiniteDimensional RF L] in
theorem nat (n:ℕ) (a:ℤ) : (n • a).toNat=n*a.toNat := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul,Nat.succ_mul]
    have h : n • a = (n:ℤ)*a := nsmul_eq_mul _ _
    rcases le_total 0 a with ha|ha
    · have : 0 ≤ n • a := h.symm ▸ mul_nonneg (Int.natCast_nonneg _) ha
      omega
    · have : n • a ≤ 0 := h.symm ▸ mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) ha
      omega

theorem at_point (x:K) (p:Option ℂ) (σ:L→ₐ[RF]AC) :
    fac K * D L (algebraMap K L x) p σ =
      fac L * D K x p (σ.comp (IsScalarTower.toAlgHom RF K L)) := by
  by_cases hx:x=0
  · simp [hx,D,debt]
  have hn := (map_ne_zero_iff _ (algebraMap K L).injective).mpr hx
  have h := congrArg WithZero.log (compare (rational ℂ p) (prolongRing (rational ℂ) AC p).valuation σ x)
  simp only [WithZero.log_pow] at h
  simp only [D,debt,if_neg hn,if_neg hx,pole,ord_place,neg_neg,tower]
  rw [← nat,← nat,h]

theorem restrict_sum (f:(K→ₐ[RF]AC)→ℕ) :
    (∑ σ:L→ₐ[RF]AC, f (σ.comp (IsScalarTower.toAlgHom RF K L))) =
      finrank K L * ∑ σ:K→ₐ[RF]AC,f σ := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap RF K).injective
  have : FiniteDimensional K L := FiniteDimensional.right RF K L
  rw [Fintype.sum_equiv algHomEquivSigma (fun σ:L→ₐ[RF]AC => _) (fun σ => f σ.1),
    ← Finset.univ_sigma_univ, Finset.sum_sigma, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun σ _ => ?_
    let : Algebra K AC := σ.toRingHom.toAlgebra
    simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul]
    congr
    exact AlgHom.card K L AC
  · intro σ
    rfl

theorem fiber (x:K) (p:Option ℂ) :
    fac K * ∑ σ:L→ₐ[RF]AC, D L (algebraMap K L x) p σ =
      fac L * finrank K L * ∑ σ:K→ₐ[RF]AC, D K x p σ := by
  rw [mul_assoc,← restrict_sum]
  simp only [Finset.mul_sum,at_point]

def base (K:Type) [Field K] [Algebra RF K] [FiniteDimensional RF K] (x:K) :=
  ((ffDiv K).supp x).toFinset.image Prod.fst

theorem local_sum {s:Finset (Option ℂ)} (x:K) (h:base K x⊆s) :
    sizeH (ffDiv K) x = ∑ p∈s,∑ σ:K→ₐ[RF]AC,D K x p σ := by
  let v := fun p => place (tower (rational ℂ) AC K p)
  let f := fun p => debt (v p) x
  let H := ffDiv K
  unfold sizeH mass
  rw [← List.sum_toFinset _ (H.nd x)]
  change ∑ q∈(H.supp x).toFinset, f q = _
  rw [←Finset.sum_product' s univ (D K x)]
  change _ = ∑ q∈s ×ˢ univ, f q
  refine Finset.sum_subset ?_ ?_
  · intro p hp
    exact mem_product.mpr ⟨h (mem_image_of_mem _ hp),mem_univ _⟩
  · intro p _ hp
    by_cases hx:x=0
    · simp [f,debt,hx]
    have z : (v p).ord x = 0 := H.off x hx p (mt List.mem_toFinset.mpr hp)
    simp [f,debt,pole,z]

theorem scale (x:K) :
    fac K * sizeH (ffDiv L) (algebraMap K L x) =
        fac L * finrank K L * sizeH (ffDiv K) x := by
  let s := base K x ∪ base L (algebraMap K L x)
  rw [local_sum (s:=s) _ subset_union_right,local_sum (s:=s) _ subset_union_left]
  rw [Finset.mul_sum,Finset.mul_sum (s:=s) (a:=fac L*finrank K L)]
  exact sum_congr rfl (fun p _ => fiber x p)

theorem scale_exists (K L:Type) [Field K] [Field L] [Algebra RF K] [Algebra RF L]
    [FiniteDimensional RF K] [FiniteDimensional RF L] [Algebra K L] [IsScalarTower RF K L] :
    ∃c:ℕ,0<c ∧ ∀x:K,fac K * sizeH (ffDiv L) (algebraMap K L x) = c * sizeH (ffDiv K) x := by
  have : FiniteDimensional K L := FiniteDimensional.right RF K L
  exact ⟨fac L * finrank K L,Nat.mul_pos (Nat.factorial_pos _) finrank_pos,fun x=>scale x⟩

/-- All scalar heights rescale by the same positive integer ratio under a finite cover. -/
theorem extends_by {M N:IntermediateField RF AC} [FiniteDimensional RF M]
    [FiniteDimensional RF N] (hm:M≤N) : ∃c:ℕ,0<c ∧
    ∀x:M,fac M * sizeH (ffDiv N) (IntermediateField.inclusion hm x) = c * sizeH (ffDiv M) x := by
  let : Algebra M N := (IntermediateField.inclusion hm).toRingHom.toAlgebra
  have : IsScalarTower RF M N := IsScalarTower.of_algebraMap_eq'
    (RingHom.ext (fun x => ((IntermediateField.inclusion hm).commutes x).symm))
  exact scale_exists M N


end
end CapAuxScale101
#print axioms CapAuxScale101.fiber
#print axioms CapAuxScale101.scale
#print axioms CapAuxScale101.extends_by
