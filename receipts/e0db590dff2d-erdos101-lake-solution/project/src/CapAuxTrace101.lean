import Mathlib.Analysis.Real.Cardinality
import CapAuxGerm101
import Mathlib.FieldTheory.RatFunc.AsPolynomial
namespace CapAuxTrace101
open Filter Classical
noncomputable section

open CapScaleVal101 CapAuxRoot101 CapAuxGerm101
open Finset Polynomial
open scoped Cardinal
set_option maxHeartbeats 1200000

theorem closure_count {s:Set AC} (h:s.Countable) : Countable (Subfield.closure s) := by
  exact Cardinal.mk_le_aleph0_iff.mp ((Subfield.cardinalMk_closure_le_max _).trans
    (max_le (Cardinal.mk_le_aleph0_iff.mpr h) le_rfl))

def visible (F:Subfield AC) : Subfield G where
  carrier := {x | ∃f:ℕ→AC,(f:G)=x ∧ ∀ᶠ j in U, f j∈F}
  zero_mem' := ⟨fun _ => 0,rfl,Eventually.of_forall fun _=>F.zero_mem⟩
  one_mem' := ⟨fun _ => 1,rfl,Eventually.of_forall fun _=>F.one_mem⟩
  neg_mem' := by
    rintro _ ⟨f,rfl,hf⟩
    exact ⟨fun j=> -f j,rfl,hf.mono fun _ h=>F.neg_mem h⟩
  inv_mem' := by
    rintro _ ⟨f,rfl,hf⟩
    exact ⟨fun j=> (f j)⁻¹,rfl,hf.mono fun _ h=>F.inv_mem h⟩
  mul_mem' := by
    rintro _ _ ⟨f,rfl,hf⟩ ⟨g,rfl,hg⟩
    exact ⟨fun j=> f j*g j,rfl,(hf.and hg).mono fun _ h=>F.mul_mem h.1 h.2⟩
  add_mem' := by
    rintro _ _ ⟨f,rfl,hf⟩ ⟨g,rfl,hg⟩
    exact ⟨fun j=> f j+g j,rfl,(hf.and hg).mono fun _ h=>F.add_mem h.1 h.2⟩

theorem enlarge (F:Subfield AC) [Countable F] (x:G) :
    ∃F':Subfield AC,Countable F' ∧ visible F≤visible F' ∧ x∈visible F' := by
  obtain ⟨f,rfl⟩ := rep x
  let s := (F:Set AC) ∪ Set.range f
  have hs : s.Countable := (Set.countable_coe_iff.mp inferInstance).union (Set.countable_range f)
  refine ⟨Subfield.closure s,closure_count hs,?_,f,rfl,Eventually.of_forall fun j=>?_⟩
  · rintro _ ⟨g,rfl,hg⟩
    exact ⟨g,rfl,hg.mono fun _ h=>Subfield.subset_closure (.inl h)⟩
  · exact Subfield.subset_closure (.inr ⟨j,rfl⟩)

theorem algebraic_of_root {F:Subfield AC} {x:AC} {n:ℕ} (c:ℕ→F)
    (h:Root n (fun i=>(c i:AC)) x) : IsAlgebraic F x := by
  let p:F[X] := ∑ i∈range n,C (c i) * X^i
  have low : p.degree < n := by
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (by simp)).mpr ?_)
    intro i hi
    exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast mem_range.mp hi)
  refine ⟨X^n-p,sub_ne_zero.mpr ?_,?_⟩
  · intro eq
    have := congrArg degree eq
    rw [degree_X_pow] at this
    exact low.ne this.symm
  · rw [map_sub,map_pow,aeval_X,sub_eq_zero]
    refine h.trans ?_
    unfold p
    rw [map_sum]
    refine sum_congr rfl fun i _=>?_
    rw [map_mul,aeval_C,map_pow,aeval_X]
    rfl

theorem fresh (F:Subfield AC) [Countable F] :
    ∃z:ℂ,∀n:ℕ,∀c:ℕ→G,(∀i,c i∈visible F) →
      ¬Root n c (embed (algebraMap ℂ AC z)) := by
  have cnt := (Algebraic.countable F AC).preimage (algebraMap ℂ AC).injective
  have out : ∃z:ℂ,¬IsAlgebraic F (algebraMap ℂ AC z) := by
    by_contra! no
    exact (Set.not_countable_univ (α:=ℝ)) ((cnt.preimage Complex.ofReal_injective).mono (fun z _=>no z))
  obtain ⟨z,hz⟩ := out
  refine ⟨z,?_⟩
  intro n c hvis h
  change ∀i, ∃g:ℕ→AC,(g:G)=c i ∧ ∀ᶠ j in U, g j∈F at hvis
  choose f ef hf using hvis
  have eq : (fun i=>(f i:G))=c := funext ef
  have h' : Root n (fun i=>(f i:G)) ((fun _:ℕ=>algebraMap ℂ AC z):G) := by
    rw [eq];exact h
  have mem : ∀ᶠ j in U,∀i∈range n,f i j∈F :=
    (eventually_all_finset _).mpr (fun i _=>hf i)
  obtain ⟨j,hj,hm⟩ := ((root_iff.mp h').and mem).exists
  let u (i:ℕ) : F := if hi:i∈range n then ⟨f i j,hm i hi⟩ else 0
  apply hz
  apply algebraic_of_root (n:=n) u
  exact hj.trans (sum_congr rfl fun i hi=>by simp only [u,dif_pos hi])


end
end CapAuxTrace101
#print axioms CapAuxTrace101.closure_count
#print axioms CapAuxTrace101.enlarge
#print axioms CapAuxTrace101.algebraic_of_root
#print axioms CapAuxTrace101.fresh
