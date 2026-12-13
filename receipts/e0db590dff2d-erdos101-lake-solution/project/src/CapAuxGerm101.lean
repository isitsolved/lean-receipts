import CapAuxRoot101
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Algebra.AlgebraicCard
namespace CapAuxGerm101
open Filter Classical
noncomputable section

open CapScaleVal101 CapAuxRoot101
open Polynomial Finset
set_option maxHeartbeats 1200000

def ultra : Ultrafilter ℕ := Ultrafilter.of atTop
abbrev U := (ultra:Filter ℕ)
abbrev G := Germ U AC

theorem large : U ≤ atTop := Ultrafilter.of_le _
def embed : AC →+* G where
  toFun x := ((fun _ : ℕ => x):G)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem rep (x:G) : ∃f:ℕ→AC,(f:G)=x := by
  exact Germ.inductionOn x (fun f=>⟨f,rfl⟩)

theorem germ_sum {ι:Type} (s:Finset ι) (f:ι→ℕ→AC) :
    (∑i∈s,(f i:G)) = ((fun j=>∑ i∈s,f i j):G) := by
  induction s using Finset.induction_on with
  | empty => simp; rfl
  | @insert i s hi ih =>
    simp only [sum_insert hi, ih]
    rfl

theorem root_iff {n:ℕ} {c:ℕ→ℕ→AC} {x:ℕ→AC} :
    Root n (fun i => (c i:G)) (x:G) ↔ ∀ᶠj in U,Root n (fun i=>c i j) (x j) := by
  unfold Root
  have e (i:ℕ) : (c i:G)*(x:G)^i = ((fun j=>c i j*x j^i):G) := by
    rw [←Germ.coe_pow]
    rfl
  simp only [e]
  rw [germ_sum _ (fun i j=>c i j*x j^i),←Germ.coe_pow]
  exact Germ.coe_eq

theorem roots {F:Type} [Field F]
    (h:∀n:ℕ,0<n → ∀c:ℕ→F,∃x:F,Root n c x) : IsAlgClosed F := by
  apply IsAlgClosed.of_exists_root
  intro p hp hi
  obtain ⟨x,hx⟩ := h p.natDegree hi.natDegree_pos (fun i => -p.coeff i)
  refine ⟨x,?_⟩
  rw [eval_eq_sum_range,sum_range_succ,hp.coeff_natDegree,one_mul,hx]
  simp

theorem root_of_algebraic {F L:Type} [Field F] [Field L] [Algebra F L]
    {x:L} (h:IsAlgebraic F x) :
    ∃n:ℕ,0<n ∧ ∃c:ℕ→F, Root n (fun i => algebraMap F L (c i)) x := by
  have hi := isAlgebraic_iff_isIntegral.mp h
  let p := minpoly F x
  refine ⟨p.natDegree,minpoly.natDegree_pos hi,fun i=>-p.coeff i,?_⟩
  have eq : aeval x p = 0 := minpoly.aeval _ _
  have monic : p.Monic := minpoly.monic hi
  rw [aeval_eq_sum_range,sum_range_succ,monic.coeff_natDegree,one_smul,add_comm] at eq
  simpa [Root,Algebra.smul_def] using eq_neg_of_add_eq_zero_left eq


end
end CapAuxGerm101
#print axioms CapAuxGerm101.root_iff
#print axioms CapAuxGerm101.roots
#print axioms CapAuxGerm101.root_of_algebraic
