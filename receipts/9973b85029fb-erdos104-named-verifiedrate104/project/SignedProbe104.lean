import LayerFeatures104
import GreedyCenter
import D3Bill104

/-! Single-class tests are coordinate projections of the *same* feature.
The operator constant below is one, independent of the Gram cutoff. -/
namespace Erdos104.Anchor.G2
open Erdos104Valuation Erdos104Greedy Finset
open scoped Classical
noncomputable section

variable {α β I J X:Type}
def level (V:Finset α) (a:α→β) (y:β) :=
  (V.card:ℝ)⁻¹ * ∑ i∈V, D3.bit (a i=y)

def probe (V:Finset α) (a:α→β) (y:β) (i:α) :=
  D3.bit (a i=y) - level V a y

theorem probe_cap (V:Finset α) (a:α→β) (y:β) (i:α) :
    (probe V a y i)^2≤1 := by
  have hi (j:α) : 0≤D3.bit (a j=y) ∧ D3.bit (a j=y)≤1 := by
    unfold D3.bit
    split <;> norm_num
  have n:0≤level V a y := mul_nonneg (by positivity) (sum_nonneg fun j _=>(hi j).1)
  have u:level V a y≤1:=by
    have s:=sum_le_sum (s:=V) (fun j _=>(hi j).2)
    rw [sum_const,nsmul_eq_mul,mul_one] at s
    by_cases p:V.card=0
    · simp [level,p]
    rw [level,inv_mul_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero p) : 0<(V.card:ℝ)),mul_one]
    exact s
  unfold probe
  obtain ⟨h₁,h₂⟩:=hi i
  nlinarith only [mul_nonneg (show 0≤1-(D3.bit (a i=y)-level V a y) by linarith)
    (show 0≤1+(D3.bit (a i=y)-level V a y) by linarith)]

private theorem coeff {J I:Type} (L:Finset I) (f:I→EuclideanSpace ℝ J) (a:J) :
    (∑i∈L,f i) a = ∑i∈L,f i a :=
  map_sum (PiLp.projₗ (𝕜:=ℝ) 2 (fun _:J=>ℝ) a) f L

variable [Fintype I] [Fintype β] [DecidableEq β]
  (V:Finset α) (w:I→ℝ) (a b:I→α→β)

private theorem project_point (i:α) (t:I) (y:β) :
    (feature w a b i - mean V (feature w a b)) (t,Sum.inl y) =
      Real.sqrt (w t)*probe V (a t) y i := by
  have z (j:α) : feature w a b j (t,Sum.inl y)=
      Real.sqrt (w t)*D3.bit (a t j=y) := by
    change (if y=a t j then Real.sqrt (w t) else 0)=_
    by_cases e:a t j=y
    · simp [e,D3.bit]
    simp [e,Ne.symm e,D3.bit]
  rw [PiLp.sub_apply,mean,PiLp.smul_apply,smul_eq_mul,coeff]
  simp only [z,probe,level,←mul_sum]
  ring

theorem project [Fintype J] {T:J→I} (inj:Function.Injective T)
    (y:J→β) {v:ℝ} (pv:0≤v) (wt:∀j,w (T j)=v) (f:X→α) (L:Finset X) :
    ∑j:J,v*(∑x∈L,probe V (a (T j)) (y j) (f x))^2 ≤
      ‖∑x∈L,(feature w a b (f x)-mean V (feature w a b))‖^2 := by
  let U:=∑x∈L,(feature w a b (f x)-mean V (feature w a b))
  let pos : J → I × (β⊕β) := fun j => (T j,Sum.inl (y j))
  have h:Function.Injective pos:=fun i j eq=>inj (congrArg Prod.fst eq)
  have q (j:J): ‖U (pos j)‖^2 =
      v*(∑x∈L,probe V (a (T j)) (y j) (f x))^2 := by
    unfold U pos
    rw [coeff]
    simp only [project_point,wt,←mul_sum,Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt pv]
  change _≤‖U‖^2
  rw [EuclideanSpace.norm_sq_eq]
  simp_rw [←q]
  rw [←sum_image (f:=fun i=>‖U i‖^2) h.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _=>sq_nonneg _

end
end Erdos104.Anchor.G2
#print axioms Erdos104.Anchor.G2.project