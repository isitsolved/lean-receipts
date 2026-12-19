import SignedDiagonal104
import SignedEnlarge104

/-! Prepare an arbitrary selected signed axis as the first Euclidean block
without changing the defect or the total feature norm. All weights are
multiplied by the *same* positive number q, including omitted sites. -/
namespace Erdos104.Anchor.G2
open A0 A1 Finset Erdos104Valuation G1 Erdos104Greedy
open scoped Classical RealInnerProductSpace
noncomputable section
variable {α E:Type} {V:Finset α} {A:Finset E} {s:E→Finset α}
  {γ:ℝ} {P:α→ℂ × ℂ} {C:E→ℂ × ℂ} {k h:ℕ}
  (d:Frame V A s P C k h γ)

def Channel (a:d.Site→α⊕E→Frame.Name V) :=
  ∃ b:d.Site→α⊕E→Frame.Name V,∀ t i j,
    D3.edge (a t (.inl i)) (a t (.inl j)) (b t (.inl i)) (b t (.inl j))=d.pair t i j

theorem direct : Channel d d.major := ⟨d.minorLabel,fun _ _ _=>rfl⟩
theorem reverse : Channel d d.minorLabel :=
  ⟨d.major,fun _ _ _=>by unfold Frame.pair D3.edge;ring⟩
theorem both : Channel d d.left ∧ Channel d d.right := by
  constructor
  · refine ⟨d.right,?_⟩
    intro t i j
    unfold Frame.pair Frame.major Frame.minorLabel D3.edge
    split <;> ring
  refine ⟨d.left,?_⟩
  intro t i j
  unfold Frame.pair Frame.major Frame.minorLabel D3.edge
  split <;> ring

private theorem pay_scale {ι:Type} (L:Finset ι) (q:ℝ) (w f:ι→ℝ) :
    (∑t:L,(q*w t)*f t) = q*∑t∈L,w t*f t := by
  rw [mul_sum,←sum_coe_sort L]
  exact sum_congr rfl fun _ _=>mul_assoc _ _ _

variable {d} {T:Finset (Spot d.K)} {lo hi:Spot d.K→ℤ} {q R B:ℝ}

theorem bank (w:Frame.Window d T lo hi) (n:2≤V.card)
    (c:d.Site→Bool) (u:d.Site→Frame.Name V)
    (a:d.Site→α⊕E→Frame.Name V) (ok:Channel d a) (posq:0≤q)
    (rad:2*(q*∑t∈cells T lo hi,keep c t) ≤ R)
    (cost:3*(q*debt d (cells T lo hi) c u)+(V.card:ℝ)*R ≤ B) :
    let L:=cells T lo hi
    let x:=fun (t:L) (i:α)=>a t (.inl i)
    let U:=fun t:L=>q*keep c t
    ∃ (y:L→α→Frame.Name V) (m:α→ℝ),
      (∀i∈V,‖feature U x y i‖^2≤R) ∧
      (∀i∈V,∀j∈V,i≠j→0≤defect (feature U x y) m i j) ∧
      (∑i∈V,∑j∈V,|defect (feature U x y) m i j|)≤B := by
  let L:=cells T lo hi
  let x:=fun (t:L) (i:α)=>a t (.inl i)
  let U:=fun t:L=>q*keep c t
  obtain ⟨b,hb⟩:=ok
  let y:=fun (t:L) (i:α)=>b t (.inl i)
  let O:=fun t:L=>q*omitFee c t
  let I:=fun (t:L) (i:α)=>d.flag u t i
  let m:=Erdos104Valuation.height U O I
  let v:=feature U x y
  have pu:∀t,0≤U t:=fun _=>mul_nonneg posq (G1.pos _)
  have po:∀t,0≤O t:=fun _=>mul_nonneg posq (G1.pos _)
  have lm (i):0≤m i:=height_nonnegative U O I i pu po (fun _=>G1.pos _)
  have cap (i):‖v i‖^2≤R:=by
    rw [show ‖v i‖^2=2*∑t,U t from norm_feature U pu x y i]
    have s : (∑t,U t)=q*∑t∈L,keep c t := by
      rw [mul_sum,←sum_coe_sort L]
    rw [s]
    exact rad
  have eq (t:L) (i j:α): matchScore x y t i j=d.pair t i j := by
    rw [←hb]
    change (if a t (.inl i)=a t (.inl j) then (1:ℝ) else 0)+
      (if b t (.inl i)=b t (.inl j) then (1:ℝ) else 0)-1=_
    unfold D3.edge D3.bit
    split_ifs <;> rfl
  have calcD (i:α) (hi:i∈V) (j:α) (hj:j∈V) (ne:i≠j) :
      defect v m i j=q*lane d L c u (i,j) := by
    have bal : (∑t,U t*matchScore x y t i j)+(∑t,O t*matchScore x y t i j)=0 := by
      simp only [eq,U,O]
      rw [pay_scale L q (keep c) (fun t=>d.pair t i j),
          pay_scale L q (omitFee c) (fun t=>d.pair t i j),←mul_add,
          total_pair d L c (w.zero hi hj ne),mul_zero]
    refine (actual_defect U O pu x y I i j bal).trans ?_
    simp only [eq]
    exact pay_scale L q (omitFee c) (fun t=>d.pair t i j+d.flag u t i+d.flag u t j)
  have nn (i:α) (hi:i∈V) (j:α) (hj:j∈V) (ne:i≠j) :
      0≤defect v m i j := (mul_nonneg posq (lane_pos d L c u (i,j))).trans_eq
        (calcD i hi j hj ne).symm
  refine ⟨y,m,fun i _=>cap i,nn,?_⟩
  have paid:(∑ij∈Frame.pairSet V,defect v m ij.1 ij.2)=q*debt d L c u := by
    unfold debt
    rw [mul_sum]
    apply sum_congr rfl
    intro ij hij
    obtain ⟨m,ne⟩:=mem_filter.mp hij
    obtain ⟨ui,uj⟩:=mem_product.mp m
    exact calcD _ ui _ uj ne
  refine (diagonal v m n (fun i _=>lm i) (fun i _=>cap i) nn).trans ?_
  rw [←paid] at cost
  exact cost

end
end Erdos104.Anchor.G2
#print axioms Erdos104.Anchor.G2.bank