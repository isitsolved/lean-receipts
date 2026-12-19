import SignedRoster104

/-! A per-record estimate for G1 with literal labels and no measure
assumption. If at most one endpoint is off the chosen primary class
and no pair agrees in both labels, the entire record costs zero. -/
namespace Erdos104.Anchor.G1
open Finset D3
open scoped Classical
noncomputable section

variable {Y X:Type}
def dual (i j u v:Y) := bit (i=j ∧ u=v)
def away (a i j:Y) := bit (i≠a ∧ j≠a)
def pay (a i j u v:Y) := edge i j u v + bit (i≠a) + bit (j≠a)

theorem pos (q:Prop) : 0 ≤ bit q := by unfold bit;split<;>norm_num
theorem one (q:Prop) : bit q ≤ 1 := by unfold bit;split<;>norm_num

theorem clean {a i j u v c d:Y}
    (x:i=c ↔ u≠d) (y:j=c ↔ v≠d) (ca:c=a)
    (no:¬(i=j ∧ u=v)) (low:¬(i≠a ∧ j≠a)) : pay a i j u v=0 := by
  subst c
  by_cases p:i=a
  · by_cases q:j=a
    · have k:u≠v:=fun e=>no ⟨p.trans q.symm,e⟩
      simp [pay,edge,bit,p,q,k]
    have w:v=d:=by_contradiction fun ne=>q (y.mpr ne)
    norm_num [pay,edge,bit,p,q,w,x.mp p,Ne.symm q]
  have q:j=a:=by_contradiction fun h=>low ⟨p,h⟩
  have w:u=d:=by_contradiction fun ne=>p (x.mpr ne)
  have n:d≠v:=(y.mp q).symm
  norm_num [pay,edge,bit,q,p,w,n]

private theorem local_bill {a i j k u v w c d:Y}
    (x:i=c ↔ u≠d) (y:j=c ↔ v≠d) (z:k=c ↔ w≠d) :
    (pay a i j u v+pay a i k u w+pay a j k v w)/3 ≤
      3*((dual i j u v + dual i k u w + dual j k v w) +
        (away a i j + away a i k + away a j k)) := by
  let cost:ℝ := (dual i j u v + dual i k u w + dual j k v w) +
    (away a i j + away a i k + away a j k)
  have ub (p q r s:Y) : pay a p q r s ≤ 3 := by
    unfold pay edge
    linarith only [one (p=q),one (r=s),one (p≠a),one (q≠a)]
  change _≤3*cost
  by_cases big:1≤cost
  · linarith only [ub i j u v,ub i k u w,ub j k v w,big]
  have small :
      ¬(i=j ∧ u=v) ∧ ¬(i=k ∧ u=w) ∧ ¬(j=k ∧ v=w) ∧
      ¬(i≠a ∧ j≠a) ∧ ¬(i≠a ∧ k≠a) ∧ ¬(j≠a ∧ k≠a) := by
    have u₁:=pos (i=j ∧ u=v)
    have u₂:=pos (i=k ∧ u=w)
    have u₃:=pos (j=k ∧ v=w)
    have v₁:=pos (i≠a ∧ j≠a)
    have v₂:=pos (i≠a ∧ k≠a)
    have v₃:=pos (j≠a ∧ k≠a)
    unfold cost dual away at big
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> intro e <;> apply big <;>
      (have b := show bit _ = 1 from if_pos e
       linarith only [u₁,u₂,u₃,v₁,v₂,v₃,b])
  obtain ⟨pq,pr,qr,l,m,n⟩:=small
  have same {p q r s:Y} (p₁:p=c ↔ r≠d) (p₂:q=c ↔ s≠d)
      (g:¬(p=q ∧ r=s)) (t:p=a) (h:q=a) : c=a := by
    by_contra ne
    have e:r=d:=by_contradiction fun v=>ne ((p₁.mpr v).symm.trans t)
    have f:s=d:=by_contradiction fun v=>ne ((p₂.mpr v).symm.trans h)
    exact g ⟨t.trans h.symm,e.trans f.symm⟩
  have ca:c=a := by
    by_cases p:i=a
    · by_cases q:j=a
      · exact same x y pq p q
      exact same x z pr p (by_contradiction fun b=>n ⟨q,b⟩)
    exact same y z qr (by_contradiction fun b=>l ⟨p,b⟩) (by_contradiction fun b=>m ⟨p,b⟩)
  rw [clean x y ca pq l,clean x z ca pr m,clean y z ca qr n]
  simp only [cost,dual,away,bit,if_neg pq,if_neg pr,if_neg qr,if_neg l,if_neg m,if_neg n]
  norm_num

theorem three {G H:Axis X Y} (c:Cross G H) (a:Y) (e:X) :
    J G H a e ≤ 3*
      ((dual (G.p e) (G.q e) (H.p e) (H.q e) +
        dual (G.p e) (G.r e) (H.p e) (H.r e) +
        dual (G.q e) (G.r e) (H.q e) (H.r e)) +
        (away a (G.p e) (G.q e)+away a (G.p e) (G.r e)+away a (G.q e) (G.r e))) := by
  have h:=local_bill (a:=a) (c.p e) (c.q e) (c.r e)
  apply le_trans _ h
  unfold J T I pay
  exact le_of_eq (by ring)

end
end Erdos104.Anchor.G1
#print axioms Erdos104.Anchor.G1.three
