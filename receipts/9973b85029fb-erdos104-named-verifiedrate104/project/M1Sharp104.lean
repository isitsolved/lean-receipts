import Anchor104

/-! In the exact three-point setting, shape independence already excludes
all diametric pairs, even the pairs not named by the chosen minor. -/
namespace Erdos104.M1
open A0 Finset
open scoped Classical
noncomputable section

private theorem antipodal {x u y v : ℂ} (a:x*u=1) (b:y*v=1)
    (d:(x-y)*(u-v)=4) : x+y=0 := by
  have e:(x+y)^2=x*y*(4-(x-y)*(u-v))-
      ((y^2-x*y)*(x*u-1)+(x^2-x*y)*(y*v-1)) := by ring
  rw [a,b,d] at e
  exact sq_eq_zero_iff.mp (by simpa using e)

theorem diam_sum {p q r c : ℂ × ℂ} (a:unit p c) (b:unit q c) (u:unit r c)
    (d:chord p q=4) : chord q r=4-chord p r := by
  have h : ((p.1-c.1)-(q.1-c.1))*((p.2-c.2)-(q.2-c.2))=4 := by
    rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
    exact d
  unfold unit at a b u
  have x:=antipodal a b h
  have y:=antipodal ((mul_comm _ _).trans a) ((mul_comm _ _).trans b)
    ((mul_comm _ _).trans h)
  have x' : q.1 = 2*c.1-p.1 := by linear_combination x
  have y' : q.2 = 2*c.2-p.2 := by linear_combination y
  unfold A0.chord
  rw [x',y']
  linear_combination 2*a+2*u

private theorem scalar {x y:ℂ} (z:y=0 ∨ y=4 ∨ y=x ∨ y=4-x) :
    ∃c:ℂ,∀d:space,value y d = c * value x d := by
  have zero (d:space) : value 0 d=0 := (motion d).zero
  have four (d:space) : value 4 d=0 := by
    change deriv d 4=0
    simp only [show (4:ℂ)=1+1+1+1 by norm_num,map_add,
      show deriv d 1=0 from (motion d).one,zero_add]
  rcases z with rfl|rfl|rfl|rfl
  · exact ⟨0,fun d=>by rw [zero,zero_mul]⟩
  · exact ⟨0,fun d=>by rw [four,zero_mul]⟩
  · exact ⟨1,fun d=>(one_mul _).symm⟩
  refine ⟨-1,fun d=>?_⟩
  change deriv d (4-x) = -1*deriv d x
  rw [map_sub,show deriv d 4=0 from four d,zero_sub,neg_one_mul]

private theorem menu {p q r a b : ℂ × ℂ}
    (d:chord p q=4) (u:chord q r=4-chord p r)
    (aa:a=p ∨ a=q ∨ a=r) (bb:b=p ∨ b=q ∨ b=r) :
    ∃c:ℂ,∀z:space,value (chord a b) z = c * value (chord p r) z := by
  have symm (x y:ℂ × ℂ) : chord x y=chord y x := by unfold chord; ring
  have diag (x:ℂ × ℂ) : chord x x=0 := by simp [chord]
  apply scalar
  rcases aa with rfl|rfl|rfl <;> rcases bb with rfl|rfl|rfl
  · exact Or.inl (diag _)
  · exact Or.inr (.inl d)
  · exact Or.inr (.inr (.inl rfl))
  · exact Or.inr (.inl ((symm _ _).trans d))
  · exact Or.inl (diag _)
  · exact Or.inr (.inr (.inr u))
  · exact Or.inr (.inr (.inl (symm _ _)))
  · exact Or.inr (.inr (.inr ((symm _ _).trans u)))
  · exact Or.inl (diag _)

variable {α E:Type} {A:Finset E} {V:Finset α} {s:E→Finset α}
    {P:α→ℂ × ℂ} {C:E→ℂ × ℂ}

theorem Shape.sharp (g:Shape A s P) (ph:Physical A s V P C)
    (tri:∀e∈A,(s e).card=3) : M1.sharp s A P := by
  intro e he i hi j hj ne d
  have j' : j∈(s e).erase i := mem_erase.mpr ⟨ne.symm,hj⟩
  have sc : (((s e).erase i).erase j).card=1 := by
    rw [card_erase_of_mem j', card_erase_of_mem hi,tri e he]
  obtain ⟨m,hm⟩:=card_eq_one.mp sc
  have w : m∈((s e).erase i).erase j := by rw [hm]; exact mem_singleton_self _
  have r:=diam_sum (ph.hit _ he _ hi) (ph.hit _ he _ hj)
    (ph.hit _ he m (mem_erase.mp (mem_erase.mp w).2).2) d
  have loc (z:α) (hz:z∈s e) : P z=P i ∨ P z=P j ∨ P z=P m := by
    by_cases h:z=i
    · exact Or.inl (congrArg P h)
    by_cases k:z=j
    · exact Or.inr (.inl (congrArg P k))
    have l:z∈((s e).erase i).erase j:=mem_erase.mpr ⟨k,mem_erase.mpr ⟨h,hz⟩⟩
    rw [hm] at l
    exact Or.inr (.inr (congrArg P (mem_singleton.mp l)))
  obtain ⟨a,ha,b,hb,x,hx,y,hy,z⟩:=g e he
  obtain ⟨u,hu⟩:=menu d r (loc a ha) (loc b hb)
  obtain ⟨t,ht⟩:=menu d r (loc x hx) (loc y hy)
  obtain ⟨f,h,v⟩:=pair_dir z
  apply v
  rw [hu,hu,ht,ht]
  ring

end
end Erdos104.M1

#print axioms Erdos104.M1.Shape.sharp
