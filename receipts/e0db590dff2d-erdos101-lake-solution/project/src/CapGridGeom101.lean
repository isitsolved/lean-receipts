import CapGridLift101
namespace CapGridGeom101
open Filter Classical
noncomputable section

open Finset CapVal101 CapGridLift101 CapAD101
set_option maxHeartbeats 1000000
variable {ι:Type} {V:List ι} {E:List (Quad ι)} {W:ι→Vec} {l:Lens} {a b c:ι} {e:Quad ι}
def det (x y z t u v:ℝ) := (x-u)*(t-v)-(y-v)*(z-u)

theorem original (l:Lens) (x y z t u v:ℝ) :
    orient3 (l.pre x y) (l.pre z t) (l.pre u v)=det x y z t u v := by
  simp [det,orient3,wedge,Lens.pre]
  ring

theorem scaling {r s t:ℝ} {a b c x y z:Vec}
    (ha:∀i,r*x i=a i) (hb:∀i,s*y i=b i) (hc:∀i,t*z i=c i) :
    orient3 a b c=r*s*t*orient3 x y z := by
  simp only [orient3,wedge,←ha,←hb,←hc]
  ring

theorem normalized {a b c:Vec} (ha:l.h a≠0) (hb:l.h b≠0) (hc:l.h c≠0) :
    orient3 a b c=0 ↔ det (l.x a) (l.y a) (l.x b) (l.y b) (l.x c) (l.y c)=0 := by
  rw [scaling (l.lens_eq ha) (l.lens_eq hb) (l.lens_eq hc),original]
  exact mul_eq_zero_iff_left (mul_ne_zero (mul_ne_zero ha hb) hc)

theorem avoid (S:Finset ι) (f g:ι→ℝ) :
    ∃u:ℝ,∀i∈S,f i+u*g i=0 → f i=0 ∧ g i=0 := by
  obtain ⟨u,hu⟩ := Infinite.exists_notMem_finset (S.image (fun i => -f i/g i))
  refine ⟨u,?_⟩
  intro i hi e
  by_cases hg:g i=0
  · exact ⟨by simpa [hg] using e,hg⟩
  have he : -f i/g i=u := (div_eq_iff hg).mpr (by linarith)
  exact (hu (mem_image.mpr ⟨i,hi,he⟩)).elim

theorem pole (h:DistinctPoints V W) :
    ∃u v:ℝ,∀i∈V,W i 2+u*W i 0+v*W i 1≠0 := by
  obtain ⟨u,hu⟩ := avoid V.toFinset (fun i => W i 2) (fun i => W i 0)
  obtain ⟨v,hv⟩ := avoid V.toFinset (fun i => W i 2+u*W i 0) (fun i => W i 1)
  refine ⟨u,v,?_⟩
  intro i hi e
  have m := List.mem_toFinset.mpr hi
  obtain ⟨e',h₁⟩ := hv i m e
  obtain ⟨h₂,h₀⟩ := hu i m e'
  obtain ⟨j,hj⟩ := h.nz i hi
  fin_cases j <;> exact hj (by assumption)

theorem project (h:DistinctPoints V W) :
    ∃l:Lens, (∀i∈V,l.h (W i)≠0) ∧ Set.InjOn (fun i => l.x (W i)) (V.toFinset:Set ι) := by
  obtain ⟨u,v,hv⟩ := pole h
  let k : Lens := ⟨u,v,0⟩
  have hn (i) (hi:i∈V) : k.h (W i)≠0 := hv i hi
  let f (p:ι×ι) := k.x (W p.1)-k.x (W p.2)
  let g (p:ι×ι) := k.y (W p.1)-k.y (W p.2)
  obtain ⟨t,ht⟩ := avoid (V.toFinset ×ˢ V.toFinset) f g
  let l : Lens := ⟨u,v,t⟩
  have eq (i:ι) : l.x (W i)=k.x (W i)+t*k.y (W i) := by
    simp [l,k,Lens.x,Lens.h,Lens.y,add_div,mul_div_assoc]
  refine ⟨l,hv,?_⟩
  intro a ha b hb he
  change l.x (W a)=l.x (W b) at he
  rw [eq,eq] at he
  have h₁ : f (a,b)+t*g (a,b)=0 := by dsimp only [f,g];linarith
  obtain ⟨ex,ey⟩ := ht (a,b) (mem_product.mpr ⟨ha,hb⟩) h₁
  have xe : k.x (W a)=k.x (W b) := sub_eq_zero.mp ex
  have ye : k.y (W a)=k.y (W b) := sub_eq_zero.mp ey
  have ma := List.mem_toFinset.mp ha
  have mb := List.mem_toFinset.mp hb
  by_contra ne
  obtain ⟨i,j,neq⟩ := h.distinct a ma b mb ne
  apply neq
  unfold wedge
  rw [←k.lens_eq (hn a ma) i,←k.lens_eq (hn a ma) j,
    ←k.lens_eq (hn b mb) i,←k.lens_eq (hn b mb) j,xe,ye]
  ring

structure View (V:List ι) (W:ι→Vec) where
  l : Lens
  nz : ∀i∈V,l.h (W i)≠0
  sep : ∀a∈V,∀b∈V,l.x (W a)=l.x (W b) → a=b
  Y : ℝ→ℝ
  eqn : ∀a∈V,Y (l.x (W a))=l.y (W a)

theorem view (h:DistinctPoints V W) : Nonempty (View V W) := by
  obtain ⟨l,nz,ne⟩ := project h
  have sep (a) (ha:a∈V) (b) (hb:b∈V) : l.x (W a)=l.x (W b) → a=b :=
    ne (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hb)
  have aux (x:ℝ) : ∃y:ℝ,∀a∈V,l.x (W a)=x → y=l.y (W a) := by
    by_cases hit:∃a∈V,l.x (W a)=x
    · obtain ⟨a,ha,rfl⟩ := hit
      exact ⟨l.y (W a),fun b hb e => by rw [sep b hb a ha e]⟩
    exact ⟨0,fun b hb e => (hit ⟨b,hb,e⟩).elim⟩
  choose Y eq using aux
  exact ⟨⟨l,nz,sep,Y,fun a ha => eq _ a ha rfl⟩⟩

namespace View
variable (h:View V W)
def x (h:View V W) (i:ι) := h.l.x (W i)

theorem orient (ha:a∈V) (hb:b∈V) (hc:c∈V) :
    orient3 (W a) (W b) (W c)=0 ↔
      det (h.x a) (h.Y (h.x a)) (h.x b) (h.Y (h.x b)) (h.x c) (h.Y (h.x c))=0 := by
  unfold x
  rw [h.eqn _ ha,h.eqn _ hb,h.eqn _ hc]
  exact normalized (h.nz _ ha) (h.nz _ hb) (h.nz _ hc)

theorem on_line {m t:ℝ} (ha:a∈V) (hb:b∈V) (hc:c∈V)
    (ea:h.Y (h.x a)=m*h.x a+t) (eb:h.Y (h.x b)=m*h.x b+t)
    (ec:h.Y (h.x c)=m*h.x c+t) : orient3 (W a) (W b) (W c)=0 := by
  rw [h.orient ha hb hc,ea,eb,ec]
  unfold det
  ring

theorem thin (hl:ThinLines V W) :
    CapArc101.Thin h.Y (V.toFinset.image h.x) := by
  intro m t
  let P (a:ι) := h.Y (h.x a) = m*h.x a+t
  let S := V.toFinset.filter P
  have sub : CapArc101.line h.Y (V.toFinset.image h.x) m t ⊆ S.image h.x := by
    intro z hz
    obtain ⟨hz,eq⟩ := mem_filter.mp hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    exact mem_image_of_mem _ (mem_filter.mpr ⟨ha,eq⟩)
  apply ((card_le_card sub).trans card_image_le).trans
  by_cases small:S.card≤1
  · omega
  obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp (lt_of_not_ge small)
  have ma := List.mem_toFinset.mp (mem_filter.mp ha).1
  have mb := List.mem_toFinset.mp (mem_filter.mp hb).1
  apply le_trans _ (hl a ma b mb ne)
  rw [pop_filter]
  apply le_trans _ (List.toFinset_card_le _)
  apply card_le_card
  intro i hi
  obtain ⟨mi,eq⟩ := mem_filter.mp hi
  have mm := List.mem_toFinset.mp mi
  exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨mm,decide_eq_true
    (h.on_line mm ma mb eq (mem_filter.mp ha).2 (mem_filter.mp hb).2)⟩)
end View


end
end CapGridGeom101
#print axioms CapGridGeom101.project
#print axioms CapGridGeom101.View.orient
#print axioms CapGridGeom101.View.thin
