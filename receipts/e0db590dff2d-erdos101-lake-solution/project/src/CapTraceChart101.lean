import CapTraceField101
namespace CapTraceChart101
open Filter Classical
noncomputable section

open CapVal101 CapTraceForm101 CapTraceAtom101 CapAuxRows101 CapChart101 CapBits101 CapAD101
open Finset
set_option maxHeartbeats 1400000

abbrev Board (K:Type) [Field K] := Bundle Ref ℝ K
variable {K:Type} [Field K] {W:Board K} {t:K} {a b:Ref} {e:Quad Ref} {D:ℕ}
def live (W:Board K) (a:Ref) := a∈W.ids ∧ W.role a≠.D
def sky (W:Board K) (a:Ref) := a∈W.ids ∧ W.role a=.D
def abscissa (W:Board K) (t:K) (a:Ref) := W.x a+t*W.y a
def slope (W:Board K) (t:K) (a:Ref) := W.y a/(1+t*W.y a)

structure Chart (W:Board K) where
  t:K
  φ:K→+*ℂ
  Y:ℂ→ℂ
  reg:∀a∈W.ids,1+t*W.y a≠0
  inj:∀a b,live W a → live W b → abscissa W t a=abscissa W t b → a=b
  at_x:∀a,live W a → Y (φ (abscissa W t a)) = φ (W.y a)

theorem chart [Infinite K] (W:Board K) (φ:K→+*ℂ) : Nonempty (Chart W) := by
  let s:=W.ids.toFinset
  let f (p:Ref × Ref):=W.x p.1-W.x p.2
  let g (p:Ref × Ref):=W.y p.2-W.y p.1
  obtain ⟨u,hu⟩:=Infinite.exists_notMem_finset (((s ×ˢ s).image (fun p=>f p/g p)) ∪
    s.image (fun a=>(-1)/W.y a))
  have nz (a:Ref) (ha:a∈W.ids) : 1+u*W.y a≠0 := by
    intro hh
    have ne:W.y a≠0 := fun e=>by simp [e] at hh
    apply hu
    exact mem_union_right _ (mem_image.mpr ⟨a,List.mem_toFinset.mpr ha,
      (div_eq_iff ne).mpr (by linear_combination -hh)⟩)
  have inj (a b:Ref) (ha:live W a) (hb:live W b) (he:abscissa W u a=abscissa W u b) : a=b := by
    unfold abscissa at he
    have hy:W.y a=W.y b:=by
      by_contra nn
      apply hu
      apply mem_union_left
      refine mem_image.mpr ⟨(a,b),mem_product.mpr ⟨List.mem_toFinset.mpr ha.1,
        List.mem_toFinset.mpr hb.1⟩,?_⟩
      exact (div_eq_iff (sub_ne_zero.mpr (Ne.symm nn))).mpr (by dsimp [f,g];linear_combination he)
    exact W.inject _ ha.1 _ hb.1 ha.2 hb.2 (add_right_cancel (he.trans (by rw [hy]))) hy
  have aux (x:ℂ) : ∃y:ℂ,∀a,live W a → φ (abscissa W u a)=x → y=φ (W.y a) := by
    by_cases hit:∃a,live W a ∧ φ (abscissa W u a)=x
    · obtain ⟨a,ha,rfl⟩:=hit
      exact ⟨_,fun b hb h=>by rw [inj b a hb ha (φ.injective h)]⟩
    exact ⟨0,fun b hb h=>(hit ⟨b,hb,h⟩).elim⟩
  choose Y eq using aux
  exact ⟨⟨u,φ,Y,nz,inj,fun a ha=>eq _ _ ha rfl⟩⟩

theorem affine_row (ha:live W a) (t:K) :
    row W a=CapTraceAtom101.affine t (abscissa W t a) (W.y a) := by
  ext i;fin_cases i <;> simp [row,CapTraceAtom101.affine,abscissa,ha.2]

theorem sky_row (ha:sky W a) : row W a=dir (W.y a) := by
  ext i;fin_cases i <;> simp [row,dir,ha.2]

theorem viable (he:e∈works W) :
    live W e.a ∧ live W e.b ∧ live W e.c ∧ sky W e.d := by
  obtain ⟨_,a,b,c,d⟩:=legal W he
  obtain ⟨u,v,w,z⟩:=labels W he
  exact ⟨⟨a,by rw [u];decide⟩,⟨b,by rw [v];decide⟩,⟨c,by rw [w];decide⟩,d,z⟩

theorem along (he:e∈works W) :
    ∃b:K,W.y e.a=W.y e.d*W.x e.a+b ∧ W.y e.b=W.y e.d*W.x e.b+b ∧
      W.y e.c=W.y e.d*W.x e.c+b := by
  obtain ⟨i,h,rfl⟩:=List.mem_map.mp he
  exact W.inc i h

namespace Chart
variable (C:Chart W)
def x (C:Chart W) (a:Ref):=C.φ (abscissa W C.t a)
def p (C:Chart W) (a:Ref):=C.φ (slope W C.t a)
def offset (C:Chart W) (e:Quad Ref):=C.Y (C.x e.a)-C.p e.d*C.x e.a

theorem xinj (ha:live W a) (hb:live W b) (h:C.x a=C.x b) : a=b :=
  C.inj _ _ ha hb (C.φ.injective h)

theorem pinj (ha:sky W a) (hb:sky W b) (h:C.p a=C.p b) : a=b := by
  have m:=C.φ.injective h
  have eq:=(div_eq_div_iff (C.reg _ ha.1) (C.reg _ hb.1)).mp m
  exact W.dirs _ ha.1 _ hb.1 ha.2 hb.2 (by linear_combination eq)

theorem marks_on (he:e∈works W) :
    C.Y (C.x e.a)=C.p e.d*C.x e.a+C.offset e ∧
    C.Y (C.x e.b)=C.p e.d*C.x e.b+C.offset e ∧
    C.Y (C.x e.c)=C.p e.d*C.x e.c+C.offset e := by
  obtain ⟨a,b,c,d⟩:=viable he
  obtain ⟨z,za,zb,zc⟩:=along he
  have formula (i:Ref) (hi:live W i) (eq:W.y i=W.y e.d*W.x i+z) :
      C.Y (C.x i)-C.p e.d*C.x i=C.φ (z/(1+C.t*W.y e.d)) := by
    rw [x,C.at_x _ hi,p,←map_mul,←map_sub]
    apply congrArg C.φ
    unfold slope abscissa
    have hn:=C.reg _ d.1
    rw [div_mul_eq_mul_div,sub_div' hn]
    congr 1
    linear_combination eq
  exact ⟨sub_eq_iff_eq_add'.mp rfl,
    sub_eq_iff_eq_add'.mp ((formula _ b zb).trans (formula _ a za).symm),
    sub_eq_iff_eq_add'.mp ((formula _ c zc).trans (formula _ a za).symm)⟩
end Chart


end
end CapTraceChart101
#print axioms CapTraceChart101.chart
#print axioms CapTraceChart101.affine_row
#print axioms CapTraceChart101.sky_row
#print axioms CapTraceChart101.viable
#print axioms CapTraceChart101.along
#print axioms CapTraceChart101.Chart.xinj
#print axioms CapTraceChart101.Chart.pinj
#print axioms CapTraceChart101.Chart.marks_on
