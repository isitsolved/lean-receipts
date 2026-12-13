import CapBackedAD101
import CapReinsert101
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.List.Dedup
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace CapAuxRows101
open CapChart101 CapVal101 CapAD101
open CapBall101 (Four Reorder convert)
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000

structure Bundle (V F K:Type) [Field F] [Field K] where
  ids : List V
  marks : List (Quad V)
  Y : V→XYZ→F
  real : FrameGraph ids marks Y
  thin : ThinLines ids Y
  quad : Quad V→Four V
  order : ∀e∈marks,Reorder (convert e) (quad e)
  role : V→Role
  aligned : ∀e∈marks,(quad e).Aligned role
  x : V→K
  y : V→K
  ratio : Quad V→K
  inc : ∀e∈marks,CapAffineSplit101.Incides x y (quad e)
  combo : ∀e∈marks,let z:=quad e
    x z.c=(1-ratio e)*x z.a+ratio e*x z.b ∧ y z.c=(1-ratio e)*y z.a+ratio e*y z.b
  away : ∀a∈ids,∀b∈ids,role a≠.D → role b≠.D → role a≠role b → x a≠x b
  inject : ∀a∈ids,∀b∈ids,role a≠.D → role b≠.D → x a=x b → y a=y b → a=b
  dirs : ∀a∈ids,∀b∈ids,role a=.D → role b=.D → y a=y b → a=b

variable {V F K:Type} [Field F] [Field K] (W:Bundle V F K)
  {a b c:V} {e f:Quad V} {H:ℕ}

def row (W:Bundle V F K) (a:V) : XYZ→K := fun i=>
  if i=0 then (if W.role a=.D then 1 else W.x a)
  else if i=1 then W.y a else if W.role a=.D then 0 else 1

def fix (W:Bundle V F K) (e:Quad V) : Quad V :=
  ⟨(W.quad e).a,(W.quad e).b,(W.quad e).c,(W.quad e).d⟩
def works (W:Bundle V F K) := W.marks.map (fix W)
def back (W:Bundle V F K) (e:Quad V) :=
  if h:∃f∈W.marks,fix W f=e then h.choose else e

theorem vp (he:e∈W.marks) (hz:attends (fix W e) a) : attends e a :=
  (W.order e he).2 _ hz

theorem properE (he:e∈W.marks) : proper (fix W e) := by
  have hh:=(W.order e he).1
  simp only [CapRoles101.Quad.Distinct] at hh
  simp [fix,proper,hh]

theorem vertices (he:e∈W.marks) :
    (fix W e).a∈W.ids ∧ (fix W e).b∈W.ids ∧ (fix W e).c∈W.ids ∧ (fix W e).d∈W.ids := by
  have hit (z) (hz:attends (fix W e) z) := incident_mem W.real he (vp W he hz)
  exact ⟨hit _ (.inl rfl),hit _ (.inr (.inl rfl)),hit _ (.inr (.inr (.inl rfl))),
    hit _ (.inr (.inr (.inr rfl)))⟩

theorem alignment (he:e∈W.marks) :
    W.role (fix W e).a=.A ∧ W.role (fix W e).b=.B ∧
    W.role (fix W e).c=.C ∧ W.role (fix W e).d=.D := W.aligned e he

theorem shared (he:e∈W.marks) (hf:f∈W.marks) (hne:a≠b)
    (ha:attends (fix W e) a) (hb:attends (fix W e) b)
    (ha':attends (fix W f) a) (hb':attends (fix W f) b) : e=f := by
  by_contra ne
  obtain ⟨z,hz,off⟩:=W.real.apart _ he _ hf ne
  have fe:=inner_of_attends (vp W hf ha') (vp W hf hb') hne
  have ee:=inner_of_attends (vp W he ha) (vp W he hb) hne
  obtain ⟨_,_,za⟩:=collinear_span W.real.g W.real.col he ee hz
  obtain ⟨_,_,fa⟩:=collinear_span W.real.g W.real.col hf fe (b:=f.a) (.inl rfl)
  obtain ⟨_,_,fb⟩:=collinear_span W.real.g W.real.col hf fe (b:=f.b) (.inr (.inl rfl))
  rw [orient_change_right fa fb,span_orient_zero za,mul_zero] at off
  exact off rfl
theorem injection (he:e∈W.marks) (hf:f∈W.marks) (eq:fix W e=fix W f) : e=f := by
  have ha:attends (fix W e) (fix W e).a:=.inl rfl
  have hb:attends (fix W e) (fix W e).b:=.inr (.inl rfl)
  have ne:(fix W e).a ≠ (fix W e).b:=(W.order e he).1.1
  exact shared W he hf ne ha hb (by rw [←eq];exact ha) (by rw [←eq];exact hb)

theorem nodup : (works W).Nodup :=
  W.real.nd.map_on (fun _ he _ hf=>injection W he hf)

theorem inverse (he:e∈W.marks) : back W (fix W e)=e := by
  have hx:∃f∈W.marks,fix W f=fix W e:=⟨e,he,rfl⟩
  rw [back,dif_pos hx]
  exact injection W hx.choose_spec.1 he hx.choose_spec.2

theorem recover (he:e∈works W) : back W e∈W.marks ∧ fix W (back W e)=e := by
  obtain ⟨a,ha,rfl⟩:=List.mem_map.mp he
  rw [inverse W ha]
  exact ⟨ha,rfl⟩

theorem unique : UniquePairs (works W) := by
  intro e he f hf p hp hq
  obtain ⟨a,ha,rfl⟩:=List.mem_map.mp he
  obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hf
  obtain ⟨_,_,ne⟩:=direct_data (properE W ha) (vertices W ha) (a:=p.1) (b:=p.2) hp
  obtain ⟨l,r⟩:=inner_attends (a:=p.1) (b:=p.2) (e:=fix W a) (.inl hp)
  obtain ⟨s,t⟩:=inner_attends (a:=p.1) (b:=p.2) (e:=fix W b) (.inl hq)
  exact congrArg (fix W) (shared W ha hb ne l r s t)

theorem marks : (works W).length=W.marks.length := List.length_map _

theorem affine (hu:W.role a≠.D) :
    row W a 0=W.x a ∧ row W a 1=W.y a ∧ row W a 2=1 := by
  simp [row,hu]

theorem infinity (hu:W.role a=.D) :
    row W a 0=1 ∧ row W a 1=W.y a ∧ row W a 2=0 := by
  simp [row,hu]

theorem points : DistinctPoints W.ids (row W) := by
  constructor
  · intro a _
    by_cases ha:W.role a=.D
    · exact ⟨0,by rw [(infinity W ha).1];exact one_ne_zero⟩
    exact ⟨2,by rw [(affine W ha).2.2];exact one_ne_zero⟩
  intro a ha b hb ne
  by_contra! same
  have xz:=same 0 2
  have yz:=same 1 2
  have xy:=same 0 1
  unfold wedge at xz yz xy
  by_cases A:W.role a=.D <;> by_cases B:W.role b=.D
  · apply ne (W.dirs _ ha _ hb A B _)
    simp [row,A,B] at xy
    exact (sub_eq_zero.mp xy).symm
  · simp [row,A,B] at xz
  · simp [row,A,B] at xz
  exact ne (W.inject _ ha _ hb A B (sub_eq_zero.mp (by simpa [row,A,B] using xz))
    (sub_eq_zero.mp (by simpa [row,A,B] using yz)))
theorem legal (he:e∈works W) : proper e ∧ e.a∈W.ids ∧ e.b∈W.ids ∧ e.c∈W.ids ∧ e.d∈W.ids := by
  obtain ⟨a,ha,rfl⟩:=List.mem_map.mp he
  exact ⟨properE W ha,vertices W ha⟩

theorem labels (he:e∈works W) :
    W.role e.a=.A ∧ W.role e.b=.B ∧ W.role e.c=.C ∧ W.role e.d=.D := by
  obtain ⟨a,ha,rfl⟩:=List.mem_map.mp he
  exact alignment W ha

theorem relations (he:e∈works W) :
    (∀i,row W e.c i=(1-W.ratio (back W e))*row W e.a i+W.ratio (back W e)*row W e.b i)
     ∧ ∃r:K,∀i,row W e.d i=r*(row W e.b i-row W e.a i) := by
  obtain ⟨a,ha,rfl⟩:=List.mem_map.mp he
  rw [inverse W ha]
  obtain ⟨A,B,C,D⟩:=alignment W ha
  obtain ⟨ia,ib,_,_⟩:=vertices W ha
  have dx:W.x (fix W a).b-W.x (fix W a).a≠0 :=
    sub_ne_zero.mpr (W.away _ ib _ ia (by rw [B];decide) (by rw [A];decide)
      (by rw [B,A];decide))
  obtain ⟨hx,hy⟩:=W.combo _ ha
  obtain ⟨b,h₁,h₂,_⟩:=W.inc _ ha
  have dy:W.y (fix W a).b-W.y (fix W a).a=
      W.y (fix W a).d*(W.x (fix W a).b-W.x (fix W a).a):=by
    unfold fix
    dsimp
    rw [h₁,h₂];ring
  constructor
  · intro i
    have h:i=0 ∨ i=1 ∨ i=2:=(by decide : ∀i:XYZ,i=0 ∨ i=1 ∨ i=2) i
    rcases h with rfl|rfl|rfl
    · simpa [row,A,B,C] using (show W.x (fix W a).c=
        (1-W.ratio a)*W.x (fix W a).a+W.ratio a*W.x (fix W a).b from hx)
    · simpa [row] using (show W.y (fix W a).c=
        (1-W.ratio a)*W.y (fix W a).a+W.ratio a*W.y (fix W a).b from hy)
    simp [row,A,B,C]
  refine ⟨(W.x (fix W a).b-W.x (fix W a).a)⁻¹,?_⟩
  intro i
  have h:i=0 ∨ i=1 ∨ i=2:=(by decide : ∀i:XYZ,i=0 ∨ i=1 ∨ i=2) i
  rcases h with rfl|rfl|rfl
  · simp [row,A,B,D,dx]
  · simp [row,dy]
    field_simp
  simp [row,A,B,D]

theorem true_ratio (he:e∈works W) : AffineEdge (row W) e (W.ratio (back W e)) := by
  obtain ⟨h,r,z⟩:=relations W he
  exact affine_data _ _ _ r h z

theorem col : CapProject101.Collinear (row W) (works W) := by
  intro e he z hz
  obtain ⟨h,r,zr⟩:=relations W he
  rcases (show attends e z from hz) with rfl|rfl|rfl|rfl
  · exact ⟨1,0,by simp⟩
  · exact ⟨0,1,by simp⟩
  · exact ⟨_,_,h⟩
  exact ⟨-r,r,fun i=>by rw [zr];ring⟩
theorem nonflat : CapProject101.NoFlat (row W) (works W) := by
  intro L sub ne a b _ same
  obtain ⟨e,he⟩:=List.exists_mem_of_ne_nil L ne
  refine ⟨e.d,?_⟩
  intro f hf
  obtain ⟨A,_,_,D⟩:=labels W (sub he)
  have D' := (labels W (sub hf)).2.2.2
  obtain ⟨_,_,cz⟩:=same _ he e.a (.inl rfl)
  obtain ⟨_,_,e₀⟩:=same _ he e.d (.inr (.inr (.inr rfl)))
  obtain ⟨_,_,f₀⟩:=same _ hf f.d (.inr (.inr (.inr rfl)))
  have orient:orient3 (row W e.a) (row W e.d) (row W f.d)=0:=by
    rw [orient_change_right e₀ f₀,span_orient_zero cz,mul_zero]
  have y:W.y f.d=W.y e.d:=by
    simp [orient3,wedge,row,A,D,D'] at orient
    exact sub_eq_zero.mp orient
  have eq:=W.dirs e.d (legal W (sub he)).2.2.2.2 f.d (legal W (sub hf)).2.2.2.2 D D' y.symm
  exact .inr (.inr (.inr eq))
end
end CapAuxRows101
#print axioms CapAuxRows101.injection
#print axioms CapAuxRows101.nodup
#print axioms CapAuxRows101.unique
#print axioms CapAuxRows101.points
#print axioms CapAuxRows101.true_ratio
#print axioms CapAuxRows101.col
#print axioms CapAuxRows101.nonflat
