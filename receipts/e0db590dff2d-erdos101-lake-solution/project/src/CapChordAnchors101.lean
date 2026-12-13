import CapChordSigns101

namespace CapChordDual101
open CapBandPoly101 CapChordImplicit101 CapChordData101 CapChordWeb101 CapChordSmooth101
open CapChordLaw101
noncomputable section
open Classical Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {ι α β:Type} {E F G:Finset ι} {n m D J L p K:ℕ}
  {X Z P b:ι→ℂ} {Y:ℂ→ℂ} {f g:Poly}

open CapAnnulusSelect101 (trim count lift)
variable {U T:Finset ℂ}

def neighbor (E:Finset ι) (X Z:ι→ℂ) (x z:ℂ) :=
  ∃i∈E, X i=x ∧ Z i=z

theorem initial (h:Record D n E X Z P b Y) (den:n^2≤J*E.card) (pos:0<n) :
    ∃U⊆E.image X,n≤2*J*U.card ∧ ∀x∈U,n≤2*J*count E X x:=by
  obtain ⟨F,hf,mass,heavy⟩:=trim den h.nx
  refine ⟨F.image X,image_mono X hf,?_,heavy⟩
  have sz:F.card ≤ (F.image X).card*n:=by
    apply le_trans _ (Nat.mul_le_mul_left _ h.nz)
    rw [←card_product]
    exact card_le_card_of_injOn _ (fun _ hi=>mem_product.mpr
      ⟨mem_image_of_mem _ hi,mem_image_of_mem _ (hf hi)⟩) (h.xz.mono hf)
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.mul_assoc,←sq]
  exact mass.trans (Nat.mul_le_mul_left _ sz)

theorem anchor (h:Record D n E X Z P b Y) (hs:T.card≤D)
    (pos:0<n) (big:2*J*D≤n) (hU:n≤K*U.card) (heavy:∀x∈U,n≤J*count E X x) :
    ∃z∈E.image Z,z∉T ∧ ∃V⊆U,n≤K*(2*J)*V.card ∧ ∀x∈V,neighbor E X Z x z:=by
  let F:=E.filter (fun i=>X i∈U)
  let G:=F.filter (fun i=>Z i∉T)
  let B:=F.filter (fun i=>Z i∈T)
  have incl:G⊆E:=fun _ hi=>(mem_filter.mp (mem_filter.mp hi).1).1
  have low:U.card*n≤J*F.card:=by
    calc
      _ = ∑_∈U,n := by simp
      _ ≤ ∑x∈U,J*count F X x := by
        apply sum_le_sum
        intro x hx
        apply (heavy x hx).trans
        apply Nat.mul_le_mul_left
        apply card_le_card
        intro i hi
        obtain ⟨he,hx'⟩:=mem_filter.mp hi
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨he,hx' ▸ hx⟩,hx'⟩
      _ = J*F.card:=by
        rw [←mul_sum]
        congr 1
        exact (card_eq_sum_card_fiberwise (s:=F) (f:=X) (t:=U)
          (fun _ hi=>(mem_filter.mp hi).2)).symm
  have high:B.card≤U.card*D:=by
    apply le_trans _ (Nat.mul_le_mul_left _ hs)
    rw [←card_product]
    refine card_le_card_of_injOn _ ?_ (h.xz.mono (fun _ hi=>(mem_filter.mp (mem_filter.mp hi).1).1))
    intro i hi
    obtain ⟨hf,hz⟩:=mem_filter.mp hi
    exact mem_product.mpr ⟨(mem_filter.mp hf).2,hz⟩
  have total:B.card+G.card=F.card:=card_filter_add_card_filter_not _
  have large:U.card*n≤2*J*G.card:=by
    rw [←total] at low
    nlinarith only [low,Nat.mul_le_mul_left U.card big,Nat.mul_le_mul_left J high]
  have nz:G.Nonempty:=by
    have hu:0<U.card:=Nat.pos_of_mul_pos_left (pos.trans_le hU)
    exact card_pos.mp (Nat.pos_of_mul_pos_left ((Nat.mul_pos hu pos).trans_le large))
  obtain ⟨z,hz,hz'⟩:=many Z (fun _ hi=>mem_image_of_mem Z hi) nz
    ((card_le_card (image_mono Z incl)).trans h.nz)
  let W:=G.filter (fun i=>Z i=z)
  let V:=W.image X
  have eq:V.card=W.card:=by
    apply card_image_of_injOn
    intro i hi j hj he
    obtain ⟨ig,iz⟩:=mem_filter.mp hi
    obtain ⟨jg,jz⟩:=mem_filter.mp hj
    exact h.xz (incl ig) (incl jg) (Prod.ext he (iz.trans jz.symm))
  have zt:z∉T:=by
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hz
    exact (mem_filter.mp hi).2
  refine ⟨z,image_mono Z incl hz,zt,V,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
    exact (mem_filter.mp (mem_filter.mp (mem_filter.mp hi).1).1).2
  · rw [eq,Nat.mul_assoc]
    apply hU.trans
    apply Nat.mul_le_mul_left
    apply Nat.le_of_mul_le_mul_right _ pos
    exact large.trans ((Nat.mul_le_mul_left (2*J) hz').trans (le_of_eq (by unfold W;ring)))
  intro x hx
  obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
  exact ⟨i,incl (mem_filter.mp hi).1,rfl,(mem_filter.mp hi).2⟩
def price (J:ℕ) := (2*J*(2*(2*J))*(2*(2*J))*(2*(2*J)))*(2*J)

def slope (Y:ℂ→ℂ) (u v:ℂ) := (Y v-Y u)/(v-u)
def Tri (Y:ℂ→ℂ) (u v w:ℂ) := v≠u ∧ Y w-Y u-slope Y u v*(w-u)≠0

theorem three (h:Record D n E X Z P b Y) (den:n^2≤J*E.card) (hd:2≤D)
    (pos:0<n) (big:2*(2*J)*D≤n) :
    ∃F⊆E,n^2≤price J*F.card ∧ ∃u v w:ℂ,Tri Y u v w ∧
    ∀i∈F,neighbor E X Z (X i) u ∧ neighbor E X Z (X i) v ∧ neighbor E X Z (X i) w:=by
  obtain ⟨U,_,mu,heavy⟩:=initial h den pos
  obtain ⟨u,_,_,A,a,ma,ha⟩:=anchor h (T:=∅) (by simp) pos big mu heavy
  obtain ⟨v,_,ne,B,b',mb,hb⟩:=anchor h (T:={u}) (by simp;omega) pos big ma
    (fun x hx=>heavy x (a hx))
  have hv:v≠u:=by simpa using ne
  let s:=slope Y u v
  let c:=Y u-s*u
  obtain ⟨w,hw,out,W,w',mw,hw'⟩:=anchor h (h.thinZ s c) pos big mb
    (fun x hx=>heavy x (a (b' hx)))
  have span:Tri Y u v w:=by
    refine ⟨hv,?_⟩
    intro eq
    apply out
    refine mem_filter.mpr ⟨hw,?_⟩
    change Y w-Y u-s*(w-u)=0 at eq
    unfold c
    linear_combination eq
  have mass:=lift W mw (fun x hx=>heavy x (a (b' (w' hx))))
  refine ⟨_,filter_subset _ _,mass,u,v,w,span,?_⟩
  intro i hi
  have hW:=(mem_filter.mp hi).2
  exact ⟨ha _ (b' (w' hW)),hb _ (w' hW),hw' _ hW⟩

theorem right_dense (h:Record D n E X Z P b Y) (den:n^2≤J*E.card)
    (big:(2*J)*D<n) :
    ∃F⊆E,n^2≤2*J*F.card ∧ ∀z∈F.image Z,D<((E.filter (fun i=>Z i=z)).image X).card:=by
  obtain ⟨F,hf,mass,heavy⟩:=trim den h.nz
  refine ⟨F,hf,mass,?_⟩
  intro z hz
  have inj:Set.InjOn X (E.filter (fun i=>Z i=z)):=by
    intro i hi j hj he
    obtain ⟨ie,iz⟩:=mem_filter.mp hi
    obtain ⟨je,jz⟩:=mem_filter.mp hj
    exact h.xz ie je (Prod.ext he (iz.trans jz.symm))
  rw [card_image_of_injOn inj]
  exact Nat.lt_of_mul_lt_mul_left (big.trans_le (heavy z hz))
end
end CapChordDual101
#print axioms CapChordDual101.initial
#print axioms CapChordDual101.anchor
#print axioms CapChordDual101.three
#print axioms CapChordDual101.right_dense
