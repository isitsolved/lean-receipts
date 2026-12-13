import CapChordRegular101
import CapChordWebCount101

namespace CapChordLaw101
open CapBandPoly101 CapChordImplicit101 CapChordData101 CapChordWeb101 CapChordSmooth101
open CapChordRegular101 CapChordWebCount101 CapChordShapes101
noncomputable section
open Classical Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {ι α β:Type} {E F G:Finset ι} {n m D J L p K:ℕ}
  {X Z P b:ι→ℂ} {Y:ℂ→ℂ} {f g:Poly}

structure Smooth (D:ℕ) (E:Finset ι) (X P:ι→ℂ) (Y:ℂ→ℂ) (f:Poly) : Prop where
  deg:f.totalDegree≤D
  reg:∀i∈E,Regular f (jet Y f (X i))
  bend:∀i∈E,(jet Y f (X i)).v≠0
  trans:∀i∈E,(jet Y f (X i)).u≠P i

theorem smooth (hr:Ready D E X P Y) : ∃f,Smooth D E X P Y f:=by
  obtain ⟨f,_,hd,h⟩:=hr
  exact ⟨f,hd,fun i hi=>(h i hi).1,fun i hi=>(h i hi).2.1,fun i hi=>(h i hi).2.2⟩

theorem Smooth.sub (h:Smooth D E X P Y f) (hs:F⊆E) : Smooth D F X P Y f:=
  ⟨h.deg,fun i hi=>h.reg i (hs hi),fun i hi=>h.bend i (hs hi),fun i hi=>h.trans i (hs hi)⟩

def rule (X Z P:ι→ℂ) (Y:ℂ→ℂ) (f g:Poly) (i:ι) :=
  S (P i) (jet Y f (X i)) (jet Y g (Z i)) = 0

structure Laws (D n:ℕ) (E:Finset ι) (X Z P b:ι→ℂ) (Y:ℂ→ℂ) (f g:Poly) : Prop where
  recd:Record D n E X Z P b Y
  left:Smooth D E X P Y f
  right:Smooth D E Z P Y g
  law:∀i∈E,rule X Z P Y f g i

theorem Laws.sub (h:Laws D n E X Z P b Y f g) (hs:F⊆E) : Laws D n F X Z P b Y f g :=
  ⟨h.recd.sub hs,h.left.sub hs,h.right.sub hs,fun i hi=>h.law i (hs hi)⟩

theorem breakage (h:Record D n E X Z P b Y) (hf:Smooth D E X P Y f)
    (hg:Smooth D E Z P Y g) (bad:∀i∈E,¬rule X Z P Y f g i) (nz:E.Nonempty) :
    Nonempty (Panel D E X Z P):=by
  let C:Curves D:=⟨f,g,hf.deg,hg.deg⟩
  let mark (i:ι) (hi:i∈E) : Mark D:=⟨C,jet Y f (X i),jet Y g (Z i),P i,b i,
    hf.reg i hi,hg.reg i hi,⟨⟨h.vx i hi,hf.trans i hi⟩,⟨h.vz i hi,hg.trans i hi⟩,(h.diff i hi).symm⟩⟩
  obtain ⟨z,hz⟩:=nz
  let M (i:ι):Mark D:=if hi:i∈E then mark i hi else mark z hz
  refine ⟨C,M,?_,?_,?_,?_,?_⟩
  · intro i hi;rw [show M i=mark i hi from dif_pos hi]
  · intro i hi;rw [show M i=mark i hi from dif_pos hi];rfl
  · intro i hi;rw [show M i=mark i hi from dif_pos hi];rfl
  · intro i hi;rw [show M i=mark i hi from dif_pos hi]
  intro i hi
  rw [show M i=mark i hi from dif_pos hi]
  exact bad i hi
theorem laws (D J:ℕ) : ∃K N:ℕ,0<K ∧ ∀{ι:Type} {n:ℕ} {E:Finset ι}
    {X Z P b:ι→ℂ} {Y:ℂ→ℂ},N≤n → n^2≤J*E.card → Record D n E X Z P b Y →
    ∃F⊆E,n^2≤K*F.card ∧ ∃f g,Laws D n F X Z P b Y f g:=by
  obtain ⟨K,N,_,sx⟩:=regularize D D J
  obtain ⟨L,M,hl,sz⟩:=regularize D D K
  obtain ⟨R,limit⟩:=web_count CapChordGrid101.grid D (2*L) (by positivity)
  refine ⟨2*L,N+M+R+1,by positivity,?_⟩
  intro ι n E X Z P b Y big dense h
  obtain ⟨U,sU,dU,rU⟩:=sx (by omega : N≤n) (X:=X) (A:=P)
    ⟨h.nx,h.np,h.xp,h.thinX⟩ dense h.fx
  have h':=h.sub sU
  obtain ⟨V,sV,dV,rV⟩:=sz (by omega : M≤n) (X:=Z) (A:=P)
    ⟨h'.nz,h'.np,h'.zp,h'.thinZ⟩ dU h'.fz
  have h'':=h'.sub sV
  obtain ⟨f,hf⟩:=smooth (rU.sub sV)
  obtain ⟨g,hg⟩:=smooth rV
  let good:=rule X Z P Y f g
  let F:=V.filter good
  let B:=V.filter (fun i=>¬good i)
  have sF:F⊆V:=filter_subset _ _
  have sB:B⊆V:=filter_subset _ _
  refine ⟨F,sF.trans (sV.trans sU),?_,f,g,h''.sub sF,hf.sub sF,hg.sub sF,fun _ hi=>(mem_filter.mp hi).2⟩
  have card:F.card+B.card=V.card:=card_filter_add_card_filter_not _
  rw [←card] at dV
  by_contra! small
  have db:n^2≤2*L*B.card:=by nlinarith only [dV,small]
  have nz:B.Nonempty:=by
    apply card_pos.mp
    by_contra! emp
    have e:B.card=0:=by omega
    rw [e,Nat.mul_zero] at db
    exact (not_le.mpr (Nat.pow_pos (by omega : 0<n) : 0<n^2)) db
  obtain ⟨panel⟩:=breakage (h''.sub sB) (hf.sub sB) (hg.sub sB)
    (fun _ hi=>(mem_filter.mp hi).2) nz
  exact limit (by omega : R≤n) ⟨h''.sub sB,db⟩ panel
end
end CapChordLaw101
#print axioms CapChordLaw101.breakage
#print axioms CapChordLaw101.laws
