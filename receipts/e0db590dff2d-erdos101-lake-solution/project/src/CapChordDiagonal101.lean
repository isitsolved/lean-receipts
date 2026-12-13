import CapChordForm101
import CapChordLabels101

namespace CapChordDual101
open CapBandPoly101 CapChordImplicit101 CapChordData101 CapChordWeb101 CapChordSmooth101
open CapChordLaw101
noncomputable section
open Classical Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {ι α β:Type} {E F G:Finset ι} {n m D J L p K:ℕ}
  {X Z P b:ι→ℂ} {Y:ℂ→ℂ} {f g:Poly}

open CapChordLabels101 (OnConic)
variable {U T:Finset ℂ} {r s:ℂ→ℂ} {H:Form}

theorem lin_zero {l:Lin} (hd:2≤D) (hs:Thin D Y U) (hu:D<U.card)
    (hz:∀x∈U,l.val Y x=0) : ∀x,l.val Y x=0:=by
  have hb:l.b=0:=by
    by_contra b
    apply (not_le.mpr hu)
    apply le_trans _ (hs (-l.a/l.b) (-l.c/l.b))
    apply card_le_card
    intro x hx
    refine mem_filter.mpr ⟨hx,?_⟩
    have z:=hz x hx
    unfold Lin.val at z
    field_simp
    linear_combination z
  have ha:l.a=0:=by
    by_contra a
    have one:U.card≤1:=by
      apply card_le_one.mpr
      intro x hx y hy
      have p:=hz x hx
      have q:=hz y hy
      rw [Lin.val,hb] at p q
      apply mul_left_cancel₀ a
      linear_combination p-q
    omega
  obtain ⟨x,hx⟩:=card_pos.mp (Nat.zero_lt_of_lt hu)
  have m:=hz x hx
  intro y
  simpa only [Lin.val,ha,hb,zero_mul] using m

theorem agree (hd:2≤D) (hs:Thin D Y U) (hu:D<U.card)
    (hr:Aff Y r) (ht:Aff Y s) (eq:∀x∈U,r x=s x) : ∀x,r x=s x:=by
  obtain ⟨l,hl⟩:=hr.sub ht
  have hz:∀x∈U,l.val Y x=0:=fun x hx=>(hl x).trans (sub_eq_zero.mpr (eq x hx))
  exact fun x=>sub_eq_zero.mp ((hl x).symm.trans (lin_zero hd hs hu hz x))

theorem columns (H:Form) (Y:ℂ→ℂ) (z:ℂ) : Aff Y (fun x=>H.val Y x z):=by
  refine ⟨⟨H.A.a*z+H.B.a*Y z+H.C.a,H.A.b*z+H.B.b*Y z+H.C.b,H.A.c*z+H.B.c*Y z+H.C.c⟩,?_⟩
  intro x
  simp only [Form.val,Lin.val]
  ring

theorem diagonal (h:Record D n E X Z P b Y) (hd:2≤D) (hl:linear E X Z Y f g r s)
    (fit:∀x∈E.image X,Fits H Y f r x) (sub:F⊆E)
    (dense:∀z∈F.image Z,D<((E.filter (fun i=>Z i=z)).image X).card) :
    ∀x∈F.image X ∪ F.image Z,H.val Y x x=0:=by
  intro z hz
  rcases mem_union.mp hz with hz|hz
  · rw [(fit z (image_mono X sub hz)).eval]
    simp [tang]
  let T:=(E.filter (fun i=>Z i=z)).image X
  have eq (x:ℂ) (hx:x∈T) : H.val Y x z= -tang Y g s z x:=by
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
    obtain ⟨he,heq⟩:=mem_filter.mp hi
    rw [(fit _ (mem_image_of_mem X he)).eval]
    exact (tang_eq hl ⟨i,he,rfl,heq⟩).symm
  have hs:Thin D Y T:=h.thinX.sub (image_mono X (filter_subset _ _))
  have e:=agree hd hs (dense z hz) (columns H Y z) (opposite Y g s z) eq z
  exact e.trans (by simp [tang])

def Alternating (H:Form) := H.A.a=0 ∧ H.A.b+H.B.a=0 ∧ H.B.b=0

theorem conic (h:¬Alternating H) (diag:∀x∈E.image X ∪ E.image Z,H.val Y x x=0) :
    OnConic E X Z Y:=by
  refine ⟨H.A.a,H.A.b+H.B.a,H.B.b,H.A.c+H.C.a,H.B.c+H.C.b,H.C.c,?_,?_⟩
  · unfold Alternating at h
    tauto
  intro x hx
  have e:=diag x hx
  unfold Form.val Lin.val at e
  linear_combination e
end
end CapChordDual101
#print axioms CapChordDual101.lin_zero
#print axioms CapChordDual101.diagonal
#print axioms CapChordDual101.conic
