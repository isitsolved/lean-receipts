import CapChordImplicit101

namespace CapChordWeb101
open CapChordImplicit101
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable {δ : Derivation K F F} {x z : Jet F} {m b : F}

def t (m:F) (x:Jet F) := (x.u-m)⁻¹
def s (m:F) (x:Jet F) := -x.v * t m x ^ 3
def R (m:F) (x z:Jet F) := (z.x-x.x)*t m z
def A (m:F) (i z:Jet F) := (1-t m i/t m z)/(z.x-i.x)
def H (m:F) (x z:Jet F) := A m x z + s m z/t m z^2
def S (m:F) (x z:Jet F) := s m x+s m z

structure Hit (m b:F) (j:Jet F) : Prop where
  point : j.y=m*j.x+b
  trans : j.u≠m

structure Triple (m b:F) (x z:Jet F) : Prop where
  left : Hit m b x
  middle : Hit m b z
  zx : z.x≠x.x


theorem Hit.nz (h:Hit m b x) : t m x≠0 := inv_ne_zero (sub_ne_zero.mpr h.trans)

theorem Hit.vel (h:Hit m b x) (a:Travels δ x) :
    δ x.x = t m x * (x.x*δ m+δ b) := by
  have e:=congrArg δ h.point
  rw [map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,a.1] at e
  unfold t
  apply mul_left_cancel₀ (sub_ne_zero.mpr h.trans)
  rw [mul_inv_cancel_left₀ (sub_ne_zero.mpr h.trans)]
  linear_combination e

theorem Hit.offset (h:Hit m b x) (a:Travels δ x) (d:δ x.x=0) :
    δ b= -x.x * δ m := by
  have e:=congrArg δ h.point
  rw [map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,a.1,d] at e
  linear_combination -e

theorem Hit.axis (h:Hit m b z) (a:Travels δ z)
    (hx:Hit m b x) (ax:Travels δ x) (dx:δ x.x=0) :
    δ z.x=(z.x-x.x)*t m z*δ m := by
  rw [h.vel a,hx.offset ax dx];ring

theorem Hit.speed (h:Hit m b z) (a:Travels δ z)
    (hx:Hit m b x) (ax:Travels δ x) (dx:δ x.x=0) :
    δ (t m z) = (t m z^2 + (z.x-x.x)*s m z)*δ m := by
  change δ (z.u-m)⁻¹=_
  rw [Derivation.leibniz_inv,smul_eq_mul,map_sub,a.2.1,h.axis a hx ax dx]
  unfold s t
  ring

theorem Triple.nz (h:Triple m b x z) : R m x z≠0 :=
  mul_ne_zero (sub_ne_zero.mpr h.zx) h.middle.nz

theorem Triple.ratio (h:Triple m b x z) (a:Travels δ x) (c:Travels δ z)
    (d:δ x.x=0) : δ z.x = R m x z * δ m := h.middle.axis c h.left a d

def ld (δ:Derivation K F F) (x:F) := δ x/x

theorem ld_mul {u v:F} (hu:u≠0) (hv:v≠0) :
    ld δ (u*v)=ld δ u + ld δ v := by
  rw [ld,ld,ld,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  field_simp
  ring

theorem ld_div {u v:F} (hu:u≠0) (hv:v≠0) :
    ld δ (u/v)=ld δ u - ld δ v := by
  rw [ld,ld,ld,Derivation.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  field_simp


theorem Triple.logratio (h:Triple m b x z) (a:Travels δ x) (c:Travels δ z)
    (d:δ m=0) : ld δ (R m x z) = H m x z * δ z.x := by
  have nzx := sub_ne_zero.mpr h.zx
  have nt := h.middle.nz
  have speed:δ (t m z)=s m z*δ b:=by
    change δ (z.u-m)⁻¹=_
    rw [Derivation.leibniz_inv,smul_eq_mul,map_sub,c.2.1,h.middle.vel c,d]
    unfold s t
    ring
  rw [R,ld_mul nzx nt]
  unfold ld H A
  rw [map_sub,speed,h.middle.vel c,h.left.vel a,d]
  field_simp
  ring

theorem Hit.derA (i:Hit m b x) (j:Hit m b z)
    (a:Travels δ x) (c:Travels δ z) (h:z.x≠x.x) (d:δ z.x=0) :
    δ (A m x z)=s m x/t m z*δ m := by
  have nzx := sub_ne_zero.mpr h
  have nt:=j.nz
  rw [A,Derivation.leibniz_div,map_sub,map_sub,Derivation.leibniz_div,
    i.speed a j c d,j.speed c j c d,d,i.axis a j c d]
  simp only [Derivation.map_one_eq_zero,smul_eq_mul]
  field_simp
  ring

theorem Hit.derS (j:Hit m b z) (c:Travels δ z) (d:δ z.x=0) :
    δ (s m z/t m z^2)=s m z/t m z*δ m := by
  have nt:=j.nz
  have e : s m z/t m z^2 = -z.v*t m z := by
    rw [s];field_simp
  rw [e,Derivation.leibniz,map_neg,c.2.2 d,j.speed c j c d,smul_eq_mul,smul_eq_mul,s]
  field_simp
  ring

theorem Triple.web (h:Triple m b x z) (a:Travels δ x) (c:Travels δ z)
    (d:δ z.x=0) : δ (H m x z) = S m x z/t m z*δ m := by
  rw [H,map_add,h.left.derA h.middle a c h.zx d,h.middle.derS c d,S]
  ring
end
end CapChordWeb101
#print axioms CapChordWeb101.Triple.ratio
#print axioms CapChordWeb101.Triple.logratio
#print axioms CapChordWeb101.Triple.web
