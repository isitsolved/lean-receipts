import RPolyDefs
noncomputable section
namespace BinaryHan.Two.Cert

def RealA (i e : Row) (y p : ℝ) : Prop :=
  let d := (1+y*y)*(p-3)
  let s := 2*(2-y)*(p-3)
  let v := (2*y*y-5*y+7)*(p-3)+5*((y-1)^2+4)
  0 < p-3 ∧ 0 < y+p ∧ Span i.ml i.mh ((y*p-1)/(y+p)) ∧ InA e (s/d) (v/d)
def RealZ (e o : Row) (z m : ℝ) : Prop :=
  let d := (3-m)*z+3*m+1
  let n := (2*m-1)*z+4*m-7
  let a := 1+z*z
  let b := 2*(z+2)
  0 < d ∧ 0 < z+2 ∧ InB e (a*d/(b*d)) (b*n/(b*d)) ∧
    InA o (a*d/(b*d)) ((2*b*d+a*(n+2*d))/(b*d))
def RealB (o : Row) (z t m : ℝ) : Prop :=
  let h := z+2
  let i := m+z
  let k := 8*i-z*m+1
  let j := h*i
  let x := 2+t*h
  let w := 5*j+(x-2)*k
  let v := 5*(4*j+(x-1)*(k-j))-4*w
  let d := 2*w
  let e := 1+x*x
  let a := 2*(2-x)
  0 < h ∧ 0 < i ∧ 0 < w ∧ InB o (a*d/(e*d)) (v*e/(e*d))

end BinaryHan.Two.Cert
