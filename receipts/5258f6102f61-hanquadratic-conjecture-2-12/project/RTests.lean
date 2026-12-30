import RVal
import RRealTest

/-! Polynomial tests for the cleared inequalities on individual segments. -/
namespace BinaryHan.Two.Cert

def test1 (i e : Row) (y p : C1) : Bool :=
  let h := oneP
  let k := p.minus (h.sm 3)
  let g := y.plus p
  let hh := C2.mul h h
  let yy := C2.mul y y
  let d := C3.mul k (hh.plus yy)
  let s := C3.mul (h.sm 2) (C2.mul ((h.sm 2).minus y) k)
  let v := (C3.mul k (((yy.sm 2).minus ((C2.mul y h).sm 5)).plus (hh.sm 7))).plus
    (C3.mul (h.sm 5) ((C2.mul (y.minus h) (y.minus h)).plus (hh.sm 4)))
  k.check && g.check && (C2.mul h g).check &&
    C2.fit i.ml i.mh ((C2.mul y p).minus hh) (C2.mul h g) && C3.testA e s v d

def test2 (e o : Row) (z m : C1) : Bool :=
  let h := oneP
  let hh := C2.mul h h
  let mh := C2.mul m h
  let d := ((C2.mul ((h.sm 3).minus m) z).plus (mh.sm 3)).plus hh
  let n := ((C2.mul ((m.sm 2).minus h) z).plus (mh.sm 4)).minus (hh.sm 7)
  let f := z.plus (h.sm 2)
  let a := hh.plus (C2.mul z z)
  let b := C2.mul (h.sm 2) f
  let bd := C4.mul b d
  let ad := C4.mul a d
  d.check && f.check && C4.testB e ad (C4.mul b n) bd &&
    C4.testA o ad ((bd.sm 2).plus (C4.mul a (n.plus (d.sm 2)))) bd

def test3 (o : Row) (z t m : C1) : Bool :=
  let h := z.plus (oneP.sm 2)
  let i := m.plus z
  let c := C2.mul oneP oneP
  let k := ((C2.mul (oneP.sm 8) i).minus (C2.mul z m)).plus c
  let j := C2.mul h i
  let x := (c.sm 2).plus (C2.mul t h)
  let w := (C4.mul (c.sm 5) j).plus (C4.mul (x.minus (c.sm 2)) k)
  let v := (((C4.mul (c.sm 4) j).plus (C4.mul (x.minus c) (k.minus j))).sm 5).minus (w.sm 4)
  let d := w.sm 2
  let a := C4.mul (c.sm 2) ((c.sm 2).minus x)
  let e := (C4.mul c c).plus (C4.mul x x)
  h.check && i.check && w.check && C8.testB o (C8.mul a d) (C8.mul v e) (C8.mul e d)

set_option maxHeartbeats 1000000 in
theorem test1_ok {i e : Row} {y p : C1} (h : test1 i e y p = true) (w : Weights) :
    RealA i e (y.val w) (p.val w) := by
  simp only [test1, Bool.and_eq_true, and_assoc] at h
  obtain ⟨a,b,c,d,g⟩ := h
  have h1 := C1.val_pos a w
  have h2 := C1.val_pos b w
  have h3 := C2.fit_ok d w (C2.val_pos c w)
  have h4 := C3.testA_ok g w
  simp only [C1.val_minus,C1.val_sm,C1.val_plus,C2.val_mul,C2.val_plus,C2.val_minus,
    C2.val_sm,C3.val_plus,C3.val_mul,val_oneP,Int.cast_ofNat,one_mul,mul_one] at h1 h2 h3 h4
  refine ⟨h1,h2,h3,?_⟩
  convert h4 using 1 <;> ring

set_option maxHeartbeats 1000000 in
theorem test2_ok {e o : Row} {z m : C1} (h : test2 e o z m = true) (w : Weights) :
    RealZ e o (z.val w) (m.val w) := by
  simp only [test2, Bool.and_eq_true, and_assoc] at h
  obtain ⟨a,b,c,d⟩ := h
  have h1 := C2.val_pos a w
  have h2 := C1.val_pos b w
  have h3 := C4.testB_ok c w
  have h4 := C4.testA_ok d w
  simp only [C1.val_minus,C1.val_sm,C1.val_plus,C2.val_mul,C2.val_plus,C2.val_minus,
    C2.val_sm,C4.val_plus,C4.val_mul,C4.val_sm,val_oneP,Int.cast_ofNat,one_mul,mul_one] at h1 h2 h3 h4
  refine ⟨?_,h2,?_,?_⟩
  · linarith only [h1]
  · convert h3 using 1 <;> ring
  · convert h4 using 1 <;> ring

set_option maxHeartbeats 1000000 in
theorem test3_ok {o : Row} {z t m : C1} (h : test3 o z t m = true) (w : Weights) :
    RealB o (z.val w) (t.val w) (m.val w) := by
  simp only [test3, Bool.and_eq_true, and_assoc] at h
  obtain ⟨a,b,c,d⟩ := h
  have h1 := C1.val_pos a w
  have h2 := C1.val_pos b w
  have h3 := C4.val_pos c w
  have h4 := C8.testB_ok d w
  simp only [C1.val_sm,C1.val_plus,C2.val_mul,C2.val_plus,C2.val_minus,
    C2.val_sm,C4.val_plus,C4.val_mul,C4.val_sm,C4.val_minus,C8.val_mul,
    val_oneP,Int.cast_ofNat,one_mul,mul_one] at h1 h2 h3 h4
  refine ⟨h1,h2,h3,?_⟩
  convert h4 using 1 <;> ring

def gA (i e : Row) (p q : Pt) : Bool :=
  test1 i e (xp p q) (pp p q i.ql) && test1 i e (xp p q) (pp p q i.qh)
def gZ (i e o : Row) (p q : Pt) : Bool :=
  test2 e o (xp p q) (rowP i.ml) && test2 e o (xp p q) (rowP i.mh)
def gB (i o : Row) (p q : Pt) : Bool :=
  test3 o (xp p q) (yp p q) (rowP i.ml) && test3 o (xp p q) (yp p q) (rowP i.mh)

end BinaryHan.Two.Cert
