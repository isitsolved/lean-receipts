import RThreeCheck

namespace BinaryHan.Three
noncomputable section

def criterion (a b c d x m l : ℝ) : ℝ :=
  (a+b*x)*((x+l)^2+2*m^2)+(c*m+d*(x+l))*(x^2+2)

def raw (a b c d x m l : ℤ) : ℤ :=
  1000*(20*a+b*x)*((x+l)^2+2*m^2)+(c*m+1000*d*(x+l))*(x^2+800000000)

def milli (a : ℤ) : ℝ := (a:ℝ)/1000

set_option maxHeartbeats 800000 in
theorem gate {a b c d xl xh ml mh ll lh : ℤ} {x m l : ℝ}
    (hx : Interval xl xh x) (hm : Interval ml mh m) (hl : Interval ll lh l)
    (h : check3 xl xh ml mh ll lh (raw a b c d) = true) (hbd : d = -b) :
    0 ≤ criterion (milli a) b (milli c) d x m l := by
  subst d
  apply step3 hx hm hl _ _ _ _ h
  · intro i j u v t
    unfold criterion
    push_cast
    ring
  · intro i j u v t
    unfold criterion
    push_cast
    ring
  · intro i j u v t
    unfold criterion
    push_cast
    ring
  · intro i j k
    unfold raw criterion grid milli
    push_cast
    ring

structure Tests (xl xh ml mh ll lh pl ph wl wh bl bh : ℤ) : Prop where
  low : check3 (10*xl) (10*xh) ml mh ll lh (raw (2000-wl) 0 (-1000) 0) = true
  highL : check3 (10*xl) (5*(xl+xh)) ml mh ll lh (raw (wh-2000) 0 1000 0) = true
  highR : check3 (5*(xl+xh)) (10*xh) ml mh ll lh (raw (wh-2000) 0 1000 0) = true
  left : check3 (10*xl) (10*xh) ml mh ll lh (raw (2000-ph-2*bl) (-1) bl 1) = true
  right : check3 (10*xl) (10*xh) ml mh ll lh (raw (2*bh-2000+pl) 1 (-bh) (-1)) = true

 

end
end BinaryHan.Three
