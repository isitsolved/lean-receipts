import Elliptic
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace EllipticMatch
variable {R : Type} [Lean.Grind.CommRing R]

theorem specialF (r : R) :
    F (-3) 2 r=(r-1)^2*(r+2) := by
  unfold F
  grind

theorem specialI (r : R) :
    iStar (-3) 2 r=11664*(r-1)^6*(3*r+5)^4 := by
  unfold iStar I bc cc Q k F
  grind

theorem specialP (r : R) :
    pStar (-3) 2 r= -27*(r-1)^5*(3*r+5)^3 := by
  unfold pStar P Q k F
  grind

theorem deformI (y : R) :
    iStar (-27) (54+y) (-5)=y^2*(728580096+22581504*y+186624*y^2) := by
  unfold iStar I bc cc Q k F
  grind

theorem deformP (y : R) :
    pStar (-27) (54+y) (-5)= -110592*y-3024*y^2 := by
  unfold pStar P Q k F
  grind

theorem sameCubic (z : R) :
    3*(N z+3*H z)=4*(-27-27*z+27*z^2+3*z^3) := by
  unfold N H
  grind

#print axioms specialF
#print axioms specialI
#print axioms specialP
#print axioms deformI
#print axioms deformP
#print axioms sameCubic
end EllipticMatch
