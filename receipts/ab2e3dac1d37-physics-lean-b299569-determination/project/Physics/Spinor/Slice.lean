import Physics.Spinor.Boost

section
/-!
# Chiral time on the open conformal interval

The lifted boosts and rotation bracket determine the generator separately
on each slice. The comparison acts on the same polynomial spinors as
BoostCore. The small ring identities separate uniqueness from realization.
-/

namespace FrameBoost.VectorCheck
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.PolynomialDensity FieldTheory.Vacuum.PolynomialSymmetry
open FieldTheory.Vacuum.ConcreteWeyl FieldTheory.Vacuum.Geometry
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 3400
attribute [local instance] FrameBoost.core_additive

section
variable {R : Type*} [Ring R]

theorem triple_scalar (p q r : R) : 2*p-1 + (2*q-1) + (2*r-1) = 2*(p+q+r)-3 := by
  rw [show (3:R)=1+1+1 by norm_num, two_mul,two_mul,two_mul,two_mul]
  abel

theorem triple_square (x y z p q r : R) :
    4*(-(x+y+z))+3-2*(2*(p+q+r)-3) =
    -(4*x+4*p-1+(4*y+4*q-1)+(4*z+4*r-1))+6 := by
  rw [show (3:R)=1+1+1 by norm_num,show (6:R)=(1+1+1)+(1+1+1) by norm_num,
    show (4:R)=2+2 by norm_num]
  simp only [add_mul,two_mul]
  abel

theorem gam_conn_def (a b : R) (h : a*a= -1) : a*(2*b+a)=2*(a*b)-1 := by
  rw [mul_add,h,two_mul,mul_add,two_mul,sub_eq_add_neg]

theorem minus_right (a b : R) : br a (-b) = -br a b := by unfold br; noncomm_ring
theorem minus_left (a b : R) : br (-a) b = -br a b := by unfold br; noncomm_ring
theorem plus_right (a b c : R) : br a (b+c) = br a b + br a c := by unfold br; noncomm_ring
theorem plus_left (a b c : R) : br (a+b) c = br a c + br b c := by unfold br; noncomm_ring
theorem twice_left (a b : R) : br (2*a) b = 2*br a b := by unfold br; noncomm_ring
theorem square_diff (a b : R) : br (a*a) b = a*br a b + br a b*a := by
  unfold br
  noncomm_ring
theorem product_rule (a b c : R) : br a (b*c) = br a b*c + b*br a c := by
  unfold br
  noncomm_ring
theorem commute_zero {a b : R} (m : Commute a b) : br a b = 0 := sub_eq_zero.mpr m.eq
theorem reverse_sign (a b : R) : br b a = -br a b := by unfold br; noncomm_ring

theorem tendency {d x t : R} (p : br d x=t) (q : br d t= -x) :
    br (d*d) x = 2*(t*d) - x := by
  have a : d*t = -x+t*d := sub_eq_iff_eq_add.mp q
  rw [square_diff,p,a]
  noncomm_ring

theorem spin_hessian {n x t g c : R} (u : br n x=2*t)
    (v : br n c= -(2*(x*g))) (e : Commute n g) :
    br (n*n) c = -(4*(t*g+x*(g*n))) := by
  have a : n*x=2*t+x*n := sub_eq_iff_eq_add.mp u
  rw [square_diff,v,mul_neg,neg_mul]
  calc
    _ = -(2*(n*x)*g) - 2*x*g*n := by noncomm_ring
    _ = _ := by
      have q : n*x*g = 2*t*g+x*(g*n) := by rw [a,add_mul,mul_assoc x n,e.eq]
      rw [mul_assoc 2 (n*x) g,q]
      noncomm_ring

theorem gram_one {d g : R} (h : Commute d g) (q : g*g= -1) :
    (2*d+g)*(2*d+g) = 4*(d*d)+4*(g*d)-1 := by
  calc
    _ = 4*(d*d)+2*(d*g)+2*(g*d)+g*g := by noncomm_ring
    _ = _ := by rw [h.eq,q]; noncomm_ring

theorem algebra_shift (D x c : R) (a : br D x = c) :
    br D (liftAt x c (D+D)) = jordan D c := by
  rw [liftAt,plus_right,product_rule,a,plus_right,commute_zero (Commute.refl D)]
  unfold br jordan
  noncomm_ring

theorem square_shift (D C : R) : br D (jordan D C) = br (D*D) C := by
  unfold br jordan
  noncomm_ring

theorem conn_two (x a y b : R) (h : Commute a y) (v : Commute x b) :
    br (2*x+a) (y*b) = 2*br x y*b + y*br a b := by
  rw [product_rule,plus_left,plus_left,twice_left,twice_left,commute_zero h,
    commute_zero v,add_zero,mul_zero,zero_add]

theorem three_cases (x p q l a b c : R) :
    2*(-x)*a + l*0 + (2*q*b + p*(2*c)) + (2*(-p)*c + q*(-(2*b))) = -(2*(x*a)) ∧
    2*(-q)*a + p*(-(2*c)) + (2*(-x)*b + l*0) + (2*p*c + q*(2*a)) = -(2*(x*b)) ∧
    2*q*a + p*(2*b) + (2*(-p)*b + q*(-(2*a))) + (2*(-x)*c + l*0) = -(2*(x*c)) := by
  refine ⟨?_,?_,?_⟩ <;> noncomm_ring

theorem combine (t u v x m n k : R) :
    -(-(4*(t+x*m)) + -(4*(u+x*n)) + -(4*(v+x*k))) =
      4*(x*(m+n+k)+(t+u+v)) := by noncomm_ring

theorem quarter [IsAddTorsionFree R] (d C t : R) (e : br ((d+d)*(d+d)) C = 4*t) :
    br (d*d) C = t := by
  apply half_cancel
  apply half_cancel
  rw [show 2 * (2 * br (d*d) C) = br ((d+d)*(d+d)) C by unfold br; noncomm_ring,e]
  noncomm_ring

theorem axis_three (u v w x c : R) :
    -((2*u-x)+(2*v-x)+(2*w-x))-c = -((u+v+w)+(u+v+w)+c-3*x) := by noncomm_ring

end

theorem entry (a : F3) (i j : F4) :
    ambientCoeffs (axis a) i j = (axisTable a (Pi.single j 1) i : ℂ) := rfl

theorem tangent_table :
    tangent 0 = ![-pos 1,pos 0,pos 3,-pos 2] ∧
    tangent 1 = ![-pos 2,-pos 3,pos 0,pos 1] ∧
    tangent 2 = ![-pos 3,pos 2,-pos 1,pos 0] := by
  refine ⟨?_,?_,?_⟩ <;> funext i <;> fin_cases i <;>
    simp only [tangent,linear_entry,Fin.sum_univ_four,map_add,mono_smul,entry] <;>
    simp [axisTable,roundX,roundY,roundZ,pos]

theorem frame_table (i : F4) :
    br (deriv 0) (tangent 0 i) = -pos i ∧ br (deriv 1) (tangent 1 i) = -pos i ∧
    br (deriv 2) (tangent 2 i) = -pos i ∧
    br (deriv 0) (tangent 1 i) = tangent 2 i ∧
    br (deriv 1) (tangent 2 i) = tangent 0 i ∧
    br (deriv 2) (tangent 0 i) = tangent 1 i ∧
    br (deriv 1) (tangent 0 i) = -tangent 2 i ∧
    br (deriv 2) (tangent 1 i) = -tangent 0 i ∧
    br (deriv 0) (tangent 2 i) = -tangent 1 i := by
  obtain ⟨x,y,z⟩ := tangent_table
  fin_cases i <;> simp [x,y,z,minus_right,axis_comm]

theorem gtable :
    gam 0*gam 0= -1 ∧ gam 1*gam 1= -1 ∧ gam 2*gam 2= -1 ∧
    br (gam 0) (gam 1)=2*gam 2 ∧ br (gam 1) (gam 2)=2*gam 0 ∧
    br (gam 2) (gam 0)=2*gam 1 := by
  obtain ⟨a,b,c,xy,yz,zx,yx,zy,xz⟩ := spin_clifford_table
  change pauli spinA * pauli spinA = -1 ∧ pauli spinB * pauli spinB = -1 ∧
    pauli spinC * pauli spinC = -1 ∧
    br (pauli spinA) (pauli spinB) = 2 * pauli spinC ∧
    br (pauli spinB) (pauli spinC) = 2 * pauli spinA ∧
    br (pauli spinC) (pauli spinA) = 2 * pauli spinB
  simp only [br,← pauli_mul,a,b,c,xy,yz,zx,yx,zy,xz,pauli_neg,pauli_one,sub_neg_eq_add,two_mul,and_self]

theorem g_sq (a : F3) : gam a * gam a = -1 := by
  obtain ⟨x,y,z,_⟩ := gtable
  fin_cases a
  · exact x
  · exact y
  · exact z

def conn (a : F3) := 2*deriv a + gam a

theorem conn_symbol (a : F3) (i : F4) : br (conn a) (pos i) = 2*tangent a i := by
  have h : Commute (gam a) (pos i) := (mono_pauli _ _).symm
  rw [conn,plus_left,twice_left,axis_comm,commute_zero h,add_zero]

theorem conn_gam (a : F3) : Commute (conn a) (gam a) :=
  ((Commute.ofNat_left 2 _).mul_left (deriv_commute_pauli a _)).add_left (Commute.refl _)

theorem conn_tangent (a b : F3) (i : F4) :
    br (conn a) (tangent b i * gam b) = 2*br (deriv a) (tangent b i)*gam b +
      tangent b i * br (gam a) (gam b) := by
  exact conn_two (deriv a) (gam a) (tangent b i) (gam b)
    (mono_pauli (fp b i) (clifford a)).symm (deriv_commute_pauli a (clifford b))

theorem conn_cliff (a : F3) (i : F4) : br (conn a) (cliff i) = -(2*(pos i*gam a)) := by
  obtain ⟨x,y,z,ab,bc,ca,ba,cb,ac⟩ := frame_table i
  obtain ⟨_,_,_,u,v,w⟩ := gtable
  have q (b : F3) : br (gam b) (gam b) = 0 := commute_zero (Commute.refl _)
  have u' := (reverse_sign _ _).trans (congrArg Neg.neg u)
  have v' := (reverse_sign _ _).trans (congrArg Neg.neg v)
  have w' := (reverse_sign _ _).trans (congrArg Neg.neg w)
  simp only [cliff,Fin.sum_univ_three,plus_right,conn_tangent]
  rcases (show ∀ b : F3, b=0 ∨ b=1 ∨ b=2 by decide) a with rfl|rfl|rfl
  · simp only [x,ab,ac,q,u,w']
    exact (three_cases (pos i) (tangent 1 i) (tangent 2 i) (tangent 0 i) (gam 0) (gam 1) (gam 2)).1
  · simp only [ba,y,bc,u',q,v]
    exact (three_cases (pos i) (tangent 0 i) (tangent 2 i) (tangent 1 i) (gam 0) (gam 1) (gam 2)).2.1
  · simp only [ca,cb,z,w,v',q]
    exact (three_cases (pos i) (tangent 0 i) (tangent 1 i) (tangent 2 i) (gam 0) (gam 1) (gam 2)).2.2

theorem conn_dirac : ∑ a : F3, gam a * conn a = Dbl := by
  have t (a : F3) : gam a * conn a = 2*principal a-1 :=
    gam_conn_def (gam a) (deriv a) (g_sq a)
  rw [Fin.sum_univ_three,t,t,t]
  exact triple_scalar _ _ _

theorem conn_square :
    Dbl*Dbl = -(∑ a : F3, conn a * conn a) + 6 := by
  have h (a : F3) : conn a * conn a = 4*(deriv a*deriv a) + 4*principal a-1 :=
    gram_one (deriv_commute_pauli a _) (g_sq a)
  have e := shifted_casimir
  rw [pow_two] at e
  refine (eq_sub_of_add_eq e).trans ?_
  simp only [Fin.sum_univ_three,h]
  exact triple_square (deriv 0*deriv 0) (deriv 1*deriv 1) (deriv 2*deriv 2)
    (principal 0) (principal 1) (principal 2)

theorem comm_square (i : F4) : br (dirac*dirac) (cliff i) = boost Dbl i := by
  have h (a : F3) : br (conn a * conn a) (cliff i) =
      -(4*(tangent a i*gam a + pos i*(gam a*conn a))) :=
    spin_hessian (conn_symbol a i) (conn_cliff a i) (conn_gam a)
  have s : br (Dbl*Dbl) (cliff i) = 4 * boost Dbl i := by
    have m : Commute (6:Op) (cliff i) := Commute.ofNat_left 6 _
    rw [conn_square,plus_left,commute_zero m,add_zero,minus_left]
    simp only [Fin.sum_univ_three,plus_left,h]
    conv_rhs => simp only [boost,liftAt,← conn_dirac,Fin.sum_univ_three,cliff]
    exact combine (tangent 0 i*gam 0) (tangent 1 i*gam 1) (tangent 2 i*gam 2)
      (pos i) (gam 0*conn 0) (gam 1*conn 1) (gam 2*conn 2)
  exact quarter dirac (cliff i) (boost Dbl i)
    ((congrArg (fun a : Op => br (a*a) (cliff i)) doubled.symm).trans s)

theorem axis_eq (i : F4) :
    axisTerm i = -( (∑ a : F3, tangent a i * deriv a) +
      (∑ a : F3, tangent a i * deriv a) + cliff i - 3*pos i) := by
  obtain ⟨x,y,z,_⟩ := frame_table i
  simp only [axisTerm,lap,minus_left,plus_left,tendency (axis_comm 0 i) x,
    tendency (axis_comm 1 i) y,tendency (axis_comm 2 i) z,Fin.sum_univ_three]
  exact axis_three _ _ _ _ _

theorem axis_jordan (i : F4) : jordan dirac (cliff i) = axisTerm i := by
  have k : jordan Dbl (cliff i) = 2 * axisTerm i :=
    casimir_step (L:=lap) (concrete_comm i) shifted_casimir
  apply half_cancel
  rw [← k,doubled]
  unfold jordan
  noncomm_ring

theorem pair (i : F4) :
    br dirac (boost Dbl i) = axisTerm i ∧
    br dirac (axisTerm i) = boost Dbl i := by
  constructor
  · rw [boost,doubled,algebra_shift _ _ _ (dirac_comm i),axis_jordan]
  · rw [← axis_jordan,square_shift,comm_square]

end
end FrameBoost.VectorCheck

namespace FrameBoost.Transport
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.ConcreteWeyl FieldTheory.Vacuum.Geometry
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 145000
set_option maxRecDepth 5200
attribute [local instance] FrameBoost.core_additive

def grad (i : F4) : Op := ∑ a : F3, tangent a i * deriv a
/-- Twice the tangential derivative in the fixed lift, with the density term. -/
def shift (i : F4) : Op := grad i + grad i + cliff i - 3*pos i

theorem contraction (u : F4 → Op) :
    ∑ i, u i * grad i = ∑ a : F3, (∑ i, u i * tangent a i) * deriv a := by
  simp only [grad,Finset.mul_sum,Finset.sum_mul,← mul_assoc]
  exact Finset.sum_comm

theorem pos_grad : ∑ i, pos i * grad i = 0 := by
  rw [contraction]
  simp [tangent_zero]

theorem contract_shift (u : F4 → Op) :
    ∑ i, u i * shift i =
    (∑ i, u i * grad i) + (∑ i, u i * grad i) + (∑ i, u i * cliff i)
      - 3 * (∑ i, u i * pos i) := by
  have e (i : F4) : u i * (3 * pos i) = 3 * (u i * pos i) := by noncomm_ring
  simp only [shift,mul_sub,mul_add,e,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum]

theorem pos_shift : ∑ i, pos i * shift i = -3 := by
  rw [contract_shift,pos_grad,radial,sphere,zero_add,zero_add,mul_one,zero_sub]

/-- Symmetry of 2G and 2B in the common Cauchy inner product. -/
def Norms (G : Op) : Prop :=
  LinearMap.IsSymmetric (𝕜:=ℂ) (E:=Spinor) (G+G) ∧
  ∀ i, LinearMap.IsSymmetric (𝕜:=ℂ) (E:=Spinor) (boost (G+G) i)

def strip : Set ℝ := Set.Ioo (-(Real.pi/2)) (Real.pi/2)

theorem shift_eq (i : F4) : axisTerm i = -shift i := VectorCheck.axis_eq i
theorem time_boost (i : F4) : br dirac (boost Dbl i) = -shift i :=
  (VectorCheck.pair i).1.trans (shift_eq i)

theorem time_shift (i : F4) : br dirac (shift i) = -boost Dbl i := by
  have e := (VectorCheck.pair i).2
  rw [shift_eq,VectorCheck.minus_right] at e
  exact neg_eq_iff_eq_neg.mp e

end
end FrameBoost.Transport

namespace FrameBoost.Slice
noncomputable section
open FieldTheory.Vacuum.ConcreteWeyl
open FrameBoost.Transport
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 125000
set_option maxRecDepth 4200
attribute [local instance] FrameBoost.core_additive

/- Equal-slice rigidity. The proof compares two operators at one prescribed
time. It never differentiates a candidate in time. N is twice the spatial
connection. r multiplies the tangential part of the normalized boost. -/
section
variable {R : Type*} [Ring R]

theorem br_add (a b c : R) : br (a+b) c = br a c + br b c ∧
    br a (b+c) = br a b + br a c := by unfold br; constructor <;> noncomm_ring
theorem br_sub (a b c : R) : br (a-b) c = br a c - br b c ∧
    br a (b-c) = br a b - br a c := by unfold br; constructor <;> noncomm_ring
theorem swap (a b : R) : br a b = -br b a := by unfold br; abel
theorem jac (a b c : R) : br (br a b) c = br a (br b c) - br b (br a c) := by
  unfold br
  noncomm_ring
theorem deriv_j (a b c : R) :
    br a (jordan b c) = jordan (br a b) c + jordan b (br a c) := by
  unfold br jordan
  noncomm_ring
theorem double_j (d a b : R) :
    jordan (jordan d a) b - jordan (jordan d b) a = br d (br a b) := by
  unfold br jordan
  noncomm_ring
theorem j_plus (a b c : R) : jordan a (b+c) = jordan a b + jordan a c := by
  unfold jordan
  noncomm_ring
theorem j_minus (a b : R) : jordan a (-b) = -jordan a b := by
  unfold jordan
  noncomm_ring
theorem j_zero (a : R) : jordan 0 a = 0 := by simp [jordan]
theorem b_zero (a : R) : br a 0 = 0 ∧ br 0 a = 0 := by simp [br]
theorem b_neg (a b : R) : br a (-b) = -br a b := by unfold br; noncomm_ring
theorem cancel_four [IsAddTorsionFree R] {x y p : R}
    (e : (p+p+(p+p))-(x+x) = -(y+y)+(p+p+(p+p))) : x = y := by
  apply half_cancel
  rw [two_mul,two_mul]
  calc
    _ = (p+p+(p+p))-((p+p+(p+p))-(x+x)) := by abel
    _ = _ := by rw [e]; abel
theorem kill [IsAddTorsionFree R] (z a : R)
    (k : br a z = 0) (v : jordan z a = 0) (aa : a*a= -1) : z=0 := by
  have l := sub_eq_zero.mp k
  have e : z*a=0 := by
    apply half_cancel
    rw [two_mul,mul_zero]
    rwa [jordan,l] at v
  have s : z*(a*a)=0 := by rw [← mul_assoc,e,zero_mul]
  simpa only [aa,mul_neg,mul_one,neg_eq_zero] using s

variable [Algebra ℂ R]

theorem scale_b (r : ℂ) (a b : R) : br (r • a) b = r • br a b ∧
    br a (r • b) = r • br a b := by
  constructor <;> simp only [br,smul_mul_assoc,mul_smul_comm,smul_sub]
theorem scale_j (r : ℂ) (a b : R) : jordan (r • a) b = r • jordan a b := by
  simp only [jordan,smul_mul_assoc,mul_smul_comm,smul_add]

theorem twice (z n m a b : R) (r : ℂ)
    (u : r • br n z = jordan z a) (v : r • br m z = jordan z b) :
    r • r • br n (br m z) =
      jordan (jordan z a) b + r • jordan z (br n b) := by
  rw [← (scale_b _ n _).2,v,deriv_j,smul_add,← scale_j,u]

/-- The coefficient left by spin curvature is exactly 1 - r². -/
theorem curvature [IsAddTorsionFree R] (z n m k a b c : R) (r : ℂ) (hr : r*r ≠ 1)
    (u : r • br n z = jordan z a) (v : r • br m z = jordan z b)
    (w : r • br k z = jordan z c)
    (ab : br a b = c+c) (nb : br n b = c+c) (ma : br m a = -(c+c))
    (nm : br n m = k+k+(k+k)-(c+c)) : br c z = 0 := by
  have e : r • r • br (br n m) z =
      br z (br a b) + (r • jordan z (br n b) - r • jordan z (br m a)) := by
    rw [jac,smul_sub,smul_sub,twice _ _ _ _ _ _ u v,twice _ _ _ _ _ _ v u,← double_j]
    abel
  rw [nm,ab,nb,ma,(br_sub _ _ _).1,(br_add _ _ _).1,(br_add k k _).1,
    (br_add c c _).1,(br_add z _ _).2,swap z c,j_minus,j_plus] at e
  simp only [smul_sub,smul_add,smul_neg,w,sub_neg_eq_add,← neg_add] at e
  have h : r • r • br c z = br c z := cancel_four e
  apply smul_right_injective R (sub_ne_zero.mpr hr)
  change (r*r-1) • br c z = (r*r-1) • (0:R)
  rw [sub_smul,← smul_smul,one_smul,h,sub_self,smul_zero]

theorem vanish [IsAddTorsionFree R] (z n a b c : R) (r : ℂ)
    (u : r • br n z = jordan z a) (ab : br a b = c+c) (nb : br n b = c+c)
    (hb : br b z = 0) (hc : br c z = 0) (cc : c*c= -1) : z=0 := by
  have v : br b (br n z)=0 := by
    have h := jac b n z
    rw [swap b n,nb,swap (-(c+c)) z,b_neg,(br_add z _ _).2,swap z c,hc,hb,(b_zero n).1] at h
    simpa using h.symm
  have e := congrArg (br b) u
  rw [(scale_b _ _ _).2,v,smul_zero,deriv_j,hb,j_zero,zero_add,
    swap b a,ab,j_minus,j_plus,eq_neg_iff_add_eq_zero,zero_add] at e
  apply kill z c hc _ cc
  apply half_cancel
  rw [two_mul,mul_zero,e]
end

section
variable {R : Type*} [Ring R]

theorem mixed (x y d e T b a : R) (u : br T x = 2*a) (v : br T y = 2*b)
    (xx : Commute x y) (f : br d y = br e x) :
    br (x*T+d) (y*T+e) =
      x*(2*b*T+br T e) - y*(2*a*T+br T d) + br d e := by
  have h : T*x=2*a+x*T := sub_eq_iff_eq_add.mp u
  have k : T*y=2*b+y*T := sub_eq_iff_eq_add.mp v
  have l : d*y=br e x+y*d := sub_eq_iff_eq_add.mp f
  calc
    _ = x*(T*y)*T-y*(T*x)*T+d*y*T-e*x*T + x*T*e-y*T*d+d*e-e*d := by
      unfold br
      noncomm_ring
    _ = _ := by
      rw [h,k,l]
      have eq : x*(y*T)*T=y*(x*T)*T := by rw [← mul_assoc x,← mul_assoc y,xx.eq]
      rw [mul_add x,add_mul (x*(2*b)),mul_add y,add_mul (y*(2*a)),eq]
      unfold br
      noncomm_ring

theorem pull_br (h C : Fin 4 → R) (z : R) (v : ∀ i, Commute z (h i)) :
    (∑ i, h i * br (C i) z) = br (∑ i, h i * C i) z := by
  rw [br,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [br,mul_sub,← mul_assoc z (h i) _,(v i).eq,mul_assoc,mul_assoc]

variable [Algebra ℂ R]

def err (z c w : R) (r : ℂ) := jordan z c - r • br w z

theorem err_formula (z c w : R) (r : ℂ) :
    2*c*z+br z (c+r • w) = err z c w r := by
  rw [(br_add ..).2,(scale_b ..).2,swap z w,smul_neg]
  unfold err jordan br
  noncomm_ring

theorem err_sub (T U c w : R) (r : ℂ) :
    err (T-U) c w r = err T c w r - err U c w r := by
  rw [err,err,err,(br_sub ..).2,smul_sub]
  unfold jordan
  noncomm_ring

theorem err_sum (z : R) (f c w : Fin 4 → R) (r : ℂ) (v : ∀ i, Commute z (f i)) :
    (∑ i, f i * err z (c i) (w i) r) = err z (∑ i, f i*c i) (∑ i, f i*w i) r := by
  simp only [err,mul_sub,Finset.sum_sub_distrib,mul_smul_comm,← Finset.smul_sum,
    sum_jordan _ _ _ v,pull_br _ _ _ v]

def tilt (T x a w : R) (r : ℂ) := liftAt x a T + r • w

theorem tilted_bracket (x y a b p q T : R) (r : ℂ)
    (u : br T x = 2*a) (v : br T y = 2*b)
    (xx : Commute x y) (ay : Commute a y) (bx : Commute b x)
    (h : br p y = br q x) :
    br (tilt T x a p r) (tilt T y b q r) =
      x*err T b q r - y*err T a p r + br (a+r • p) (b+r • q) := by
  have f : br (a+r • p) y = br (b+r • q) x := by
    rw [(br_add ..).1,(br_add ..).1,(scale_b ..).1,(scale_b ..).1,h]
    simp only [br,ay.eq,bx.eq,sub_self]
  rw [tilt,tilt,liftAt,liftAt,add_assoc,add_assoc,
    mixed _ _ _ _ _ _ _ u v xx f,err_formula,err_formula]

theorem all_err (x c w : Fin 4 → R) (T U : R) (r : ℂ)
    (s : ∑ i, x i*x i=1) (rd : ∑ i, x i*c i=0)
    (cent : br (∑ i, x i*w i) (T-U) = 0)
    (xx : ∀ i j, Commute (x i) (x j)) (cx : ∀ i j, Commute (c i) (x j))
    (wx : ∀ i j, br (w i) (x j) = br (w j) (x i))
    (v : ∀ i, br T (x i) = 2*c i) (u : ∀ i, br U (x i) = 2*c i)
    (eq : ∀ i j, br (tilt T (x i) (c i) (w i) r) (tilt T (x j) (c j) (w j) r) =
      br (tilt U (x i) (c i) (w i) r) (tilt U (x j) (c j) (w j) r)) :
    (∀ i, Commute (T-U) (x i)) ∧ (∀ i, err (T-U) (c i) (w i) r = 0) := by
  have h (i : Fin 4) : Commute (T-U) (x i) := by
    apply sub_eq_zero.mp
    change br (T-U) (x i) = 0
    rw [(br_sub ..).1,v,u,sub_self]
  refine ⟨h,from_wedge x (fun i => err (T-U) (c i) (w i) r) s ?_ ?_ xx⟩
  · rw [err_sum _ _ _ _ _ h,err,cent,rd]
    simp [jordan]
  intro i j
  have e := eq i j
  rw [tilted_bracket _ _ _ _ _ _ _ _ (v i) (v j) (xx i j) (cx i j) (cx j i) (wx i j),
    tilted_bracket _ _ _ _ _ _ _ _ (u i) (u j) (xx i j) (cx i j) (cx j i) (wx i j)] at e
  rw [err_sub,err_sub,mul_sub,mul_sub]
  exact exchange_sub (add_right_cancel e)
end

section
variable {R : Type*} [Ring R]

theorem spin_conn {x y a b c d : R} (u : br x y = 2*d)
    (v : br a b = c+c) (p : Commute x b) (q : Commute y a) :
    br (2*x+a) b = c+c ∧ br (2*y+b) a = -(c+c) ∧
      br (2*x+a) (2*y+b) = (2*d+c)+(2*d+c)+((2*d+c)+(2*d+c))-(c+c) := by
  have e : br (2*x+a) b = br a b := by
    rw [two_mul,(br_add ..).1,(br_add ..).1,show br x b = 0 from sub_eq_zero.mpr p.eq]
    simp
  have f : br (2*y+b) a = br b a := by
    rw [two_mul,(br_add ..).1,(br_add ..).1,show br y a = 0 from sub_eq_zero.mpr q.eq]
    simp
  refine ⟨e.trans v,f.trans ((swap b a).trans (congrArg Neg.neg v)),?_⟩
  have l : br (2*x+a) y = 2*d+2*d := by
    rw [two_mul,(br_add ..).1,(br_add ..).1,u,show br a y=0 from sub_eq_zero.mpr q.symm.eq,add_zero]
  rw [(br_add ..).2,e,v,two_mul y,(br_add ..).2,l]
  abel

theorem prod_left (u v w : R) : br (u*v) w = u*br v w + br u w * v := by
  unfold br
  noncomm_ring

theorem spin_mixed (x y a b T v : R)
    (e : br T v= -(2*liftAt y b T)) (f : br v a= -(2*(x*b))) :
    br (liftAt x a T) v = -(2*(x*y*T))+br x v*T := by
  rw [liftAt,(br_add ..).1,prod_left,e,swap a v,f,liftAt]
  noncomm_ring

theorem cross_term [IsAddTorsionFree R] {d u v p q : R}
    (du : br d u = -p) (dv : br d v = -q) (dp : br d p = -u) (dq : br d q = -v)
    (eq : br u q = br v p) : br p q = -br u v := by
  have e := congrArg (br d) eq
  have aux (x y : R) : br d (br x y) = br (br d x) y + br x (br d y) := by
    rw [jac,sub_add_cancel]
  have left (x y : R) : br (-x) y = -br x y := by unfold br; noncomm_ring
  rw [aux,aux,du,dv,dq,dp,left,left,b_neg,b_neg,swap q p,swap v u] at e
  apply half_cancel
  rw [two_mul,two_mul]
  calc
    _ = (-(-br p q)+ -(-br u v))+(br p q - br u v) := by abel
    _ = _ := by rw [← e]; abel

variable [Algebra ℂ R]

theorem mixed_scale (u v p q : R) (r : ℂ)
    (eq : br u q = br v p) (e : br p q = -br u v) :
    br (u+r • p) (v+r • q) = (1-r*r) • br u v := by
  rw [(br_add ..).1,(br_add ..).2,(br_add ..).2,(scale_b ..).2,(scale_b ..).1,
    (scale_b ..).1,(scale_b ..).2,swap p v,eq,e,smul_neg,smul_neg,smul_neg,smul_smul,
    sub_smul,one_smul]
  abel
end

open FrameBoost.VectorCheck
open FieldTheory.Vacuum.ConcreteWeyl

theorem sum_br (x : F3 → Op) (y : Op) :
    br (∑ a, x a) y = ∑ a, br (x a) y := by
  simp only [br,Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib]

theorem dir_shift (i : F4) :
    shift i = ∑ a : F3, tangent a i * conn a - 3*pos i := by
  have m (x y z : Op) : x*(2*y+z)=x*y+x*y+x*z := by rw [two_mul,mul_add,mul_add]
  simp only [shift,grad,conn,m,Finset.sum_add_distrib,cliff]

theorem shift_comm (i : F4) (u : Op) (k : ∀ j, Commute u (pos j)) :
    br (shift i) u = ∑ a : F3, tangent a i * br (conn a) u := by
  have l : br (3*pos i) u=0 :=
    sub_eq_zero.mpr (((Commute.ofNat_left 3 u).mul_left (k i).symm).eq)
  rw [dir_shift,(br_sub ..).1,l,sub_zero,sum_br]
  apply Finset.sum_congr rfl
  intro a _
  rw [prod_left,show br (tangent a i) u=0 from
    sub_eq_zero.mpr (frame_commutes u k a i).symm.eq,zero_mul,add_zero]

theorem shift_pos (i j : F4) : br (shift i) (pos j) = br (shift j) (pos i) := by
  have t (a b : F4) : Commute (pos a) (pos b) := mono_commute _ _
  rw [shift_comm _ _ (t j),shift_comm _ _ (t i)]
  apply Finset.sum_congr rfl
  intro a _
  rw [conn_symbol,conn_symbol,two_mul,two_mul,mul_add,mul_add,
    (show tangent a i * tangent a j = tangent a j * tangent a i from (mono_commute (fp a i) (fp a j)).eq)]

theorem shift_cliff (i j : F4) : br (shift j) (cliff i) = -(2*(pos i*cliff j)) := by
  rw [shift_comm _ _ (cliff_commutes i)]
  conv_rhs => rw [cliff,Finset.mul_sum,Finset.mul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [conn_cliff,mul_neg,two_mul,two_mul,mul_add,← mul_assoc (tangent a j),
    (show tangent a j * pos i = pos i * tangent a j from (mono_commute (fp a j) (coord i)).eq),mul_assoc]

theorem connect (a : F3) :
    ∑ i, tangent a i * shift i = conn a := by
  have s : ∑ i, tangent a i * pos i = 0 := by
    have w (i : F4) : tangent a i * pos i = pos i * tangent a i :=
      (mono_commute (fp a i) (coord i)).eq
    simp only [w]
    exact tangent_zero _
  rw [contract_shift,contraction,s,project]
  simp [tangent_pair,conn,two_mul]

theorem Clifford_shifts (a b c : F3) (d : br (deriv a) (deriv b) = 2 * deriv c)
    (e : br (gam a) (gam b) = 2 * gam c) :
    br (conn a) (gam b) = gam c+gam c ∧ br (conn b) (gam a) = -(gam c+gam c) ∧
    br (conn a) (conn b) = conn c+conn c+(conn c+conn c)-(gam c+gam c) :=
  spin_conn d (e.trans (two_mul _)) (deriv_commute_pauli a _) (deriv_commute_pauli b _)

theorem independent (Z : Op) (r : ℂ) (hr : r*r ≠ 1)
    (h : ∀ a, r • br (conn a) Z = jordan Z (gam a)) : Z=0 := by
  obtain ⟨xy,_,zx⟩ := deriv_brackets
  obtain ⟨_,_,cc,ab,_,ca⟩ := gtable
  obtain ⟨nb,ma,nm⟩ := Clifford_shifts 0 1 2 xy ab
  obtain ⟨ka,nc,kn⟩ := Clifford_shifts 2 0 1 zx ca
  have k := curvature _ _ _ _ _ _ _ r hr (h 0) (h 1) (h 2) (ab.trans (two_mul _)) nb ma nm
  have j := curvature _ _ _ _ _ _ _ r hr (h 2) (h 0) (h 1) (ca.trans (two_mul _)) ka nc kn
  exact vanish _ _ _ _ _ r (h 0) (ab.trans (two_mul _)) nb j k cc

/-- Normalized by the nonzero cosine on the open strip.  The rotation
  bracket acquires the factor 1-r².  At physical times r=i tan η. -/
def SliceTest (G : Op) (r : ℂ) : Prop :=
  Norms G ∧ ∀ i j,
    br (tilt (G+G) (pos i) (cliff i) (shift i) r)
       (tilt (G+G) (pos j) (cliff j) (shift j) r) =
    (1-r*r) • rotation i j

theorem at_most (T U : Op) (r : ℂ) (hr : r*r ≠ 1)
    (u : SliceTest T r) (v : SliceTest U r) : T=U := by
  let Z := T+T-(U+U)
  have m : br (∑ i, pos i*shift i) Z = 0 := by
    rw [pos_shift]
    exact sub_eq_zero.mpr (Commute.ofNat_left 3 Z).neg_left.eq
  obtain ⟨h,w⟩ := all_err pos cliff shift (T+T) (U+U) r sphere radial m
    (fun i j => mono_commute (coord i) (coord j)) cliff_commutes shift_pos
    (Cauchy_test _ u.1.1 u.1.2) (Cauchy_test _ v.1.1 v.1.2)
    (fun i j => (u.2 i j).trans (v.2 i j).symm)
  have e (a : F3) : r • br (conn a) Z = jordan Z (gam a) := by
    have l := err_sum Z (tangent a) cliff shift r (frame_commutes Z h a)
    rw [project,connect] at l
    have q (i : F4) : err Z (cliff i) (shift i) r=0 := w i
    simp only [q,mul_zero,Finset.sum_const_zero] at l
    exact (sub_eq_zero.mp l.symm).symm
  apply half_cancel
  rw [two_mul,two_mul]
  exact sub_eq_zero.mp (independent Z r hr e)

theorem boost_cross (i j : F4) :
    br (boost Dbl i) (shift j) = br (boost Dbl j) (shift i) := by
  have t (a : F4) : br Dbl (shift a) = -(2*boost Dbl a) := by
    rw [doubled,(br_add ..).1,time_shift,two_mul,← neg_add,doubled]
  have v (a b : F4) : br (boost Dbl a) (shift b) =
      -(2*(pos a*pos b*Dbl)) + br (pos a) (shift b)*Dbl :=
    spin_mixed _ _ _ _ _ _ (t b) (shift_cliff a b)
  have q : pos i * pos j = pos j * pos i := (mono_commute _ _).eq
  rw [v,v,q,swap (pos i),swap (pos j),shift_pos]

theorem example_all (r : ℂ) : SliceTest dirac r := by
  have h := (temporal_iff dirac).mpr rfl
  refine ⟨⟨h.1,h.2.1⟩,?_⟩
  intro i j
  have e := cross_term (time_boost i) (time_boost j) (time_shift i) (time_shift j)
    (boost_cross i j)
  rw [← doubled]
  exact (mixed_scale _ _ _ _ _ (boost_cross i j) e).trans
    (congrArg (fun z : Op => (1-r*r) • z) (actual_bracket i j))

theorem exact_slice (G : Op) (r : ℂ) (hr : r*r ≠ 1) : SliceTest G r ↔ G=dirac :=
  ⟨fun h => at_most _ _ _ hr h (example_all r),fun h => h.symm ▸ example_all r⟩

def slope (t : ℝ) := Complex.I * (Real.tan t : ℂ)

theorem physical (t : ℝ) : slope t * slope t ≠ 1 := by
  intro h
  have e := congrArg Complex.re h
  simp [slope,Complex.mul_re,Complex.mul_im] at e
  nlinarith [sq_nonneg (Real.tan t)]

theorem instant (G : Op) (t : ℝ) : SliceTest G (slope t) ↔ G=dirac :=
  exact_slice G _ (physical t)

end
end FrameBoost.Slice
end
