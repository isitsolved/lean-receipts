import Physics.Spinor.Weyl

section
/-!
# The chiral boost bracket on the polynomial Cauchy core

The comparison uses the same spinors, inner product and quaternion frame as
ConcreteWeyl. A candidate is any complex-linear endomorphism. In the ring
calculation T = 2G, the lifts are twice the boosts and rotation is four
times the physical rotation. This keeps the identities integral.
-/

noncomputable section
namespace FrameBoost
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 125000
set_option maxRecDepth 4500

section RingCalculation
variable {R : Type*} [Ring R]

def br (A B : R) := A * B - B * A
def jordan (A B : R) := A * B + B * A

/-- T is twice the temporal generator. This is twice the boost. -/
def liftAt (x c T : R) := x * T + c

theorem exchange_sub {a b c d : R} (p : a-b=c-d) : a-c=b-d := by
  calc
    _ = (a-b)-(c-d)+(b-d) := by abel
    _ = _ := by rw [p,sub_self,zero_add]

theorem lift_product (x y c d T : R) (h : br T y = 2*d) (m : Commute c y) :
    liftAt x c T * liftAt y d T =
      x*y*(T*T) + x*jordan T d + x*(d*T) + y*(c*T) + c*d := by
  have q : T*y = 2*d + y*T := sub_eq_iff_eq_add.mp h
  calc
    _ = x*(T*y)*T + x*(T*d) + c*y*T + c*d := by unfold liftAt; noncomm_ring
    _ = _ := by rw [q,m.eq]; unfold jordan; noncomm_ring

theorem boost_bracket (x y c d T : R)
    (u : br T x = 2*c) (v : br T y = 2*d) (e : Commute x y)
    (r : Commute c y) (s : Commute d x) :
    br (liftAt x c T) (liftAt y d T) =
      x*jordan T d - y*jordan T c + br c d := by
  rw [br,lift_product _ _ _ _ _ v r,lift_product _ _ _ _ _ u s,e.eq]
  unfold br
  abel

theorem half_cancel [IsAddTorsionFree R] {x y : R} (h : 2*x=2*y) : x=y := by
  apply IsAddTorsionFree.nsmul_right_injective (by decide : (2:ℕ) ≠ 0)
  simpa only [two_nsmul,two_mul] using h

theorem casimir_step [IsAddTorsionFree R] {x c T L : R}
    (e : br T x = 2*c) (z : T^2 + 2*T = 4*L+3) :
    jordan T c = 2*(br L x - c) := by
  have k : br (T^2+2*T) x = jordan T (br T x) + 2*br T x := by
    unfold br jordan
    noncomm_ring
  rw [e,z] at k
  apply half_cancel
  calc
    _ = (jordan T (2*c) + 2*(2*c)) - 2*(2*c) := by unfold jordan; noncomm_ring
    _ = _ := by rw [← k]; unfold br; noncomm_ring

theorem from_wedge (x K : Fin 4 → R) (s : ∑ i, x i * x i = 1)
    (u : ∑ i, x i * K i = 0) (h : ∀ i j, x i * K j = x j * K i)
    (v : ∀ i j, Commute (x i) (x j)) (j : Fin 4) : K j = 0 := by
  calc
    _ = (∑ i, x i * x i) * K j := by rw [s,one_mul]
    _ = x j * ∑ i, x i * K i := by
      rw [Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_assoc,h i j,← mul_assoc,(v i j).eq,mul_assoc]
    _ = _ := by rw [u,mul_zero]

theorem sum_jordan (P : R) (x c : Fin 4 → R) (h : ∀ i, Commute P (x i)) :
    (∑ i, x i * jordan P (c i)) = jordan P (∑ i, x i * c i) := by
  simp only [jordan,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_add,← mul_assoc,(h i).symm.eq,mul_assoc,mul_assoc]

theorem no_extra [IsAddTorsionFree R] (P a b c : R)
    (ab : a*b = c) (cc : c*c = -1)
    (u : jordan P a = 0) (v : jordan P b = 0) (w : jordan P c = 0) : P = 0 := by
  have ua : P*a = -(a*P) := eq_neg_of_add_eq_zero_left u
  have vb : P*b = -(b*P) := eq_neg_of_add_eq_zero_left v
  have e : P*c = c*P := by
    rw [← ab,← mul_assoc,ua,neg_mul,mul_assoc,vb,mul_neg,neg_neg,mul_assoc]
  have k : 2*(P*c) = 2*0 := by rw [two_mul,e,mul_zero]; rwa [jordan,e] at w
  have q : P*c = 0 := half_cancel k
  have y : P*(c*c) = 0 := by rw [← mul_assoc,q,zero_mul]
  simpa only [cc,mul_neg,mul_one,neg_eq_zero] using y

/-- Uniqueness by two coordinate contractions and the volume sign.
    No bound on the differential order of the two operators is used. -/
theorem rigidity [IsAddTorsionFree R] (x c : Fin 4 → R) (f : Fin 3 → Fin 4 → R)
    (g : Fin 3 → R) (T U : R)
    (sphere : ∑ i, x i * x i = 1)
    (xx : ∀ i j, Commute (x i) (x j))
    (cx : ∀ i j, Commute (c i) (x j))
    (radial : ∑ i, x i * c i = 0)
    (frame : ∀ a, ∑ i, f a i * c i = g a)
    (linear : ∀ A : R, (∀ i, Commute A (x i)) → ∀ a i, Commute A (f a i))
    (orient : g 0 * g 1 = g 2) (sq : g 2 * g 2 = -1)
    (p : ∀ i, br T (x i) = 2 * c i) (q : ∀ i, br U (x i) = 2 * c i)
    (b : ∀ i j, br (liftAt (x i) (c i) T) (liftAt (x j) (c j) T) =
      br (liftAt (x i) (c i) U) (liftAt (x j) (c j) U)) : T = U := by
  let P := T-U
  have h (i : Fin 4) : Commute P (x i) := by
    change (T-U)*x i=x i*(T-U)
    have a := (p i).trans (q i).symm
    unfold br at a
    rw [sub_mul,mul_sub]
    exact exchange_sub a
  have z : ∑ i, x i * jordan P (c i) = 0 := by
    rw [sum_jordan _ _ _ h,radial,jordan,mul_zero,zero_mul,add_zero]
  have wedge (i j : Fin 4) : x i * jordan P (c j) = x j * jordan P (c i) := by
    have a := b i j
    rw [boost_bracket _ _ _ _ _ (p i) (p j) (xx i j) (cx i j) (cx j i),
        boost_bracket _ _ _ _ _ (q i) (q j) (xx i j) (cx i j) (cx j i)] at a
    have s (d : R) : jordan P d = jordan T d - jordan U d := by
      unfold P jordan
      noncomm_ring
    rw [s,s,mul_sub,mul_sub]
    exact exchange_sub (add_right_cancel a)
  have each : ∀ i, jordan P (c i) = 0 :=
    from_wedge x (fun i => jordan P (c i)) sphere z wedge xx
  have fzero (a : Fin 3) : jordan P (g a) = 0 := by
    rw [← frame a,← sum_jordan _ _ _ (linear P h a)]
    simp only [each,mul_zero,Finset.sum_const_zero]
  exact sub_eq_zero.mp (no_extra P _ _ _ orient sq (fzero 0) (fzero 1) (fzero 2))

end RingCalculation

open FieldTheory.Vacuum FieldTheory.Vacuum.PolynomialDensity FieldTheory.Vacuum.PolynomialSymmetry
open FieldTheory.Vacuum.ConcreteWeyl FieldTheory.Vacuum.Geometry
open MeasureTheory
open scoped ComplexConjugate
abbrev S := Round 4 1
abbrev Op := Module.End ℂ Spinor
abbrev F4 := Fin 4
abbrev F3 := Fin 3
abbrev valP := eval (roundCoord ℂ 4 1)
abbrev toL := evalL2 μ (roundCoord ℂ 4 1)
abbrev ev := toL.rangeRestrict
abbrev coord (i : F4) : P := MvPolynomial.X i

theorem lift_eq {p q : P} (h : valP p = valP q) : ev p = ev q := by
  apply Subtype.ext
  exact congrArg (ContinuousMap.toLp 2 μ ℂ) h

theorem scalar_covered (x : Scalar) : ∃ p, x=ev p := by
  obtain ⟨p,h⟩ := x.property
  exact ⟨p,Subtype.ext h.symm⟩

/-- Descend ordinary multiplication through the actual polynomial L² quotient. -/
def mult (p : P) : Module.End ℂ Scalar :=
  let g := ev.comp (LinearMap.mul ℂ P p)
  (toL.ker.liftQ g (by
    intro q hq
    apply LinearMap.mem_ker.mpr
    have a : valP q = valP 0 := by
      apply (ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) μ)
      change toL q = toL 0
      rw [map_zero]
      exact LinearMap.mem_ker.mp hq
    change ev (p*q) = 0
    calc
      _ = ev 0 := lift_eq (by rw [map_mul,a,map_zero,mul_zero])
      _ = 0 := map_zero _)).comp toL.quotKerEquivRange.symm.toLinearMap

theorem mult_ev (p q : P) : mult p (ev q) = ev (p*q) := by
  unfold mult
  dsimp only
  have h : toL.quotKerEquivRange.symm (ev q) = toL.ker.mkQ q :=
    toL.quotKerEquivRange_symm_apply_image q ⟨q,rfl⟩
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,h,Submodule.mkQ_apply,Submodule.liftQ_apply]
  rfl

def times (p : P) : Op := fromPair ((mult p).prodMap (mult p))

theorem unpack_times (p : P) (x : Spinor) :
    unpack (times p x) = (mult p (unpack x).1,mult p (unpack x).2) := by
  simp [times,fromPair]

def pair (p q : P) := unpack.symm (ev p,ev q)

theorem spin_ext {s t : Op} (h : ∀ p q, unpack (s (pair p q)) = unpack (t (pair p q))) :
    s=t := by
  apply LinearMap.ext
  intro x
  obtain ⟨p,hp⟩ := scalar_covered (unpack x).1
  obtain ⟨q,hq⟩ := scalar_covered (unpack x).2
  have ex : x = pair p q := by
    apply unpack.injective
    rw [pair,unpack.apply_symm_apply,← hp,← hq]
  rw [ex]
  exact unpack.injective (h p q)

def mono : P →+* Op where
  toFun := times
  map_zero' := by
    apply spin_ext
    intro p q
    simp [unpack_times,pair,mult_ev]
  map_one' := by
    apply spin_ext
    intro p q
    simp [unpack_times,pair,mult_ev]
  map_mul' a b := by
    apply spin_ext
    intro p q
    simp [Module.End.mul_apply,unpack_times,pair,mult_ev,mul_assoc]
  map_add' a b := by
    apply spin_ext
    intro p q
    simp [unpack_times,pair,mult_ev,add_mul]

theorem mono_equal {p q : P} (h : ∀ x : S, valP p x = valP q x) :
    mono p = mono q := by
  have u : valP p = valP q := ContinuousMap.ext h
  have w (t : P) : ev (p*t) = ev (q*t) := lift_eq (by rw [map_mul,map_mul,u])
  apply spin_ext
  intro a b
  change unpack (times p (pair a b)) = unpack (times q (pair a b))
  simp only [unpack_times,pair,unpack.apply_symm_apply,mult_ev,w]

theorem mono_smul (r : ℂ) (p : P) : mono (r • p) = r • mono p := by
  change times (r • p) = r • times p
  apply spin_ext
  intro a b
  simp [unpack_times,pair,mult_ev]

theorem mono_commute (p q : P) : Commute (mono p) (mono q) := by
  change mono p * mono q = mono q * mono p
  rw [← map_mul,← map_mul,mul_comm]

theorem mono_pauli (p : P) (G : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (mono p) (pauli G) := by
  change times p * pauli G = pauli G * times p
  apply LinearMap.ext
  intro x
  apply unpack.injective
  simp [Module.End.mul_apply,unpack_times,unpack_pauli]

def pos (i : F4) := mono (coord i)

theorem value_X (i : F4) (x : S) : valP (coord i) x = (x.val i : ℂ) := by
  rw [eval_apply,coord,MvPolynomial.eval_X]
  rfl

theorem coord_symmetric (i : F4) : (mult (coord i)).IsSymmetric := by
  intro x y
  obtain ⟨p,rfl⟩ := scalar_covered x
  obtain ⟨q,rfl⟩ := scalar_covered y
  rw [mult_ev,mult_ev]
  change inner ℂ (ContinuousMap.toLp 2 μ ℂ (valP (coord i * p))) (ContinuousMap.toLp 2 μ ℂ (valP q)) =
    inner ℂ (ContinuousMap.toLp 2 μ ℂ (valP p)) (ContinuousMap.toLp 2 μ ℂ (valP (coord i * q)))
  rw [ContinuousMap.inner_toLp,ContinuousMap.inner_toLp,map_mul,map_mul]
  apply integral_congr_ae
  filter_upwards with z
  simp only [ContinuousMap.mul_apply,value_X,map_mul,Complex.conj_ofReal]
  ring

theorem pos_symmetric (i : F4) : LinearMap.IsSymmetric (𝕜:=ℂ) (E:=Spinor) (pos i) := by
  intro x y
  change inner ℂ (times (coord i) x) y = inner ℂ x (times (coord i) y)
  rw [spinor_inner,spinor_inner,unpack_times,unpack_times]
  exact congrArg₂ (· + ·) (coord_symmetric i _ _) (coord_symmetric i _ _)

/-- Tangent frame coordinates and the independent spin matrices. -/
def fp (a : F3) (i : F4) : P := linearField (ambientCoeffs (axis a)) (coord i)
def tangent (a : F3) (i : F4) := mono (fp a i)
def gam (a : F3) := pauli (clifford a)
def cliff (i : F4) := ∑ a : F3, tangent a i * gam a

theorem value_axis (a : F3) (i : F4) (x : S) :
    valP (fp a i) x = ((axis a x.val) i : ℂ) := by
  rw [eval_apply,fp,linearField_eval]
  rw [Finset.sum_eq_single i]
  · rw [coord,MvPolynomial.pderiv_X_self,map_one,mul_one]
    exact ambientCoeffs_apply (axis a) x.val i
  · intro j _ h
    rw [coord,MvPolynomial.pderiv_X_of_ne (Ne.symm h),map_zero,mul_zero]
  · simp

theorem sphere_coord (x : S) : dot (fun i => x.val i) (fun i => x.val i) = 1 := by
  have u := mem_sphere_zero_iff_norm.mp x.property
  have e := EuclideanSpace.real_norm_sq_eq x.val
  rw [u,one_pow] at e
  simpa only [dot,pow_two] using e.symm

theorem gram (p q : F4 → P) (m : P)
    (h : ∀ x : S, ∑ i, valP (p i) x * valP (q i) x = valP m x) :
    (∑ i, mono (p i) * mono (q i)) = mono m := by
  simp only [← map_mul,← map_sum]
  apply mono_equal
  intro x
  simpa only [map_sum,map_mul,ContinuousMap.sum_apply,ContinuousMap.mul_apply] using h x

theorem sphere : ∑ i, pos i * pos i = 1 := by
  rw [← map_one mono]
  apply gram
  intro x
  simp only [value_X,map_one,ContinuousMap.one_apply,← Complex.ofReal_mul,← Complex.ofReal_sum]
  rw [show ∑ i, x.val i*x.val i = 1 from sphere_coord x, Complex.ofReal_one]

theorem tangent_zero (a : F3) : ∑ i, pos i * tangent a i = 0 := by
  rw [← map_zero mono]
  apply gram
  intro x
  simp only [value_X,value_axis,map_zero,ContinuousMap.zero_apply,← Complex.ofReal_mul,← Complex.ofReal_sum]
  obtain ⟨h,k,l,_⟩ := round_frame_gram _ (sphere_coord x)
  have z : ∑ i, x.val i*(axis a x.val) i = 0 := by
    fin_cases a
    · exact h
    · exact k
    · exact l
  rw [z,Complex.ofReal_zero]

theorem tangent_pair (a b : F3) :
    ∑ i, tangent a i * tangent b i = if a = b then 1 else 0 := by
  have e : (if a = b then (1:Op) else 0) = mono (if a=b then 1 else 0) := by
    split <;> simp
  rw [e]
  apply gram
  intro x
  have r : ∑ i, (axis a x.val) i * (axis b x.val) i = if a=b then 1 else 0 := by
    obtain ⟨_,_,_,h,k,l,u,v,w⟩ := round_frame_gram _ (sphere_coord x)
    have m := fun a b : (Fin 4 → ℝ) => show dot a b = dot b a by
      unfold dot; apply Finset.sum_congr rfl; intro i _; exact mul_comm _ _
    fin_cases a <;> fin_cases b
    · exact u
    · exact h
    · exact (m _ _).trans l
    · exact (m _ _).trans h
    · exact v
    · exact k
    · exact l
    · exact (m _ _).trans k
    · exact w
  simp only [value_axis,← Complex.ofReal_mul,← Complex.ofReal_sum,r]
  split <;> simp

theorem linear_entry (a : F3) (i : F4) :
    fp a i = ∑ j, ambientCoeffs (axis a) i j • coord j := by
  simp only [fp,coord,linearField,LinearMap.sum_apply,LinearMap.smul_apply,coordDeriv,
    LinearMap.coe_mk,AddHom.coe_mk,MvPolynomial.pderiv_X]
  classical
  calc
    _ = ∑ u : F4, if u=i then ∑ j, ambientCoeffs (axis a) u j • (MvPolynomial.X j : P)
         else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      by_cases h : u=i
      · simp [h]
      · simp [h,Ne.symm h]
    _ = _ := by simp

theorem frame_commutes (A : Op) (h : ∀ i, Commute A (pos i))
    (a : F3) (i : F4) : Commute A (tangent a i) := by
  change A * mono (fp a i) = mono (fp a i) * A
  rw [linear_entry,map_sum,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [mono_smul,mul_smul_comm,smul_mul_assoc]
  exact congrArg (_ • ·) (h j).eq

theorem cliff_commutes (i j : F4) : Commute (cliff i) (pos j) := by
  change (∑ a : F3, tangent a i * gam a) * pos j = pos j * (∑ a : F3, tangent a i * gam a)
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  exact ((mono_commute (fp a i) (coord j)).mul_left
    (mono_pauli (coord j) (clifford a)).symm).eq

theorem contract (x : F4 → Op) :
    ∑ i, x i * cliff i = ∑ a : F3, (∑ i, x i * tangent a i) * gam a := by
  simp only [cliff,Finset.mul_sum,Finset.sum_mul,← mul_assoc]
  exact Finset.sum_comm

theorem radial : ∑ i, pos i * cliff i = 0 := by
  rw [contract]
  simp [tangent_zero]

theorem project (a : F3) : ∑ i, tangent a i * cliff i = gam a := by
  rw [contract]
  simp [tangent_pair]

theorem handed : gam 0 * gam 1 = gam 2 ∧ gam 2 * gam 2 = -1 := by
  obtain ⟨_,_,aa,ab,_⟩ := spin_clifford_table
  change pauli spinA * pauli spinB = pauli spinC ∧ pauli spinC * pauli spinC = -1
  rw [← pauli_mul,← pauli_mul,ab,aa,pauli_neg,pauli_one]
  exact ⟨rfl,rfl⟩

theorem coord_leibniz (A : F4 → F4 → ℂ) (p q : P) :
    linearField A (p*q) = linearField A p*q+p*linearField A q := by
  simp only [linearField,LinearMap.sum_apply,LinearMap.smul_apply,coordDeriv,LinearMap.coe_mk,
    AddHom.coe_mk,MvPolynomial.pderiv_mul,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [MvPolynomial.smul_eq_C_mul,MvPolynomial.smul_eq_C_mul,MvPolynomial.smul_eq_C_mul]
  ring

theorem axial (a : F3) (p : P) :
    axisD a (ev p) = ev (linearField (ambientCoeffs (axis a)) p) := by
  exact roundGenerator_eval μ (axis a) _ p

theorem scalar_comm (a : F3) (i : F4) (x : Scalar) :
    axisD a (mult (coord i) x) - mult (coord i) (axisD a x) =
      mult (fp a i) x := by
  obtain ⟨p,rfl⟩ := scalar_covered x
  rw [mult_ev,axial,axial,mult_ev,mult_ev,coord_leibniz,map_add,add_sub_cancel_right]
  rfl

theorem axis_comm (a : F3) (i : F4) : br (deriv a) (pos i) = tangent a i := by
  change deriv a * times (coord i) - times (coord i) * deriv a = times (fp a i)
  apply LinearMap.ext
  intro x
  apply unpack.injective
  simp only [LinearMap.sub_apply,Module.End.mul_apply,map_sub,unpack_deriv,unpack_times,Prod.mk_sub_mk,
    scalar_comm]

theorem principal_comm (a : F3) (i : F4) : br (principal a) (pos i) = tangent a i * gam a := by
  have e : Commute (pos i) (gam a) := mono_pauli _ _
  have v : Commute (tangent a i) (gam a) := mono_pauli _ _
  change gam a * deriv a * pos i - pos i * (gam a * deriv a) = _
  rw [mul_assoc,← mul_assoc (pos i),e.eq,mul_assoc,← mul_sub]
  rw [show deriv a * pos i - pos i * deriv a = tangent a i from axis_comm a i,v.eq]

theorem concrete_comm (i : F4) : br Dbl (pos i) = 2 * cliff i := by
  have e := principal_comm 0 i
  have f := principal_comm 1 i
  have g := principal_comm 2 i
  rw [cliff,Fin.sum_univ_three,← e,← f,← g]
  unfold br Dbl
  noncomm_ring

theorem doubled : Dbl = dirac + dirac := by
  apply LinearMap.ext
  intro x
  rw [doubled_eq,LinearMap.add_apply]
  exact two_smul ℂ (dirac x)

local instance core_additive : IsAddTorsionFree (Spinor →ₗ[ℂ] Spinor) where
  nsmul_right_injective n hn x y h := by
    change n • x = n • y at h
    rw [← Nat.cast_smul_eq_nsmul ℂ n x,← Nat.cast_smul_eq_nsmul ℂ n y] at h
    exact smul_right_injective Op (by exact_mod_cast hn : (n:ℂ) ≠ 0) h

theorem dirac_comm (i : F4) : br dirac (pos i) = cliff i := by
  apply half_cancel
  rw [← concrete_comm,doubled]
  unfold br
  noncomm_ring

/-- The rotation target uses only the nonnegative componentwise round
    Laplacian and the representation of the spin frame. -/
def lap : Op := -(deriv 0 * deriv 0 + deriv 1 * deriv 1 + deriv 2 * deriv 2)
def axisTerm (i : F4) : Op := br lap (pos i) - cliff i
def rotation (i j : F4) : Op :=
  pos i * (2 * axisTerm j) - pos j * (2 * axisTerm i) + br (cliff i) (cliff j)

def boost (T : Op) (i : F4) : Op := liftAt (pos i) (cliff i) T

def Admissible (T : Op) : Prop :=
  LinearMap.IsSymmetric (𝕜:=ℂ) (E:=Spinor) T ∧ (∀ i, LinearMap.IsSymmetric (𝕜:=ℂ) (E:=Spinor) (boost T i)) ∧
    ∀ i j, br (boost T i) (boost T j) = rotation i j

theorem initial_symm (i : F4) : LinearMap.IsSymmetric (𝕜:=ℂ) (E:=Spinor) (boost Dbl i) := by
  have e : boost Dbl i = pos i * dirac + dirac * pos i := by
    rw [boost,liftAt,doubled,← dirac_comm i]
    unfold br
    noncomm_ring
  rw [e]
  intro x y
  simp only [LinearMap.add_apply,Module.End.mul_apply,inner_add_left,inner_add_right]
  rw [pos_symmetric i,dirac_symmetric,dirac_symmetric (pos i x) y,pos_symmetric i x _,add_comm]

theorem actual_bracket (i j : F4) :
    br (boost Dbl i) (boost Dbl j) = rotation i j := by
  have r (k : F4) : jordan Dbl (cliff k) = 2 * axisTerm k :=
    casimir_step (L:=lap) (concrete_comm k) shifted_casimir
  rw [boost,boost,boost_bracket _ _ _ _ _ (concrete_comm i) (concrete_comm j)
    (mono_commute (coord i) (coord j)) (cliff_commutes i j) (cliff_commutes j i),r,r]
  rfl

theorem realized : Admissible Dbl :=
  ⟨doubled.symm ▸ dirac_symmetric.add dirac_symmetric,initial_symm,actual_bracket⟩

theorem tangent_symm (a : F3) (i : F4) :
    LinearMap.IsSymmetric (𝕜:=ℂ) (E:=Spinor) (tangent a i) := by
  rw [← axis_comm a i]
  intro x y
  simp only [br,LinearMap.sub_apply,Module.End.mul_apply,inner_sub_left,inner_sub_right]
  rw [deriv_skew,pos_symmetric i,pos_symmetric i,deriv_skew]
  abel

theorem cliff_skew (i : F4) (x y : Spinor) :
    inner ℂ (cliff i x) y = -inner ℂ x (cliff i y) := by
  have h (a : F3) : inner ℂ ((tangent a i * gam a) x) y =
      -inner ℂ x ((tangent a i * gam a) y) := by
    have e : Commute (tangent a i) (gam a) := mono_pauli _ _
    rw [Module.End.mul_apply,tangent_symm a i, e.eq,Module.End.mul_apply]
    exact pauli_skew _ (clifford_skew a) _ _
  simp only [cliff,Fin.sum_univ_three,LinearMap.add_apply,inner_add_left,inner_add_right,h]
  abel

/-- Unitarity places the spatial Clifford symbol in the time commutator.
    This argument is independent of any guessed generator. -/
theorem Cauchy_test (T : Op) (p : LinearMap.IsSymmetric (𝕜:=ℂ) (E:=Spinor) T)
    (v : ∀ i, LinearMap.IsSymmetric (𝕜:=ℂ) (E:=Spinor) (boost T i)) (i : F4) :
    br T (pos i) = 2 * cliff i := by
  apply LinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  have e := v i y x
  simp only [boost,liftAt,LinearMap.add_apply,Module.End.mul_apply,inner_add_left,inner_add_right] at e
  rw [pos_symmetric i,p,cliff_skew,← sub_eq_add_neg] at e
  simp only [br,LinearMap.sub_apply,two_mul,LinearMap.add_apply,Module.End.mul_apply,inner_sub_right,
    inner_add_right]
  rw [sub_eq_iff_eq_add.mp e]
  abel

/-- Its proof uses neither a Weyl operator nor a pre-existing solution. -/
theorem at_most_one (T U : Op) (v : Admissible T) (w : Admissible U) : T = U :=
  rigidity pos cliff tangent gam T U sphere
    (fun i j => mono_commute (coord i) (coord j)) cliff_commutes radial project
    frame_commutes handed.1 handed.2 (Cauchy_test T v.1 v.2.1) (Cauchy_test U w.1 w.2.1)
    (fun i j => (v.2.2 i j).trans (w.2.2 i j).symm)

theorem unique_generator (T : Op) : Admissible T ↔ T = Dbl :=
  ⟨fun h => at_most_one T Dbl h realized,fun e => e.symm ▸ realized⟩

/-- The actual undoubled time generator is selected by the candidate tests. -/
theorem temporal_iff (G : Op) : Admissible (G+G) ↔ G=dirac := by
  rw [unique_generator,doubled]
  exact ⟨fun h => half_cancel (by rw [two_mul,two_mul,h]),fun h => by rw [h]⟩

end FrameBoost
end
end
