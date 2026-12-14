import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A first-order lifting obstruction and a power decomposition

We work with arbitrary integral polynomials U, H and T. If
`U * H^e - p * T = A * B` with e ≥ 2, reduction modulo p cannot give
a common prime divisor of A, B and H unless it also divides T.
This uses only arithmetic in ℤ[X] and 𝔽ₚ[X]. In particular it allows p ∣ e
and inseparable or repeated factors of H modulo p.
-/

noncomputable section
open Polynomial
namespace Trinomial.Lifting
variable {p e : ℕ}

abbrev red (p : ℕ) := Int.castRingHom (ZMod p)

lemma red_p (p : ℕ) : red p (p : ℤ) = 0 := by
  simp [red]

lemma ker_red {P : ℤ[X]} (hp : P.map (red p) = 0) : C (p:ℤ) ∣ P := by
  rw [C_dvd_iff_dvd_coeff]
  intro i
  have h := congrArg (fun T : (ZMod p)[X] => T.coeff i) hp
  simp only [coeff_map,coeff_zero] at h
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h

lemma lift_dvd {P Z : ℤ[X]} (hp : Z.map (red p) ∣ P.map (red p)) :
    ∃ Q R : ℤ[X], P = Z*Q + C (p:ℤ)*R := by
  obtain ⟨q,hq⟩ := hp
  obtain ⟨Q,rfl⟩ := Polynomial.map_surjective (red p) (ZMod.intCast_surjective (n:=p)) q
  obtain ⟨R,hR⟩ := ker_red (p:=p) (P := P - Z*Q)
    (by rw [Polynomial.map_sub,Polynomial.map_mul,hq,sub_self])
  exact ⟨Q,R,by linear_combination hR⟩

variable [Fact p.Prime]
variable {A B U H T : ℤ[X]}

lemma cancel_mod_sq {Z R : ℤ[X]} (hz : Z.map (red p) ≠ 0)
    (hh : Z ∣ C (p:ℤ)*T - C (p:ℤ) * (C (p:ℤ) * R)) :
    Z.map (red p) ∣ T.map (red p) := by
  obtain ⟨Q,hQ⟩ := hh
  have hm := congrArg (Polynomial.map (red p)) hQ
  simp only [Polynomial.map_sub,Polynomial.map_mul,map_C,red_p,C_0,zero_mul,sub_zero] at hm
  obtain ⟨L,hL⟩ := ker_red (p:=p) (mul_eq_zero.mp hm.symm |>.resolve_left hz)
  have hu : T = Z*L + C (p:ℤ) * R := by
    apply mul_left_cancel₀ (C_ne_zero.mpr (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))
    rw [hL] at hQ
    linear_combination hQ
  exact ⟨L.map (red p), by rw [hu,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,
    map_C,red_p,C_0,zero_mul,add_zero]⟩

/-- Any common nonconstant factor seen twice in both products divides the
first-order perturbation modulo p. This works even for reducible z. -/
theorem joint_dvd {J : ℤ[X]} (hf : H*J - C (p:ℤ)*T = A*B)
    {z : (ZMod p)[X]} (hz : z ≠ 0) (ha : z ∣ A.map (red p)) (hb : z ∣ B.map (red p))
    (hc : z ∣ H.map (red p)) (hd : z ∣ J.map (red p)) : z ∣ T.map (red p) := by
  obtain ⟨Z,rfl⟩ := Polynomial.map_surjective (red p) (ZMod.intCast_surjective (n:=p)) z
  obtain ⟨a,b,hu⟩ := lift_dvd ha
  obtain ⟨c,d,hw⟩ := lift_dvd hb
  obtain ⟨r,s,hk⟩ := lift_dvd hc
  obtain ⟨v,w,hj⟩ := lift_dvd hd
  apply cancel_mod_sq (R:=s*w-b*d) hz
  have ha' : Z ∣ A*B - C (p:ℤ) * (C (p:ℤ) * (b*d)) := by
    refine ⟨a*B + C (p:ℤ)*b*c, ?_⟩
    rw [hu,hw]
    ring
  have hh' : Z ∣ H*J - C (p:ℤ) * (C (p:ℤ) * (s*w)) := by
    refine ⟨r*J + C (p:ℤ)*s*v, ?_⟩
    rw [hk,hj]
    ring
  convert dvd_sub hh' ha' using 1
  linear_combination -hf

lemma mod_prod (hf : U * H^e - C (p:ℤ)*T = A*B) :
    A.map (red p) * B.map (red p) = U.map (red p) * (H.map (red p))^e := by
  rw [← Polynomial.map_mul,← hf,Polynomial.map_sub,Polynomial.map_mul,
    Polynomial.map_pow,Polynomial.map_mul,map_C,red_p,C_0,zero_mul,sub_zero]

theorem coprime_mod (he : 2 ≤ e) (hf : U * H^e - C (p:ℤ)*T = A*B)
    (ha : A.map (red p) ≠ 0)
    (hau : IsCoprime (A.map (red p)) (U.map (red p)))
    (hht : IsCoprime (H.map (red p)) (T.map (red p))) :
    IsCoprime (A.map (red p)) (B.map (red p)) := by
  apply isCoprime_of_prime_dvd (fun hh => ha hh.1)
  intro z hz za zb
  have zh : z ∣ H.map (red p) := by
    exact hz.dvd_of_dvd_pow ((hz.dvd_or_dvd (show z ∣ U.map (red p) * (H.map (red p))^e by
      rw [← mod_prod hf]; exact dvd_mul_of_dvd_left za _)).resolve_left
        (fun zu => hz.not_isUnit (hau.isUnit_of_dvd' za zu)))
  have hj : H * (U * H^(e-1)) - C (p:ℤ)*T = A*B := by
    rw [← hf,← mul_assoc,mul_comm H U,mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega)]
  have zd : z ∣ (U * H^(e-1)).map (red p) := by
    rw [Polynomial.map_mul,Polynomial.map_pow]
    exact dvd_mul_of_dvd_right (dvd_pow zh (by omega)) _
  exact hz.not_isUnit (hht.isUnit_of_dvd' zh (joint_dvd hj hz.ne_zero za zb zh zd))


/-- The power dividing A is associated to A without a monicity hypothesis. -/
theorem associated_power (he : 2 ≤ e) (hf : U * H^e - C (p:ℤ)*T = A*B)
    (ha : A.map (red p) ≠ 0)
    (hau : IsCoprime (A.map (red p)) (U.map (red p)))
    (hht : IsCoprime (H.map (red p)) (T.map (red p))) :
    ∃ R : (ZMod p)[X], Associated (R^e) (A.map (red p)) := by
  have hd := hau.dvd_of_dvd_mul_left (show A.map (red p) ∣ U.map (red p)*(H.map (red p))^e by
    rw [← mod_prod hf]; exact dvd_mul_right _ _)
  obtain ⟨D,hD⟩ := hd
  have hB : B.map (red p) = U.map (red p)*D := by
    apply mul_left_cancel₀ ha
    rw [mod_prod hf,hD]
    ring
  have hab := coprime_mod he hf ha hau hht
  rw [hB] at hab
  exact exists_associated_pow_of_mul_eq_pow' hab.of_mul_right_right hD.symm

/-- A monic factor away from U contains full e-fold multiplicities, even when
the characteristic divides e or the polynomial H is inseparable. -/
theorem power_decomposition (he : 2 ≤ e) (hf : U * H^e - C (p:ℤ)*T = A*B)
    (ha : (A.map (red p)).Monic)
    (hau : IsCoprime (A.map (red p)) (U.map (red p)))
    (hht : IsCoprime (H.map (red p)) (T.map (red p))) :
    ∃ R S : (ZMod p)[X], R.Monic ∧ IsCoprime R S ∧
      H.map (red p) = R*S ∧ A.map (red p) = R^e ∧ B.map (red p) = U.map (red p)*S^e := by
  obtain ⟨D,hD⟩ := associated_power he hf ha.ne_zero hau hht
  have hn : D ≠ 0 := by
    intro h
    have e0 : D^e = 0 := by rw [h,zero_pow (by omega)]
    have hv := hD.dvd
    rw [e0,zero_dvd_iff] at hv
    exact ha.ne_zero hv
  let R := normalize D
  have hr : R.Monic := monic_normalize hn
  have hA : A.map (red p) = R^e := by
    have d₁ : R^e ∣ A.map (red p) :=
      dvd_trans (pow_dvd_pow_of_dvd (normalize_associated D).dvd e) hD.dvd
    have d₂ : A.map (red p) ∣ R^e :=
      dvd_trans hD.symm.dvd (pow_dvd_pow_of_dvd (normalize_associated D).symm.dvd e)
    simpa only [ha.normalize_eq_self,(hr.pow e).normalize_eq_self] using normalize_eq_normalize d₂ d₁
  have hRH : R ∣ H.map (red p) := by
    apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (n:=e) (by omega)).mp
    rw [← hA]
    exact hau.dvd_of_dvd_mul_left (by rw [← mod_prod hf]; exact dvd_mul_right _ _)
  obtain ⟨S,hS⟩ := hRH
  have hB : B.map (red p) = U.map (red p)*S^e := by
    apply mul_left_cancel₀ ha.ne_zero
    rw [mod_prod hf,hS,hA,mul_pow]
    ring
  refine ⟨R,S,hr,?_,hS,hA,hB⟩
  have hab := coprime_mod he hf ha.ne_zero hau hht
  rw [hA,hB] at hab
  have hR := hab.of_mul_right_right.of_isCoprime_of_dvd_left (dvd_pow (dvd_refl R) (by omega))
  exact hR.of_isCoprime_of_dvd_right (dvd_pow (dvd_refl S) (by omega))


/-- A constant perturbation of exact p-adic order one. No parity restrictions
are imposed on p or e. In particular u may be 1 or -1. -/
theorem factor_mod_prime {u : ℤ} (he : 2 ≤ e) (hu : ¬(p:ℤ) ∣ u)
    (hf : X * H^e - C ((p:ℤ)*u) = A*B) (ha : A.Monic) (ha0 : ¬(p:ℤ) ∣ A.coeff 0) :
    IsCoprime (A.map (red p)) (B.map (red p)) ∧
    ∃ R S : (ZMod p)[X], R.Monic ∧ IsCoprime R S ∧
      H.map (red p) = R*S ∧ A.map (red p) = R^e ∧ B.map (red p) = X*S^e ∧
      A.natDegree = e*R.natDegree := by
  have haX : IsCoprime (A.map (red p)) (X.map (red p)) := by
    rw [map_X,isCoprime_comm,prime_X.coprime_iff_not_dvd,X_dvd_iff,coeff_map]
    exact mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ha0
  have hT : IsCoprime (H.map (red p)) ((C u).map (red p)) := by
    rw [map_C]
    have hne : red p u ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hu
    obtain ⟨V,hV⟩ := isUnit_iff_exists_inv'.mp (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hne))
    exact ⟨0,V,by rw [zero_mul,zero_add,hV]⟩
  rw [C_mul] at hf
  obtain ⟨R,S,hr,hrs,hH,hA,hB⟩ := power_decomposition he hf (ha.map (red p)) haX hT
  rw [map_X] at hB
  refine ⟨coprime_mod he hf (ha.map (red p)).ne_zero haX hT,R,S,hr,hrs,hH,hA,hB,?_⟩
  rw [← ha.natDegree_map (red p),hA,natDegree_pow]

/-- The sign-normalized case in the trinomial application. -/
theorem monic_factor_of_prime_shift (he : 2 ≤ e)
    (hf : X * H^e - C (p:ℤ) = A*B) (ha : A.Monic)
    (ha0 : A.coeff 0 = 1 ∨ A.coeff 0 = -1) :
    IsCoprime (A.map (red p)) (B.map (red p)) ∧ e ∣ A.natDegree ∧
    ∃ R : (ZMod p)[X], R.Monic ∧ R ∣ H.map (red p) ∧ A.map (red p) = R^e := by
  have hp : ¬(p:ℤ) ∣ 1 := by
    intro hd
    exact (Fact.out : p.Prime).not_dvd_one (Int.ofNat_dvd.mp hd)
  have h0 : ¬(p:ℤ) ∣ A.coeff 0 := by
    rcases ha0 with h|h <;> simpa [h] using hp
  obtain ⟨hab,R,S,hr,_,hH,hA,_,hd⟩ := factor_mod_prime he hp (by rwa [mul_one] : X * H^e - C ((p:ℤ)*1) = A*B) ha h0
  exact ⟨hab,⟨_,hd⟩,R,hr,⟨S,hH⟩,hA⟩

lemma map_reverse_pow (ha : A.Monic) {R : (ZMod p)[X]} (hA : A.map (red p) = R^e) :
    A.reverse.map (red p) = R.reverse^e := by
  have h : A.reverse.map (red p) = (A.map (red p)).reverse := by
    rw [reverse,reverse,ha.natDegree_map,reflect_map]
  rw [h,hA]
  clear hA
  induction e with
  | zero => rw [pow_zero,pow_zero]; simpa only [C_1] using reverse_C (1 : ZMod p)
  | succ n ih => rw [pow_succ,pow_succ,reverse_mul_of_domain,ih]

/-- The normalized reversal of A, times B, retains an e-th power modulo p.
The scalar A(0) itself comes from an e-th power in the residue field. -/
theorem flip_decomposition (he : 2 ≤ e) (hf : U * H^e - C (p:ℤ)*T = A*B)
    (ha : A.Monic) (hau : IsCoprime (A.map (red p)) (U.map (red p)))
    (hht : IsCoprime (H.map (red p)) (T.map (red p))) :
    ∃ R S : (ZMod p)[X], H.map (red p) = R*S ∧ IsCoprime R S ∧
      A.map (red p) = R^e ∧ A.reverse.map (red p) = R.reverse^e ∧
      B.map (red p) = U.map (red p)*S^e ∧
      (A.reverse*B).map (red p) = U.map (red p) * (R.reverse*S)^e ∧
      (C (A.coeff 0)*(A.reverse*B)).map (red p) =
        U.map (red p) * (C (R.coeff 0) * (R.reverse*S))^e := by
  obtain ⟨R,S,_,hrs,hH,hA,hB⟩ := power_decomposition he hf (ha.map (red p)) hau hht
  have hr := map_reverse_pow ha hA
  have hv : (A.reverse*B).map (red p) = U.map (red p) * (R.reverse*S)^e := by
    rw [Polynomial.map_mul,hr,hB,mul_pow]
    ring
  refine ⟨R,S,hH,hrs,hA,hr,hB,hv,?_⟩
  rw [Polynomial.map_mul,hv,map_C,← coeff_map,hA,coeff_zero_eq_eval_zero,eval_pow,
    ← coeff_zero_eq_eval_zero,C_pow,mul_pow]
  ring

/-- If p^a divides e, multiplying an e-th power by X^s confines the support
modulo p to the single residue class s modulo p^a. -/
lemma sparse_shift {a s i : ℕ} {Q : ℤ[X]} {W : (ZMod p)[X]} (hd : p^a ∣ e)
    (hQ : Q.map (red p) = X^s * W^e) (hi : ¬i ≡ s [MOD p^a]) :
    (p:ℤ) ∣ Q.coeff i := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  change red p (Q.coeff i) = 0
  rw [← coeff_map,hQ,coeff_X_pow_mul']
  split_ifs with hsi
  · have hne : ¬p^a ∣ i-s := by
      intro h
      have h' := Nat.ModEq.add_right s (Nat.modEq_zero_iff_dvd.mpr h)
      rw [Nat.sub_add_cancel hsi,zero_add] at h'
      exact hi h'
    obtain ⟨b,rfl⟩ := hd
    rw [mul_comm (p^a) b,pow_mul,← map_iterateFrobenius_expand p,coeff_map,
      coeff_expand (pow_pos (Fact.out : p.Prime).pos a),if_neg hne,map_zero]
  · rfl

/-- Simultaneous supports of both factors, a reversal, and both conventions
for the flipped product. The shift s is arbitrary. -/
theorem sparse_factors {a s : ℕ} {u : ℤ} (he : 2 ≤ e) (hd : p^a ∣ e)
    (hu : ¬(p:ℤ) ∣ u) (hf : X^s * H^e - C ((p:ℤ)*u) = A*B)
    (ha : A.Monic) (ha0 : ¬(p:ℤ) ∣ A.coeff 0) :
    (∀ i, ¬ p^a ∣ i → (p:ℤ) ∣ A.coeff i ∧ (p:ℤ) ∣ A.reverse.coeff i) ∧
    (∀ i, (¬i ≡ s [MOD p^a]) → (p:ℤ) ∣ B.coeff i ∧
      (p:ℤ) ∣ (A.reverse*B).coeff i ∧ (p:ℤ) ∣ (C (A.coeff 0)*(A.reverse*B)).coeff i) := by
  have haX : IsCoprime (A.map (red p)) ((X^s).map (red p)) := by
    rw [Polynomial.map_pow,map_X]
    apply IsCoprime.pow_right
    rw [isCoprime_comm,prime_X.coprime_iff_not_dvd,X_dvd_iff,coeff_map]
    exact mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ha0
  have hT : IsCoprime (H.map (red p)) ((C u).map (red p)) := by
    rw [map_C]
    have hne : red p u ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hu
    obtain ⟨V,hV⟩ := isUnit_iff_exists_inv'.mp (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hne))
    exact ⟨0,V,by rw [zero_mul,zero_add,hV]⟩
  rw [C_mul] at hf
  obtain ⟨R,S,_,_,hA,hr,hB,hv,hg⟩ := flip_decomposition he hf ha haX hT
  rw [Polynomial.map_pow,map_X] at hB hv hg
  constructor
  · intro i hi
    have hi0 := mt (Nat.modEq_zero_iff_dvd (a:=i) (n:=p^a)).mp hi
    exact ⟨sparse_shift (W:=R) hd (by rw [pow_zero,one_mul,hA]) hi0,
      sparse_shift (W:=R.reverse) hd (by rw [pow_zero,one_mul,hr]) hi0⟩
  · intro i hi
    exact ⟨sparse_shift hd hB hi,sparse_shift hd hv hi,sparse_shift hd hg hi⟩

#print axioms flip_decomposition
#print axioms sparse_factors
#print axioms joint_dvd
#print axioms coprime_mod
#print axioms power_decomposition
#print axioms factor_mod_prime
#print axioms monic_factor_of_prime_shift


end Trinomial.Lifting
