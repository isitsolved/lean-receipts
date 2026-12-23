import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Polynomial
namespace Letac
set_option maxHeartbeats 1500000
abbrev ZP := Polynomial ℤ
def Bit (z : ℤ) := z = 0 ∨ z = 1
def Mask (p : ZP) := ∀ n : ℕ, Bit (p.coeff n)

theorem shiftMask {p : ZP} (hp : Mask p) (k : ℕ) : Mask (p * X^k) := by
  intro n
  rw [coeff_mul_X_pow']
  split
  · apply hp
  · exact Or.inl rfl

theorem initialProduct (p q : ZP) (n : ℕ) (h : ∀ i < n, p.coeff i = 0) :
    (p*q).coeff n = p.coeff n * q.coeff 0 := by
  rw [coeff_mul, Finset.sum_eq_single (n,0)]
  · rintro ⟨i,j⟩ hij hn
    simp only [Finset.mem_antidiagonal] at hij
    change i + j = n at hij
    have e : i < n := by
      by_contra! hle
      exact hn (Prod.ext (by change i = n; omega) (by change j = 0; omega))
    exact mul_eq_zero_of_left (h i e) _
  · simp

theorem transfer (d t k w : ZP) (ht : t.coeff 0 = 1)
    (eq : d*t = k*w) (n : ℕ) (h : ∀ i < n, k.coeff i = 0) :
    d.coeff n = k.coeff n * w.coeff 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have prev : ∀ i < n, d.coeff i = 0 := by
      intro i hi
      rw [ih i hi (fun j hj => h j (by omega)), h i hi, zero_mul]
    have z := congrArg (fun u : ZP => u.coeff n) eq
    change (d*t).coeff n = (k*w).coeff n at z
    rwa [initialProduct d t n prev, initialProduct k w n h, ht, mul_one] at z

noncomputable section

def V (T : ZP) (f : ℕ) (q : ℤ) := T + C q * (T * X^(2*f))
def outer (T : ZP) (f : ℕ) (q b : ℤ) :=
  T + C (2*q+b) * (T * X^(2*f)) + C (q^2) * (T * X^(4*f))
def inner (T : ZP) (f : ℕ) (q e r : ℤ) :=
  T + C (3*q+e) * (T * X^(2*f)) + C r * (T * X^(3*f)) +
  C (3*q^2+e*q) * (T * X^(4*f)) + C (q^3) * (T * X^(6*f))

structure Grid (T M L J : ZP) (f : ℕ) (b e r : ℤ) : Prop where
  pos : 0 < f
  t0 : T.coeff 0 = 1
  m0 : M.coeff 0 = 1
  t : Mask T
  m : Mask M
  j : Mask J
  sep : Mask (L + T * X^(2*f))
  low : ∀ n, 0 ≤ L.coeff n
  tf : T.coeff f = 0
  l2 : L.coeff (2*f) = 0
  j2 : J.coeff (2*f) = 0
  j3 : J.coeff (3*f) = 0
  sq : L*T = M^2 + C b * (T^2 * X^(2*f))
  cb : J*T^2 = M^3 + C e * (M*T^2*X^(2*f)) + C r * (T^3 * X^(3*f))

variable {T M L J : ZP} {f : ℕ} {b e r : ℤ}

theorem response (H : Grid T M L J f b e r) (q : ℤ) (n : ℕ)
    (p : ∀ i < n, M.coeff i = (V T f q).coeff i) :
    L.coeff n = (outer T f q b).coeff n + 2*(M.coeff n - (V T f q).coeff n) ∧
    J.coeff n = (inner T f q e r).coeff n + 3*(M.coeff n - (V T f q).coeff n) := by
  have hf := H.pos
  have v0 : (V T f q).coeff 0 = 1 := by
    simp [V,H.t0, hf.ne']
  have z : ∀ i < n, (M - V T f q).coeff i = 0 := by
    intro i hi
    rw [coeff_sub, p i hi, sub_self]
  have s : (L-outer T f q b)*T = (M-V T f q)*(M+V T f q) := by
    rw [sub_mul, H.sq]
    simp only [V, outer, show 4*f = 2*f+2*f by omega, pow_add, map_add, map_mul, map_pow, map_ofNat]
    ring
  have c : (J-inner T f q e r)*T^2 =
      (M-V T f q)*(M^2 + M*V T f q + (V T f q)^2 + C e * (T^2*X^(2*f))) := by
    rw [sub_mul, H.cb]
    simp only [V, inner, show 6*f = 4*f+2*f by omega, show 4*f = 2*f+2*f by omega,
      pow_add, map_add, map_mul, map_pow, map_ofNat]
    ring
  have hs := transfer _ _ _ _ H.t0 s n z
  have hc := transfer _ _ _ _ (by simp [pow_two, H.t0]) c n z
  simp only [coeff_sub,coeff_add,H.m0,v0] at hs
  rw [coeff_sub, coeff_sub, coeff_add, coeff_add, coeff_add, coeff_C_mul,
      coeff_mul_X_pow', if_neg (by omega)] at hc
  simp [pow_two, H.m0, v0] at hc
  constructor <;> linarith

theorem commonStart (H : Grid T M L J f b e r) :
    ∀ n < 2*f, M.coeff n = (V T f 0).coeff n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have l := (response H 0 n (fun i hi => ih i hi (by omega))).1
    have lo := H.low n
    have u := H.sep n
    have t := H.t n
    simp only [V, outer, coeff_add, coeff_C_mul, coeff_mul_X_pow', if_neg hn.not_ge, if_neg (show ¬4*f ≤ n by omega), Bit] at l u t ⊢
    omega

theorem parameters (H : Grid T M L J f b e r) :
    b = T.coeff (2*f) - 2*M.coeff (2*f) ∧
    e = 2*T.coeff (2*f) - 3*M.coeff (2*f) := by
  have hf := H.pos
  have z := response H 0 (2*f) (commonStart H)
  simp only [V, outer, inner, coeff_add, coeff_C_mul, if_neg (show ¬ 3*f ≤ 2*f by omega), if_neg (show ¬ 4*f ≤ 2*f by omega), if_neg (show ¬ 6*f ≤ 2*f by omega), if_pos (le_refl (2*f)), Nat.sub_self, coeff_mul_X_pow', H.l2, H.j2, H.t0] at z
  omega

theorem noPositive (H : Grid T M L J f b e r) (q : ℤ)
    (bq : 2*q+b = -T.coeff (2*f)) (n : ℕ)
    (p : ∀ i < n, M.coeff i = (V T f q).coeff i) :
    M.coeff n ≤ (V T f q).coeff n := by
  have hl := (response H q n p).1
  have u := H.sep n
  have t := H.t n
  have m := H.t (2*f)
  have s := shiftMask H.t (2*f) n
  have d := shiftMask H.t (4*f) n
  simp only [outer,bq,coeff_add,coeff_C_mul,Bit] at hl u t m s d
  have : 0 ≤ q^2 * (T * X^(4*f)).coeff n := mul_nonneg (sq_nonneg _) (by omega)
  rcases m with h|h <;> rw [h] at hl <;> omega

theorem firstBlocks (H : Grid T M L J f b e r) (q : ℤ)
    (bq : 2*q+b = -T.coeff (2*f)) :
    ∀ n < 4*f, M.coeff n = (V T f q).coeff n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have p : ∀ i < n, M.coeff i = (V T f q).coeff i :=
      fun i hi => ih i hi (by omega)
    have h := noPositive H q bq n p
    have l := (response H q n p).1
    have u := H.low n
    have t := H.t n
    have m := H.t (2*f)
    have s := shiftMask H.t (2*f) n
    have d : (T * X^(4*f)).coeff n = 0 := by rw [coeff_mul_X_pow', if_neg hn.not_ge]
    simp only [outer, bq, coeff_add, coeff_C_mul, d, Bit] at l t m s
    rcases m with h|h <;> rw [h] at l <;> omega

theorem lastParameter (H : Grid T M L J f b e r) (q : ℤ)
    (bq : 2*q+b = -T.coeff (2*f)) : r = -T.coeff (3*f) := by
  have hf := H.pos
  have p := firstBlocks H q bq
  have z := (response H q (3*f) (fun i hi => p i (by omega))).2
  rw [p (3*f) (by omega)] at z
  simp only [inner, coeff_add, coeff_C_mul, H.j3, H.t0, coeff_mul_X_pow', if_pos (show 2*f ≤ 3*f by omega),
    show 3*f-2*f = f by omega, H.tf, if_neg (show ¬4*f ≤ 3*f by omega), if_neg (show ¬6*f ≤ 3*f by omega), if_pos (le_refl (3*f)), Nat.sub_self] at z
  omega

theorem upperInner (H : Grid T M L J f b e r) (q : ℤ)
    (hq : q = M.coeff (2*f) - T.coeff (2*f)) (n : ℕ) :
    (inner T f q e r).coeff n ≤ 2 := by
  obtain ⟨hb,he⟩ := parameters H
  have hr := lastParameter H q (by omega)
  have nn := H.t n
  have t := H.t (2*f)
  have m := H.m (2*f)
  have r3 : r ≤ 0 := by
    have := H.t (3*f)
    unfold Bit at *
    omega
  have u := shiftMask H.t (2*f) n
  have v := shiftMask H.t (3*f) n
  have w := shiftMask H.t (4*f) n
  have z := shiftMask H.t (6*f) n
  simp only [inner, coeff_add, coeff_C_mul]
  unfold Bit at *
  have rv := mul_nonpos_of_nonpos_of_nonneg r3 (show 0 ≤ (T * X^(3*f)).coeff n by omega)
  rw [hq, he]
  rcases t with ht|ht <;> rcases m with hm|hm <;> rw [ht,hm] <;> norm_num <;> omega

theorem rigidity (H : Grid T M L J f b e r) :
    M = V T f (M.coeff (2*f) - T.coeff (2*f)) := by
  let q := M.coeff (2*f) - T.coeff (2*f)
  have bq : 2*q+b = -T.coeff (2*f) := by
    have := (parameters H).1
    unfold q
    omega
  ext n
  change M.coeff n = (V T f q).coeff n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have le := noPositive H q bq n ih
    have hj := (response H q n ih).2
    have hu := upperInner H q rfl n
    have lj := H.j n
    unfold Bit at lj
    omega

theorem collapse (H : Grid T M L J f b e r)
    (longer : T.natDegree + f + f < M.natDegree) : False := by
  have he := rigidity H
  let q := M.coeff (2*f) - T.coeff (2*f)
  have h : M.natDegree ≤ T.natDegree + 2*f := by
    calc
      _ = (V T f q).natDegree := congrArg natDegree he
      _ ≤ _ := by
        unfold V
        apply natDegree_add_le_of_degree_le
        · omega
        · exact le_trans (natDegree_C_mul_le _ _) (by exact le_trans natDegree_mul_le (by have a := natDegree_X_pow_le (R := ℤ) (2*f); omega))
  omega

-- The first comparison of binary coefficients.
theorem digit (x y z : ℤ) (a : Bit x) (b : Bit y) (c : Bit z)
    (h : x + z = 2*y) : x = y ∧ y = z := by
  unfold Bit at *
  omega

theorem flipStep (S D E J J' : ZP) (f : ℕ) (u : ℤ)
    (s0 : S.coeff 0 = 1) (d0 : D.coeff 0 = 1) (e0 : E.coeff 0 = 1)
    (orig : ∀ i ≤ f, J.coeff i = (S*D^3).coeff i + if i = f then u else 0)
    (rev : ∀ i ≤ f, J'.coeff i = (S*E^3).coeff i)
    (hj : Mask J) (hk : Mask J') (jf : J.coeff f = 0) (kf : J'.coeff f = 0) :
    3 * (E.coeff f - D.coeff f) = u := by
  have cmp (i : ℕ) (h : ∀ j < i, E.coeff j = D.coeff j) :
      (S*E^3).coeff i - (S*D^3).coeff i = 3*(E.coeff i-D.coeff i) := by
    have eq : S*E^3-S*D^3 = (E-D)*(S*(E*E+E*D+D*D)) := by ring
    have z := congrArg (fun p : ZP => p.coeff i) eq
    change (S*E^3-S*D^3).coeff i = ((E-D)*(S*(E*E+E*D+D*D))).coeff i at z
    rw [initialProduct _ _ i (by intro j hj; rw [coeff_sub, h j hj, sub_self])] at z
    simp only [coeff_sub,mul_coeff_zero,coeff_add,s0,d0,e0] at z
    linarith
  have pre : ∀ i < f, E.coeff i = D.coeff i := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      have z := cmp i (fun j hj => ih j hj (by omega))
      have a := orig i hi.le
      rw [if_neg hi.ne] at a
      have b := rev i hi.le
      have c := hj i
      have d := hk i
      unfold Bit at *
      omega
  have a := orig f le_rfl
  rw [if_pos rfl] at a
  have b := rev f le_rfl
  have c := cmp f pre
  omega

theorem alphaZero (a c t v : ℤ) (ht : Bit t) (ha : a = t)
    (hc : c = 2*t) (hv : 3*v = c) : a = 0 ∧ c = 0 ∧ t = 0 := by
  unfold Bit at ht
  omega

theorem obstruction (T M L J J' S D E : ZP) (f : ℕ) (a b c e r : ℤ)
    (hf : 0 < f) (ht : Mask T) (hm : Mask M) (hl : Mask L) (hj : Mask J)
    (hk : Mask J') (sep : Mask (L + T * X^(2*f)))
    (t0 : T.coeff 0 = 1) (m0 : M.coeff 0 = 1)
    (mf : M.coeff f = 0) (lf : L.coeff f = 0) (jf : J.coeff f = 0) (kf : J'.coeff f = 0)
    (l2 : L.coeff (2*f) = 0) (j2 : J.coeff (2*f) = 0) (j3 : J.coeff (3*f) = 0)
    (s0 : S.coeff 0 = 1) (d0 : D.coeff 0 = 1) (e0 : E.coeff 0 = 1)
    (orig : ∀ i ≤ f, J.coeff i = (S*D^3).coeff i + if i = f then c else 0)
    (rev : ∀ i ≤ f, J'.coeff i = (S*E^3).coeff i)
    (sq : L*T = M^2 + C a * (M*T*X^f) + C b * (T^2 * X^(2*f)))
    (cb : J*T^2 = M^3 + C c * (M^2*T*X^f) + C e * (M*T^2*X^(2*f)) + C r * (T^3 * X^(3*f)))
    (longer : T.natDegree + f + f < M.natDegree) : False := by
  have s : (L-T-C a*(M*X^f)-C b*(T*X^(2*f)))*T = (M-T)*(M+T) := by
    simp only [sub_mul, sq]
    ring
  have step (i : ℕ) (hi : i ≤ f) (p : ∀ j < i, M.coeff j = T.coeff j) :
      L.coeff i - T.coeff i - a * (M * X^f).coeff i = 2*(M.coeff i - T.coeff i) := by
    have z := transfer _ _ _ _ t0 s i (by intro j hj; rw [coeff_sub,p j hj,sub_self])
    have hv : (T*X^(2*f)).coeff i = 0 := by rw [coeff_mul_X_pow', if_neg (by omega)]
    simp only [coeff_sub,coeff_add,coeff_C_mul,hv,m0,t0] at z
    linarith
  have pre : ∀ i < f, M.coeff i = T.coeff i := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      have z := step i hi.le (fun j hj => ih j hj (by omega))
      rw [coeff_mul_X_pow', if_neg hi.not_ge,mul_zero] at z
      exact (digit _ _ _ (hl i) (hm i) (ht i) (by linarith)).2
  have st := step f le_rfl pre
  rw [coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self, m0,mf,lf] at st
  have cu : (J-T-C c*(T*X^f)-C e*(M*X^(2*f))-C r*(T*X^(3*f)))*T^2 =
      (M-T)*(M^2+M*T+T^2+C c*((M+T)*T*X^f)) := by
    simp only [sub_mul,cb]
    ring
  have z := transfer _ _ _ _ (by simp [pow_two,t0]) cu f (by intro i hi; rw [coeff_sub,pre i hi,sub_self])
  simp only [coeff_sub,coeff_add,coeff_C_mul,coeff_mul_X_pow',if_pos (le_refl f),
    if_neg (show ¬2*f ≤ f by omega), if_neg (show ¬3*f ≤ f by omega), coeff_X_pow, if_neg hf.ne,
    Nat.sub_self, t0, mf, jf, pow_two,mul_coeff_zero,m0] at z
  have flip := flipStep S D E J J' f c s0 d0 e0 orig rev hj hk jf kf
  obtain ⟨ha,hc,tf⟩ := alphaZero a c _ _ (ht f) (by linarith only [st]) (by linarith only [z]) flip
  simp only [ha,hc,map_zero,zero_mul,add_zero] at sq cb
  exact collapse (b := b) (e := e) (r := r)
    ⟨hf,t0,m0,ht,hm,hj,sep,fun i => by have h := hl i; unfold Bit at h; omega,
     tf,l2,j2,j3,sq,cb⟩ longer


-- Induction on the residue under consideration after removing the unit terms.
-- The two mask responses have distinct positive leading multipliers.
def DigitQ (x : ℚ) := x = 0 ∨ x = 1

theorem residue (d A B : ℕ → ℚ) (p q : ℚ) (N : ℕ)
    (hp : 0 < p) (hq : p < q)
    (step : ∀ i < N, (∀ j < i, d j = 0) →
      A i = p*d i ∧ B i = q*d i)
    (ha : ∀ i < N, DigitQ (A i)) (hb : ∀ i < N, DigitQ (B i)) :
    ∀ i < N, d i = 0 ∧ A i = 0 ∧ B i = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro h
    obtain ⟨e,g⟩ := step i h (fun j hj => (ih j hj (by omega)).1)
    have z : d i = 0 := by
      rcases ha i h with a|a
      · exact (mul_eq_zero.mp (e.symm.trans a)).resolve_left hp.ne'
      · have hd : 0 < d i := by
          by_contra! hle
          have := mul_nonpos_of_nonneg_of_nonpos hp.le hle
          linarith
        have := mul_lt_mul_of_pos_right hq hd
        rcases hb i h with b|b <;> linarith
    simp [e,g,z]

theorem cuspCoefficient (a b s t : ℤ)
    (hb : Bit b) (ht : -1 ≤ t ∧ t ≤ 2)
    (eq : 3*(a-s) = 2*(b-t)) : b = t ∧ a = s := by
  unfold Bit at *
  omega

theorem cuspBound (a b c u v w : ℤ)
    (ha : Bit a) (hb : Bit b) (hc : Bit c) (hu : Bit u) (hv : Bit v) (hw : Bit w)
    (hac : a+c ≤ 1) :
    -1 ≤ c + (v-u)*b + (w-u*(v-u))*a ∧ c + (v-u)*b + (w-u*(v-u))*a ≤ 2 := by
  rcases hu with h|h <;> rcases hv with g|g <;> rcases hw with k|k <;>
    rw [h,g,k] <;> norm_num <;> unfold Bit at ha hb hc <;> omega

end
end Letac
#print axioms Letac.transfer
#print axioms Letac.response
#print axioms Letac.commonStart
#print axioms Letac.parameters
#print axioms Letac.noPositive
#print axioms Letac.firstBlocks
#print axioms Letac.lastParameter
#print axioms Letac.upperInner
#print axioms Letac.rigidity
#print axioms Letac.collapse
#print axioms Letac.flipStep
#print axioms Letac.alphaZero
#print axioms Letac.obstruction
#print axioms Letac.residue
#print axioms Letac.cuspCoefficient
#print axioms Letac.cuspBound
