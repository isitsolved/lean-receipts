import LocalBlock8

/-! Residue-sensitive gaps in the initial form calculation. An admissible
layer now remembers the coefficient index modulo e*r. We project to the
bad coefficients only. Multiplication by the initial form commutes with
this projection, since all its indices are multiples of e*r. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace Trinomial.LocalBlock8

variable {p e h r i j u v d w x y : ℕ} {a b : ℤ} {A B : ℤ[X]}

def ResGood (e h r w i : ℕ) : Prop :=
  ∃ m n, w = h*m + e*n ∧ i ≡ m [MOD e*r]

lemma resgood_zero (hi : e*r ∣ i) : ResGood e h r 0 i :=
  ⟨0,0,by simp,Nat.modEq_zero_iff_dvd.mpr hi⟩

lemma ResGood.add (hx : ResGood e h r x i) (hy : ResGood e h r y j) :
    ResGood e h r (x+y) (i+j) := by
  obtain ⟨k,l,rfl,hk⟩ := hx
  obtain ⟨m,n,rfl,hm⟩ := hy
  exact ⟨k+m,l+n,by ring,hk.add hm⟩

lemma ResGood.raise {k l m n : ℕ} (he : 0 < e) (hg : ResGood e h r k i) (hkw : k ≤ w)
    (hk : x+k = n + e*l) (hw : x+w = n + e*m) : ResGood e h r w i := by
  have hle : l ≤ m := Nat.le_of_mul_le_mul_left (by omega) he
  have heq : w = k + e*(m-l) := by rw [Nat.mul_sub]; omega
  obtain ⟨a,b,hab,hi⟩ := hg
  exact ⟨a,b+(m-l),by rw [heq,hab]; ring,hi⟩

lemma resgood_congr (hij : i ≡ j [MOD e*r]) :
    ResGood e h r w i ↔ ResGood e h r w j := by
  constructor
  · rintro ⟨a,b,he,hi⟩
    exact ⟨a,b,he,hij.symm.trans hi⟩
  · rintro ⟨a,b,he,hj⟩
    exact ⟨a,b,he,hij.trans hj⟩

def badLayer (e h r w : ℕ) (P : (ZMod p)[X]) : (ZMod p)[X] :=
  P.sum (fun i a => monomial i (if ResGood e h r w i then 0 else a))

lemma coeff_badLayer {P : (ZMod p)[X]} : (badLayer e h r w P).coeff i =
    if ResGood e h r w i then 0 else P.coeff i := by
  rw [badLayer, Polynomial.coeff_sum, Polynomial.sum_def]
  simp only [coeff_monomial]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · intro hi
    simp only [mem_support_iff, not_not] at hi
    simp [hi]

lemma badLayer_mul {P Q : (ZMod p)[X]}
    (hp : ∀ i, P.coeff i ≠ 0 → e*r ∣ i) :
    badLayer e h r w (P*Q) = P*badLayer e h r w Q := by
  ext n
  rw [coeff_badLayer,coeff_mul,coeff_mul]
  have hterm (i j : ℕ) (hij : i+j=n) :
      P.coeff i * (badLayer e h r w Q).coeff j =
      if ResGood e h r w n then 0 else P.coeff i * Q.coeff j := by
    by_cases hi : P.coeff i = 0
    · simp [hi]
    have hm : n ≡ j [MOD e*r] := by
      rw [← hij]
      simpa using (Nat.modEq_zero_iff_dvd.mpr (hp i hi)).add_right j
    simp only [coeff_badLayer,resgood_congr hm]
    split <;> simp
  calc
    _ = ∑ ij ∈ antidiagonal n, if ResGood e h r w n then 0
        else P.coeff ij.1 * Q.coeff ij.2 := by
      split <;> simp
    _ = _ := by
      apply Finset.sum_congr rfl
      rintro ⟨i,j⟩ hij
      exact (hterm i j (Finset.HasAntidiagonal.mem_antidiagonal.mp hij)).symm

lemma badLayer_zero_iff {P : (ZMod p)[X]} :
    badLayer e h r w P = 0 ↔ ∀ i, ¬ ResGood e h r w i → P.coeff i = 0 := by
  constructor
  · intro hz i hi
    have he := congrArg (fun Q : (ZMod p)[X] => Q.coeff i) hz
    simpa only [coeff_badLayer,if_neg hi,coeff_zero] using he
  · intro h
    ext i
    rw [coeff_badLayer,coeff_zero]
    split
    · rfl
    · exact h _ ‹_›
/-- We have checked all layers strictly before w. -/
def ResChecked (p e h r x w i : ℕ) (a : ℤ) : Prop :=
  a ≠ 0 → ∃ k, wt p e h i a = x+k ∧ (k < w → ResGood e h r k i)

variable [hp : Fact p.Prime]

lemma ResChecked.mul (hx : ResChecked p e h r x w i a) (hy : ResChecked p e h r y w j b) :
    ResChecked p e h r (x+y) w (i+j) (a*b) := by
  intro hab
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hab
  obtain ⟨k,hk,hg⟩ := hx ha
  obtain ⟨l,hl,hf⟩ := hy hb
  refine ⟨k+l, ?_, fun hlt => (hg (by omega)).add (hf (by omega))⟩
  rw [wt_mul ha hb, hk, hl]
  omega

lemma part_sum_resgap {ι : Type*} {S : Finset ι} {f : ι → ℤ}
    (he : 0 < e) (hw : ¬ ResGood e h r w i)
    (hck : ∀ t ∈ S, ResChecked p e h r x w i (f t)) :
    part p e h (x+w) i (∑ t ∈ S, f t) = ∑ t ∈ S, part p e h (x+w) i (f t) := by
  by_cases hex : ∃ r, x+w = h*i + e*r
  · obtain ⟨r,hr⟩ := hex
    apply part_sum he
    intro t ht hne
    obtain ⟨k,hk,hg⟩ := hck t ht hne
    rw [hk]
    by_contra! hlt
    exact hw ((hg (by omega)).raise he (by omega) hk.symm hr)
  · have hz : ∀ a, part p e h (x+w) i a = 0 := by
      intro a
      by_contra hn
      exact hex ⟨_, (part_ne_iff.mp hn).2.symm⟩
    simp [hz]

lemma part_mul_resgap (hpos : w ≠ 0) (hw : ¬ ResGood e h r w (i+j))
    (hx : ResChecked p e h r x w i a) (hy : ResChecked p e h r y w j b) :
    part p e h (x+y+w) (i+j) (a*b) =
      part p e h x i a * part p e h (y+w) j b +
      part p e h (x+w) i a * part p e h y j b := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  obtain ⟨k,hk,hg⟩ := hx ha
  obtain ⟨l,hl,hf⟩ := hy hb
  have hor : k+l = w → k=0 ∨ l=0 := by
    intro heq
    by_contra! hn
    apply hw
    rw [← heq]
    exact (hg (by omega)).add (hf (by omega))
  unfold part
  rw [wt_mul ha hb, digit_mul ha hb, hk, hl]
  split_ifs <;> (try simp) <;> omega

lemma form_mul_resgap (he : 0 < e) (hpos : w ≠ 0)
    (hx : ∀ i, ResChecked p e h r x w i (A.coeff i))
    (hy : ∀ j, ResChecked p e h r y w j (B.coeff j)) :
    badLayer e h r w (form p e h (x+y+w) (A*B)) =
      badLayer e h r w (form p e h x A * form p e h (y+w) B +
      form p e h (x+w) A * form p e h y B) := by
  ext n
  rw [coeff_badLayer,coeff_badLayer]
  split
  · rfl
  rename_i hw
  rw [coeff_form, coeff_mul, coeff_add, coeff_mul, coeff_mul,
    ← Finset.sum_add_distrib, part_sum_resgap he hw]
  · apply Finset.sum_congr rfl
    rintro ⟨i,j⟩ hij
    have hij' : i+j=n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [← hij']
    simp only [coeff_form]
    exact part_mul_resgap hpos (by rwa [hij']) (hx i) (hy j)
  · rintro ⟨i,j⟩ hij
    have hij' : i+j=n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [← hij']
    exact (hx i).mul (hy j)

#print axioms form_mul_resgap
end Trinomial.LocalBlock8

