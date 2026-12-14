import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Initial forms for the slope `h/e`

We retain exactly one leading base-p digit at a prescribed weighted degree.
The construction works coefficientwise over the integers, including when p
divides the denominator e of the slope.
-/
noncomputable section
open Polynomial Finset
namespace Trinomial.LocalBlock8

variable {p e h i j u v d w x y : ℕ} {a b : ℤ} {A B : ℤ[X]}

def wt (p e h i : ℕ) (a : ℤ) : ℕ :=
  h*i + e*padicValInt p a

def digit (p : ℕ) (a : ℤ) : ZMod p :=
  ((a/(p:ℤ)^padicValInt p a : ℤ) : ZMod p)

def part (p e h w i : ℕ) (a : ℤ) : ZMod p :=
  if wt p e h i a = w then digit p a else 0

def form (p e h w : ℕ) (A : ℤ[X]) : (ZMod p)[X] :=
  A.sum (fun i a => monomial i (part p e h w i a))

@[simp] lemma part_zero : part p e h w i 0 = 0 := by
  simp [part, digit]

lemma coeff_form : (form p e h w A).coeff i = part p e h w i (A.coeff i) := by
  rw [form, Polynomial.coeff_sum, Polynomial.sum_def]
  simp only [coeff_monomial]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · intro hi
    simp only [mem_support_iff, not_not] at hi
    simp [hi]

variable [hp : Fact p.Prime]

lemma ppow_ne (r : ℕ) : (p:ℤ)^r ≠ 0 :=
  pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)

lemma digit_ne (ha : a ≠ 0) : digit p a ≠ 0 := by
  intro hz
  let r := padicValInt p a
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  have hpow : (p:ℤ)^(r+1) ∣ a := by
    rw [pow_succ]
    have ht := mul_dvd_mul (dvd_refl ((p:ℤ)^r)) hd
    rwa [Int.mul_ediv_cancel' (padicValInt_dvd a)] at ht
  have := ((padicValInt_dvd_iff _ _).mp hpow).resolve_left ha
  exact Nat.not_succ_le_self _ this

lemma part_ne_iff : part p e h w i a ≠ 0 ↔ a ≠ 0 ∧ wt p e h i a = w := by
  by_cases ha : a = 0
  · simp [ha]
  simp [part, ha, digit_ne (p := p) ha]

lemma digit_mul (ha : a ≠ 0) (hb : b ≠ 0) : digit p (a*b) = digit p a * digit p b := by
  unfold digit
  rw [padicValInt.mul ha hb, ← Int.cast_mul]
  congr 1
  apply Int.ediv_eq_of_eq_mul_right (ppow_ne _)
  rw [pow_add, mul_mul_mul_comm, Int.mul_ediv_cancel' (padicValInt_dvd a),
    Int.mul_ediv_cancel' (padicValInt_dvd b)]

lemma wt_mul (ha : a ≠ 0) (hb : b ≠ 0) :
    wt p e h (i+j) (a*b) = wt p e h i a + wt p e h j b := by
  unfold wt
  rw [padicValInt.mul ha hb]
  ring

lemma part_pow_mul {r : ℕ} (he : 0 < e) (hw : w ≤ h*i + e*r) (a : ℤ) :
    part p e h w i ((p:ℤ)^r*a) = if h*i + e*r = w then (a : ZMod p) else 0 := by
  by_cases ha : a = 0
  · simp [ha]
  have hv : padicValInt p ((p:ℤ)^r) = r := by
    change padicValNat p ((p:ℤ)^r).natAbs = r
    simp
  unfold part wt digit
  rw [padicValInt.mul (ppow_ne r) ha, hv]
  by_cases hval : padicValInt p a = 0
  · simp [hval, Int.mul_ediv_cancel_left a (ppow_ne (p := p) r)]
  have hzero : (a:ZMod p) = 0 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    simpa using (padicValInt_dvd_iff (p := p) 1 a).mpr (Or.inr (by omega))
  have hlt : h*i + e*r < h*i + e*(r + padicValInt p a) :=
    Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (by omega) he) _
  simp [hzero, (lt_of_le_of_lt hw hlt).ne']

lemma part_sum {ι : Type*} {S : Finset ι} {f : ι → ℤ} (he : 0 < e)
    (hw : ∀ t ∈ S, f t ≠ 0 → w ≤ wt p e h i (f t)) :
    part p e h w i (∑ t ∈ S, f t) = ∑ t ∈ S, part p e h w i (f t) := by
  have hex : ∃ r, w ≤ h*i + e*r :=
    ⟨w, by have := Nat.mul_le_mul_right w he; omega⟩
  let r := Nat.find hex
  let g (t : ι) := f t / (p:ℤ)^r
  have hg : ∀ t ∈ S, f t = (p:ℤ)^r * g t := by
    intro t ht
    symm
    apply Int.mul_ediv_cancel'
    apply (padicValInt_dvd_iff _ _).mpr
    by_cases hz : f t = 0
    · exact Or.inl hz
    exact Or.inr (Nat.find_min' hex (hw t ht hz))
  calc
    _ = part p e h w i ((p:ℤ)^r * ∑ t ∈ S, g t) := by
      rw [Finset.mul_sum, Finset.sum_congr rfl hg]
    _ = ∑ t ∈ S, part p e h w i ((p:ℤ)^r * g t) := by
      have hr : w ≤ h*i + e*r := Nat.find_spec hex
      simp only [part_pow_mul he hr, Int.cast_sum]
      split <;> simp_all only [Finset.sum_const_zero]
    _ = _ := by
      apply Finset.sum_congr rfl
      exact fun t ht => congrArg _ (hg t ht).symm

/-- A lower bound at all indices in the support. -/
def Lower (p e h w : ℕ) (A : ℤ[X]) : Prop :=
  ∀ i, A.coeff i ≠ 0 → w ≤ wt p e h i (A.coeff i)

lemma exists_min_form (e h : ℕ) (hA : A ≠ 0) :
    ∃ w, Lower p e h w A ∧ form p e h w A ≠ 0 := by
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image A.support
    (fun i => wt p e h i (A.coeff i)) (support_nonempty.mpr hA)
  refine ⟨_, fun j hj => hmin j (mem_support_iff.mpr hj), ?_⟩
  intro hz
  have hne := (part_ne_iff (p := p) (e := e) (h := h) (i := i)).mpr
    ⟨mem_support_iff.mp hi, rfl⟩
  exact hne (by rw [← coeff_form, hz, coeff_zero])

lemma part_mul (hx : a ≠ 0 → x ≤ wt p e h i a) (hy : b ≠ 0 → y ≤ wt p e h j b) :
    part p e h (x+y) (i+j) (a*b) = part p e h x i a * part p e h y j b := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  specialize hx ha
  specialize hy hb
  unfold part
  rw [wt_mul ha hb, digit_mul ha hb]
  split_ifs <;> simp <;> omega

lemma form_mul (he : 0 < e) (hx : Lower p e h x A) (hy : Lower p e h y B) :
    form p e h (x+y) (A*B) = form p e h x A * form p e h y B := by
  ext n
  rw [coeff_form, coeff_mul, coeff_mul, part_sum he]
  · apply Finset.sum_congr rfl
    rintro ⟨i,j⟩ hij
    have hij' : i+j=n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [← hij', coeff_form, coeff_form]
    exact part_mul (hx i) (hy j)
  · rintro ⟨i,j⟩ hij hn
    have hij' : i+j=n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hn
    rw [← hij', wt_mul ha hb]
    exact Nat.add_le_add (hx i ha) (hy j hb)

lemma coeff_nonzero_of_form_ne (hA : form p e h x A ≠ 0) :
    ∃ i, A.coeff i ≠ 0 ∧ wt p e h i (A.coeff i) = x := by
  by_contra! h
  apply hA
  ext i
  rw [coeff_form, coeff_zero]
  by_contra hn
  exact (h i (part_ne_iff.mp hn).1) (part_ne_iff.mp hn).2

lemma min_unique (he : 0 < e) (hx : x = wt p e h 0 (A.coeff 0))
    (hy : y = wt p e h 0 (B.coeff 0))
    (ha : A.coeff 0 ≠ 0) (hb : B.coeff 0 ≠ 0)
    (hab : Lower p e h (x+y) (A*B)) : Lower p e h x A ∧ Lower p e h y B := by
  obtain ⟨r, hr, hr'⟩ := exists_min_form (p := p) e h (A := A) (by
    rintro rfl
    exact ha (coeff_zero _))
  obtain ⟨s, hs, hs'⟩ := exists_min_form (p := p) e h (A := B) (by
    rintro rfl
    exact hb (coeff_zero _))
  have hn : form p e h (r+s) (A*B) ≠ 0 := by
    rw [form_mul he hr hs]
    exact mul_ne_zero hr' hs'
  obtain ⟨i, hi, hw⟩ := coeff_nonzero_of_form_ne hn
  have := hab i hi
  have hr0 := hr 0 ha
  have hs0 := hs 0 hb
  rw [show x = r by omega, show y = s by omega]
  exact ⟨hr, hs⟩

end Trinomial.LocalBlock8

