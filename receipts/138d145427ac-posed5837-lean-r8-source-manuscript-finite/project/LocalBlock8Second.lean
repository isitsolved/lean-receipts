import LocalBlock8
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-! A second Newton polygon at a prime factor of the residue polynomial.
The argument only uses coefficients through order h. -/
noncomputable section
open Polynomial Finset
namespace Trinomial.LocalBlock8
section
variable {R : Type*} [CommRing R] [IsDomain R] [WfDvdMonoid R]
variable {q : R} {h M i j : ℕ} {A B : ℕ → R}

def height (q : R) (h M i : ℕ) (a : R) : ℕ := h*multiplicity q a + M*i

/-- Choose the leftmost point of the supporting line. -/
def First (q : R) (h M : ℕ) (A : ℕ → R) (i : ℕ) : Prop :=
  i ≤ h ∧ A i ≠ 0 ∧ ∀ k, k ≤ h → A k ≠ 0 →
    height q h M i (A i) ≤ height q h M k (A k) ∧
    (height q h M i (A i) = height q h M k (A k) → i ≤ k)

omit [IsDomain R] [WfDvdMonoid R] in
lemma exists_first (q : R) (h M : ℕ) (ha : A 0 ≠ 0) :
    ∃ i, First q h M A i := by
  classical
  let S := (range (h+1)).filter fun i => A i ≠ 0
  have hs : S.Nonempty := ⟨0, by simp [S,ha]⟩
  obtain ⟨k,hk,hmin⟩ := Finset.exists_min_image S (fun i => height q h M i (A i)) hs
  let T := S.filter (fun i => height q h M i (A i) = height q h M k (A k))
  have ht : T.Nonempty := ⟨k, mem_filter.mpr ⟨hk,rfl⟩⟩
  obtain ⟨i,hi,hfirst⟩ := Finset.exists_min_image T id ht
  obtain ⟨hiS,heq⟩ := mem_filter.mp hi
  obtain ⟨hil,hin⟩ := mem_filter.mp hiS
  refine ⟨i, Nat.le_of_lt_succ (mem_range.mp hil), hin, ?_⟩
  intro j hj hjn
  have hjS : j ∈ S := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hj), hjn⟩
  exact ⟨heq.trans_le (hmin j hjS),
    fun he => hfirst j (mem_filter.mpr ⟨hjS,he.symm.trans heq⟩)⟩

lemma first_convolution_ne (hq : Prime q) (hi : First q h M A i) (hj : First q h M B j)
    (hl : i+j ≤ h) :
    ∑ a ∈ antidiagonal (i+j), A a.1 * B a.2 ≠ 0 := by
  let t := multiplicity q (A i) + multiplicity q (B j)
  have hmin : ¬ q^(t+1) ∣ A i * B j := by
    have hf := FiniteMultiplicity.of_prime_left hq (mul_ne_zero hi.2.1 hj.2.1)
    apply hf.not_pow_dvd_of_multiplicity_lt
    rw [multiplicity_mul hq hf]
    exact Nat.lt_succ_self t
  have hrest : q^(t+1) ∣
      ∑ a ∈ (antidiagonal (i+j)).erase (i,j), A a.1 * B a.2 := by
    apply Finset.dvd_sum
    rintro ⟨r,s⟩ hrs
    obtain ⟨hne, hsum⟩ := mem_erase.mp hrs
    have heq : r+s=i+j := mem_antidiagonal.mp hsum
    change q^(t+1) ∣ A r * B s
    by_cases hz : A r * B s = 0
    · simp [hz]
    obtain ⟨hr,hs⟩ := mul_ne_zero_iff.mp hz
    obtain ⟨hra,hrb⟩ := hi.2.2 r (by omega) hr
    obtain ⟨hsa,hsb⟩ := hj.2.2 s (by omega) hs
    have hlt :
        height q h M i (A i) + height q h M j (B j) <
        height q h M r (A r) + height q h M s (B s) := by
      by_contra! hle
      have hir := hrb (by omega)
      have hjs := hsb (by omega)
      exact hne (Prod.ext (by simp; omega) (by simp; omega))
    apply pow_dvd_of_le_multiplicity
    rw [multiplicity_mul hq (FiniteMultiplicity.of_prime_left hq hz)]
    apply Nat.lt_of_mul_lt_mul_left (a := h)
    unfold height at hlt
    have hm := congrArg (M * ·) heq
    simp only [Nat.mul_add] at hm
    unfold t
    rw [Nat.mul_add, Nat.mul_add]
    omega
  intro hz
  apply hmin
  have hr : (i,j) ∈ antidiagonal (i+j) := mem_antidiagonal.mpr rfl
  rw [← Finset.sum_erase_add _ _ hr] at hz
  change _ + A i * B j = 0 at hz
  rw [eq_neg_of_add_eq_zero_right hz]
  exact dvd_neg.mpr hrest

/-- If the two nonzero endpoints have coprime horizontal and vertical
lengths then the initial term cannot split at the given prime. -/
lemma no_common_prime (hq : Prime q) (hh : 0 < h) (hm : 0 < M)
    (hcop : M.Coprime h) (hab : A 0 * B 0 ≠ 0)
    (hmul : multiplicity q (A 0 * B 0) = M)
    (hgap : ∀ k, 0 < k → k < h → ∑ a ∈ antidiagonal k, A a.1 * B a.2 = 0)
    (hend : ¬q ∣ ∑ a ∈ antidiagonal h, A a.1 * B a.2)
    (ha : q ∣ A 0) (hb : q ∣ B 0) : False := by
  obtain ⟨ha0,hb0⟩ := mul_ne_zero_iff.mp hab
  rw [multiplicity_mul hq (FiniteMultiplicity.of_prime_left hq hab)] at hmul
  obtain ⟨i,hi⟩ := exists_first q h M ha0
  obtain ⟨j,hj⟩ := exists_first q h M hb0
  have hai := (hi.2.2 0 (Nat.zero_le h) ha0).1
  have hbj := (hj.2.2 0 (Nat.zero_le h) hb0).1
  have _ := hh
  have ht : height q h M 0 (A 0) + height q h M 0 (B 0) = M*h := by
    simp only [height, mul_zero, add_zero, ← Nat.mul_add, hmul, mul_comm h M]
  have hbound : M*(i+j) ≤ height q h M i (A i) + height q h M j (B j) := by
    rw [Nat.mul_add]
    unfold height
    omega
  have hij : i+j ≤ h := Nat.le_of_mul_le_mul_left (by omega) hm
  have hAi : height q h M 0 (A 0) = height q h M i (A i) ∧
      height q h M 0 (B 0) = height q h M j (B j) := by
    by_cases hzero : i+j = 0
    · simp [show i=0 by omega, show j=0 by omega]
    have heq : i+j = h := by
      by_contra hne
      exact first_convolution_ne hq hi hj hij
        (hgap _ (Nat.pos_of_ne_zero hzero) (lt_of_le_of_ne hij hne))
    rw [heq] at hbound
    omega
  have hex : ∃ a ∈ antidiagonal h, ¬q ∣ A a.1 * B a.2 := by
    by_contra! hall
    exact hend (Finset.dvd_sum hall)
  obtain ⟨⟨r,s⟩,hrs,hnd⟩ := hex
  have heq : r+s=h := mem_antidiagonal.mp hrs
  have hra : ¬ q ∣ A r := fun hd => hnd (dvd_mul_of_dvd_left hd _)
  have hsb : ¬ q ∣ B s := fun hd => hnd (dvd_mul_of_dvd_right hd _)
  have hva : multiplicity q (A r) = 0 :=
    Nat.eq_zero_of_not_pos (fun hpos => hra (dvd_iff_multiplicity_pos.mp hpos))
  have hvb : multiplicity q (B s) = 0 :=
    Nat.eq_zero_of_not_pos (fun hpos => hsb (dvd_iff_multiplicity_pos.mp hpos))
  have hr := hAi.1.trans_le (hi.2.2 r (by omega)
    (fun hzr => hra (hzr ▸ dvd_zero _))).1
  have hs := hAi.2.trans_le (hj.2.2 s (by omega)
    (fun hzs => hsb (hzs ▸ dvd_zero _))).1
  rw [show M*h = M*r + M*s by rw [← heq, Nat.mul_add]] at ht
  unfold height at hr hs ht
  rw [hva] at hr
  rw [hvb] at hs
  simp only [mul_zero, zero_add, add_zero] at hr hs ht
  have hdiv : M ∣ multiplicity q (A 0) :=
    hcop.dvd_of_dvd_mul_left ⟨r, by omega⟩
  have hle := Nat.le_of_dvd (multiplicity_pos_of_dvd ha) hdiv
  have := multiplicity_pos_of_dvd hb
  omega

end
end Trinomial.LocalBlock8
