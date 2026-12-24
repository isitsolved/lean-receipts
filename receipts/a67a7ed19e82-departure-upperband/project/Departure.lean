import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring

/- Arithmetic implications used in the proof. Coefficient identities from
polynomials, the five-field reduction and the enumeration are separate. -/
namespace Letac.Departure

theorem upperBand (c v j s k d u trZ trW trU L : ℤ)
    (x : ℤ) (q : ℤ)
    (hz : trZ = 3 - 2*L)
    (he : q = 3*c + 3*j + trZ*s + trW*k + trU*d +
      2*L*x + L*(u - 2*x + v)) :
    q = 3*c + 3*j + (3 - 2*L)*s + trW*k + trU*d + L*(u + v) := by
  rw [he, hz]
  ring

theorem thirdTrace (L N U r trU : ℤ) :
    (3 - 6*L - 3*N - r*trU) + (L*(U+1) + 2*L + 3*N) - N =
    3 - 3*L - N - r*trU + L*U := by ring

theorem noEarlyChange (c t j₁ j₂ : ℤ)
    (hc : 0 ≤ c ∧ c ≤ 1) (h₁ : 0 ≤ j₁ ∧ j₁ ≤ 1)
    (h₂ : 0 ≤ j₂ ∧ j₂ ≤ 1) (ht : 3*t = j₁ + 2*j₂)
    (h : j₁ + j₂ - c = 0 ∨ j₁ + j₂ - c = 1) :
    j₁ = c ∧ j₂ = c := by
  have ht' : t = 0 ∨ t = 1 := by omega
  rcases ht' with h0 | h1 <;> omega

theorem removeReverse (d t : ℤ) (hd : 0 ≤ d)
    (ht : t < 0 ∨ 3 < t) (h : 0 ≤ t*d ∧ t*d ≤ 3) : d = 0 := by
  by_contra hn
  have hd' : 1 ≤ d := by omega
  rcases ht with h₁|h₂
  · have := mul_neg_of_neg_of_pos h₁ (show 0 < d by omega)
    omega
  · have := mul_le_mul_of_nonneg_left hd' (show 0 ≤ t by omega)
    rw [mul_one] at this
    omega

theorem changeDigit (x y r j k n : ℤ)
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1)
    (hr : r = 0 ∨ r = 1)
    (hxy : x+y ≤ 1) (hj : j = 0 ∨ j = 1)
    (hk : k = 0 ∨ k = 1) (hn : 4 ≤ n)
    (h : r - x = j - n*k - y) (hne : r ≠ x) :
    r - x = 1 ∧ y = 0 ∧ j = 1 ∧ k = 0 := by
  rcases hk with h0|h1
  · rw [h0, mul_zero] at h
    omega
  · rw [h1, mul_one] at h
    omega

theorem noNegativeTrace (d t l u : ℤ) (hd : 0 ≤ d)
    (ht : t ≤ -5) (hl : l = 1 ∨ l = 2)
    (hu : u ≤ 1) (h : 0 ≤ t*d + l*u) : d = 0 := by
  have htd := mul_le_mul_of_nonneg_right ht hd
  rcases hl with he|he <;> rw [he] at h <;> omega

theorem firstReverseError (d t l u : ℤ) (hd : 0 ≤ d)
    (ht : t = -5 ∨ t ≤ -7) (hl : l = 1 ∨ l = 2)
    (hu : u = 2 ∨ u = 3) (h : d > 0 → 0 ≤ t*d + l*u)
    (hq : d = 0 → l*u ≤ 3) :
    (l = 1 ∧ d = 0) ∨ (l = 2 ∧ d = 1 ∧ t = -5) := by
  by_cases hz : d = 0
  · specialize hq hz
    rcases hl with he|he <;> rw [he] at hq <;> omega
  specialize h (by omega)
  rcases ht with ha|hb
  · rw [ha] at h
    rcases hl with he|he <;> rw [he] at h <;> omega
  · have := mul_le_mul_of_nonneg_right hb hd
    rcases hl with he|he <;> rw [he] at h <;> omega

theorem forceUnit (j q k : ℤ) (hj : j ≤ 1) (hk : 0 ≤ k)
    (hc : q = 0) (he : k = j + q - 1) : j = 1 := by omega

theorem separated (u pk q : ℤ) (hpk : 0 ≤ pk) (hu : pk = -u)
    (hq : 0 ≤ q) (he : q = -1 + u) : False := by omega

theorem contact (q d e z v m b pk fk c : ℤ)
    (hq : q ≤ 3) (hd : d ≥ 1) (he : e ≥ 0)
    (hv : v ≥ 0) (hm : m ≥ 0) (hb : b ≥ 0) (hf : fk ≥ 0)
    (hc : c ≤ 1) (cc : c = fk + pk - 2)
    (hp : pk = m + b - z)
    (ht : q = 2*d + 2*e + v + z + 5) : False := by omega

theorem belowContact (M D A B : ℤ) (hb : B = D-A) :
    M^2 + 5*M*D + 5*D^2 - 4*A*D + 3*A^2 - (B^2 - 2*A*B) =
    M^2 + 5*M*D + 4*D^2 := by rw [hb]; ring

theorem shiftCut (f e m : ℤ) (he : 2*f < e) (_hm : e < m) (hm' : m < 3*f) :
    4*f < 2*e ∧ e+2*f < 2*e ∧ m+f < 2*e ∧ m+2*f < m+e := by omega

/-- Multiplication matrix of x + y a + z a², with a³ = N - L a.
The choice here is x = -A, y = M+D, z = -D, L=N=1. -/
def minorSum (a b c d e f g h i : ℤ) := a*e-b*d + a*i-c*g + e*i-f*h

theorem secondSymmetric (A M D : ℤ) :
    minorSum (-A) (-D) (M+D) (M+D) (-A+D) (-M-2*D) (-D) (M+D) (-A+D) =
      M^2 + 5*M*D + 5*D^2 - 4*A*D + 3*A^2 := by
  unfold minorSum
  ring

theorem firstCompletion (l t v u q : ℤ)
    (hl : l = 1 ∨ l = 2) (ht : t ≤ -5) (hv : v ≤ 1) (hq : q ≤ 3)
    (he : q = 3 - t - l*v + l*u) : u < 0 := by
  rcases hl with h|h <;> rw [h] at he <;> omega

theorem thirdSigns (u pk fs : ℤ)
    (hp : 0 ≤ pk) (hs : 0 ≤ fs) (h : pk = -u) (k : fs = u) :
    u = 0 := by omega

end Letac.Departure

#print axioms Letac.Departure.upperBand
#print axioms Letac.Departure.thirdTrace
#print axioms Letac.Departure.noEarlyChange
#print axioms Letac.Departure.removeReverse
#print axioms Letac.Departure.changeDigit
#print axioms Letac.Departure.noNegativeTrace
#print axioms Letac.Departure.firstReverseError
#print axioms Letac.Departure.forceUnit
#print axioms Letac.Departure.separated
#print axioms Letac.Departure.contact
#print axioms Letac.Departure.belowContact
#print axioms Letac.Departure.shiftCut
#print axioms Letac.Departure.secondSymmetric
#print axioms Letac.Departure.firstCompletion
#print axioms Letac.Departure.thirdSigns
