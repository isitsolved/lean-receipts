import RationalTail8Lemma3
import RationalTail8Outer

/-!
§§10–12. Nonaffine route from the approximate recurrence (22) to (26).
All scale losses are explicit. At no stage is an analytic bound on either
rational function, its coefficients or the transfer boundary assumed.
-/
noncomputable section
open Polynomial Trinomial.Residues Trinomial.ResidueRecovery
open Trinomial.PeriodTwelve.RankEight
namespace Trinomial.RationalTail

/-- The final upper bound for c*t. T is the cutoff and h=r+1. -/
def loss (H A M T r : ℕ) (U c t E δ : ℝ) :=
  cost (r+1) A (nodeError r (lemma3Error (r+1) T E (outerCost H T M U c t)) E δ)

theorem from_pieces {D : ℕ → ℤ} {Q : ℕ → ℤ[X]} {a : ℤ → ℝ} {H A J M T r : ℕ}
    (h : Pieces D H A J M Q) (ha : Summable a) (hb : Summable (moment a))
    (he : ∀ n : ℕ, a (-(n:ℤ)) = a n) (hA : A ≤ r+1)
    (hr : H+4 ≤ r) (hT : 2024*(r+1) ≤ T) (hJ : 4*T ≤ J)
    {U c t E δ : ℝ} (hU : 0 ≤ U) (hc : 0 < c) (ht : 0 ≤ t) (hu : t ≤ 2/3) (hE : 0 ≤ E)
    (lam u v : ℝ) (h15 : ∀ k : ℕ, |a k| ≤ U*(1+(k:ℝ))^2)
    (h17 : ∀ k : ℕ, 0 < k → k ≤ T → |a k - c*((D k:ℝ)-t)/k| ≤ E)
    (h19 : ∀ k : ℕ, 0 < k → k ≤ T →
      |(k:ℝ)*convolution a k - (lam*c*((D k:ℝ)-t)+u*k+v)| ≤ δ)
    (hsmall : 3*loss H A M T r U c t E δ < c) :
    (Q 0).eval 0 = 0 ∧ c*t ≤ loss H A M T r U c t E δ ∧
      ∀ n : ℕ, 0 < n → n ≤ T →
        (Q (n%12)).eval (n:ℤ) = (PeriodTwelve.den (H+4):ℤ)*D n := by
  have hd : 0 < PeriodTwelve.den (H+4) := by unfold PeriodTwelve.den;positivity
  let P := unpack (PeriodTwelve.den (H+4)) Q
  obtain ⟨hp,hi,hfit⟩ := newton_input (L:=3*A) (T:=T) hr D Q h.degree
    (fun n hl hh => h.exactValue n hl (by omega)) h.integral
  have h3 : ∀ n : ℕ, 12 ∣ n → 100*(r+1) ≤ n → n ≤ 1000*(r+1) →
      |convolution (zDiff 12 (r+1) (moment a)) n -
        convolution (zDiff 12 (r+1) (oddMoment c (patch A D P t))) n| ≤
        lemma3Error (r+1) T E (outerCost H T M U c t) := by
    intro n _ _ hn
    exact lemma3 hb he D P hp hfit hr (by omega) (by omega)
      (outer_nonneg _ _ _ hU hc ht) hE h17 (outer h hU hc ht (by omega) (by omega) h15)
  obtain ⟨hz,hct,hfull⟩ := formula26 ha hb D P hA (by omega) (by omega)
    hp hi hfit hc ht hu lam u v _ E δ h3 h17 h19 hsmall
  refine ⟨?_,hct,fun n hn ht' => (unpack_eval _ hd Q _ _ _).mp (hfull n hn ht')⟩
  have heq := (unpack_eval _ hd Q 0 0 0).mp (by simpa [P] using hz)
  simpa using heq

def scaleLoss (H : ℕ) (U c t E δ : ℝ) :=
  loss H (H^2) (2^H) (H^6/4) (H^4-1) U c t E δ

/-- The manuscript scales H, A=H², h=H⁴, J=H⁶. The constants U, E, δ
bound (15), (17) and (19), and ε bounds (22). -/
theorem from_22_to_26 {D : ℕ → ℤ} {a : ℤ → ℝ} {H : ℕ}
    (hH : 90 ≤ H) (ha : Summable a) (hb : Summable (moment a))
    (he : ∀ n : ℕ, a (-(n:ℤ)) = a n)
    {U c t E δ w ε : ℝ} (hU : 0 ≤ U) (hc : 0 < c) (ht : 0 ≤ t) (hu : t ≤ 2/3)
    (hE : 0 ≤ E) (hw : 0 ≤ w) (hε : 0 ≤ ε) (lam u v : ℝ)
    (h15 : ∀ k : ℕ, |a k| ≤ U*(1+(k:ℝ))^2)
    (h17 : ∀ k : ℕ, 0 < k → k ≤ H^6/4 → |a k - c*((D k:ℝ)-t)/k| ≤ E)
    (hd : ∀ i, 1 ≤ i → i ≤ H^6 → (D i).natAbs ≤ 2^H)
    (h19 : ∀ k : ℕ, 0 < k → k ≤ H^6/4 →
      |(k:ℝ)*convolution a k - (lam*c*((D k:ℝ)-t)+u*k+v)| ≤ δ)
    (h22 : ∀ i, 2*H^2 ≤ i → i ≤ H^6/3 →
      let Y := PeriodTwelve.diff 1 (H+1) D
      |scaled (PeriodTwelve.RankEight.first Y i) (PeriodTwelve.RankEight.second Y i) (third Y i) w| ≤ ε)
    (hbar : 192*(K (2^(2*H+1)):ℝ)^3*ε < 1)
    (hsmall : 3*scaleLoss H U c t E δ < c) :
    c*t ≤ scaleLoss H U c t E δ ∧
      ∃ Q : ℕ → ℤ[X], Pieces D H (H^2) (H^6) (2^H) Q ∧ (Q 0).eval 0 = 0 ∧
        ∀ n : ℕ, 0 < n → n ≤ H^6/4 →
          (Q (n%12)).eval (n:ℤ) = (PeriodTwelve.den (H+4):ℤ)*D n := by
  obtain ⟨Q,hq⟩ := lemma_two_scales (by omega) hw hε hbar hd h22
  have h2 : H+5 ≤ H^2 := by nlinarith
  have h4 : H^2 ≤ H^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have h6 : 8096*H^4 ≤ H^6 := by
    rw [show 6=2+4 from rfl,pow_add]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  obtain ⟨hz,hct,hfit⟩ := from_pieces (r:=H^4-1) (T:=H^6/4) hq ha hb he (by omega)
    (by omega) (by omega) (by omega) hU hc ht hu hE lam u v h15 h17 h19 hsmall
  exact ⟨hct,Q,hq,hz,hfit⟩

#print axioms from_pieces
#print axioms from_22_to_26
end Trinomial.RationalTail
