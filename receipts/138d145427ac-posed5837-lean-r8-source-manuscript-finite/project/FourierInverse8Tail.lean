import FourierInverse8Uniform
import RankPeriod8Source
import RationalTail8Bridge

/-! §§8–12. Evaluate the entire nonaffine chain on a single certified
side of the factorization. The multiplier, its moments and the two
bilateral trace summability conditions are discharged internally. -/
noncomputable section
open Polynomial Trinomial.FiniteApplication Trinomial.Residues
open Trinomial.PeriodTwelve.RankEight Trinomial.RankWindow
open Trinomial.LogMultiplier (coeffCost layerCost uniform_decay)
namespace Trinomial.RationalTail

def traceTolerance (H : ℕ) (L ℓ B K₀ ε : ℝ) :=
  tolerance17 L ℓ B (K₀*(1+((H^6:ℕ):ℝ))^2) ε

def traceLoss (H : ℕ) (L ℓ B K₀ ε c t : ℝ) :=
  scaleLoss H K₀ c t (traceTolerance H L ℓ B K₀ ε) (ℓ/2*ε)

def traceBarrier (H : ℕ) (L ℓ B K₀ ε c : ℝ) :=
  192*(K (2^(2*H+1)):ℝ)^3*
    traceCost H L ℓ B K₀ (coeffCost H 2) (coeffCost H (H/2)) ε c

variable {H p k N : ℕ} {s : ℤ} {W : ℤ[X]} {Q L δ u : ℤ} {c ℓ t B ε κ g₀ K₀ : ℝ}

theorem trace_to_26 (hH : 90 ≤ H)
    (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k W)
    (hn : ¬ Affine (H^6) (fun n => (dint W n:ℝ))) (hw : k*H^6 < N)
    (hq : IsCoprime Q L) (hc : 0 < c) (hl : 0 < ℓ) (hL : 0 < (L:ℝ))
    (hs : ∀ n : ℕ, 1 ≤ n → n ≤ H^6 → Q ∣ sint W n - δ)
    (hd : ∀ n : ℕ, 1 ≤ n → n ≤ H^6 → Q ∣ L*dint W n - u)
    (h9 : ∀ n : ℕ, 1 ≤ n → n ≤ H^6 → |2*n/ℓ*(fourier W L n-g₀)| ≤ κ)
    (h15 : ∀ n : ℕ, |fourier W L n|+|sample W L n| ≤ K₀*(1+n)^2)
    (h16 : Approx16 (H^6) (dint W) (yint W) (fourier W L) (2*L*c) t ℓ ε)
    (h18 : ∀ n : ℕ, 1 ≤ n → n ≤ H^6 → |(dint W n:ℝ)-t| ≤ B)
    (h : 32*B*(ε+κ) < (Q:ℝ)^2)
    (hb : B+|t| ≤ (2:ℝ)^H) (ht : 0 ≤ t) (hu : t ≤ 2/3)
    (hbar : traceBarrier H L ℓ B K₀ ε c < 1)
    (hsmall : 3*traceLoss H L ℓ B K₀ ε c t < c) :
    c*t ≤ traceLoss H L ℓ B K₀ ε c t ∧
      ∃ f : ℕ → ℤ[X], Pieces (dint W) H (H^2) (H^6) (2^H) f ∧ (f 0).eval 0 = 0 ∧
        ∀ n : ℕ, 0 < n → n ≤ H^6/4 →
          (f (n%12)).eval (n:ℤ) = (PeriodTwelve.den (H+4):ℤ)*dint W n := by
  have hn0 : 1 ≤ H^6 := Nat.one_le_pow 6 H (by omega)
  have hk : 0 ≤ K₀ := by
    simpa using (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans (h15 0)
  have hg (n : ℕ) (_ : 1 ≤ n) (hu' : n ≤ H^6) :
      |fourier W L n| ≤ K₀*(1+((H^6:ℕ):ℝ))^2 := by
    apply ((le_add_of_nonneg_right (abs_nonneg _)).trans (h15 n)).trans
    gcongr
  have h17 := equation17 hr ha hw hL hl hg h16 h18
  have hE := (abs_nonneg _).trans (h17 1 le_rfl hn0)
  obtain ⟨lam,v,w,h19⟩ := equation19 hn hq hc.ne' hl hs hd (fun _ _ _ => rfl) h9 h16 h18 h
  have hmu := multiplier_input hr ha (H:=H) (by omega)
    (fun μ => uniform_decay μ (by omega)) (L:ℝ)
  have hcost (m : ℕ) : 0 ≤ coeffCost H m := by unfold coeffCost layerCost;positivity
  obtain ⟨f,hf⟩ := trace_to_pieces (by omega) hr ha hn hw hq hc hl hL hs hd h9 h15 h16 h18
    h hb (hcost 2) (hcost (H/2)) hmu hbar
  obtain ⟨hs0,hs1⟩ := trace_inputs hr ha (L:ℝ)
  have he (n : ℕ) : traceData W L (-(n:ℤ)) = traceData W L n := by
    simp [traceData,reciprocalTrace]
  have h2 : H+5 ≤ H^2 := by nlinarith
  have h4 : H^2 ≤ H^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have h6 : 8096*H^4 ≤ H^6 := by
    rw [show 6=2+4 from rfl,pow_add]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  obtain ⟨hz,hct,hfit⟩ := from_pieces (r:=H^4-1) (T:=H^6/4) hf hs0 hs1 he
    (by omega) (by omega) (by omega) (by omega) hk hc ht hu hE lam v w
    (fun n => (le_add_of_nonneg_left (abs_nonneg _)).trans (h15 n))
    (fun n hl' hu' => h17 n hl' (by omega))
    (fun n hl' hu' => h19 n hl' (by omega)) hsmall
  exact ⟨hct,f,hf,hz,hfit⟩

#print axioms trace_to_26
end Trinomial.RationalTail
