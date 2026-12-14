import FourierInverse8Action
import FourierInverse8Moments

/-! §9. Lemma 1 on the actual polynomial and trace data. -/
noncomputable section
open Polynomial Trinomial.FiniteApplication Trinomial.Residues
namespace Trinomial.LogMultiplier
open Trinomial.VanishingMoments Trinomial.RankWindow

variable {J p k N n H : ℕ} {s : ℤ} {P : ℤ[X]} {Q L δ u : ℤ}
  {c ℓ t B ε κ g₀ C M D T R μ A F E U : ℝ}

/-- The two coefficient bounds are the analytic inputs still needed
for the uniform estimates. Inversion and moments are conclusions. -/
def Decay (μ : ℝ) (H : ℕ) (C D : ℝ) : Prop :=
  (∀ j : ℤ, ‖coeff μ H j‖ ≤ C/(1+|(j:ℝ)|)^2) ∧
  (∀ j : ℤ, ‖coeff μ H j‖ ≤ D/(1+|(j:ℝ)|)^(H/2))

theorem trace_lemma1 (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k P)
    (hH : 8 ≤ H) (hn : H^2 ≤ n) (hj : 2*n ≤ J)
    (hm : 0 ≤ M) (he : 0 ≤ E) (hd : Decay μ H C D)
    (h15 : ∀ i : ℕ, |fourier P R i|+|sample P R i| ≤ M*(1+i)^2)
    (h20 : ∀ i : ℕ, 1 ≤ i → i ≤ J → |normalized (fourier P R) (sample P R) μ i - (A+F/i)| ≤ E)
    (hc : |A|+|F| ≤ T) :
    |action μ H (sample P R) n| ≤
      (E*C+windowCost (H/2-4) M T*(2/n)^(H/2-4)*D)*(∑' j, weight j) := by
  have hD : 0 ≤ D := by simpa using (norm_nonneg _).trans (hd.2 0)
  have hs := summable_of_decay (by omega) hD hd.2
  exact lemma1 hH hn hj
    (moments_of_decay (m:=H/2-4) (by omega) (by omega) hD hd.2) hm he hD
    (fun j => (Complex.abs_re_le_norm _).trans (hd.1 j))
    (fun j => (Complex.abs_re_le_norm _).trans (hd.2 j))
    h15 h20 hc (trace_inversion hr ha R μ (by omega) hs n)

/-- A direct implication from the §8 rank test through (17), (19)
and (20) to §9 for a single parameter μ over the whole window. -/
theorem rank_to_lemma1 (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k P)
    (hn : ¬ Affine J (fun n => (dint P n:ℝ))) (hw : k*J < N)
    (hc : IsCoprime Q L) (hc' : c ≠ 0) (hl : 0 < ℓ) (hL : 0 < (L:ℝ))
    (hs : ∀ n : ℕ, 1 ≤ n → n ≤ J → Q ∣ sint P n - δ)
    (hd : ∀ n : ℕ, 1 ≤ n → n ≤ J → Q ∣ L*dint P n - u)
    (h9 : ∀ n : ℕ, 1 ≤ n → n ≤ J → |2*n/ℓ*(fourier P L n-g₀)| ≤ κ)
    (h15 : ∀ n : ℕ, 1 ≤ n → n ≤ J → |fourier P L n|+|sample P L n| ≤ C)
    (h16 : Approx16 J (dint P) (yint P) (fourier P L) (2*L*c) t ℓ ε)
    (h18 : ∀ n : ℕ, 1 ≤ n → n ≤ J → |(dint P n:ℝ)-t| ≤ B)
    (h : 32*B*(ε+κ) < (Q:ℝ)^2) (hH : 8 ≤ H) (he : 0 ≤ ε)
    (h15g : ∀ i : ℕ, |fourier P L i|+|sample P L i| ≤ M*(1+i)^2)
    (hdec : ∀ μ : ℝ, Decay μ H U D) :
    let E := max (ℓ/2*ε) (tolerance17 L ℓ B C ε)
    ∃ μ : ℝ, ∀ n : ℕ, H^2 ≤ n → 2*n ≤ J →
      |action μ H (sample P L) n| ≤
        (E*U+windowCost (H/2-4) M (7*(C+E))*(2/n)^(H/2-4)*D)*(∑' j, weight j) := by
  obtain ⟨μ,A,F,hc,h20⟩ := trace_to_normalized hr ha hn hw hc hc' hl hL hs hd h9 h15 h16 h18 h
  have hm : 0 ≤ M := by
    simpa using (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans (h15g 0)
  exact ⟨μ,fun n hn hj => trace_lemma1 hr ha hH hn hj hm
    (le_max_of_le_left (by positivity)) (hdec μ) h15g h20 hc⟩

#print axioms trace_lemma1
#print axioms rank_to_lemma1
end Trinomial.LogMultiplier
