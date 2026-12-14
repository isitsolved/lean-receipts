import RankPeriod8Bridge

/-! §§8–10. Combine the nonaffine trace argument, the finite analytic
estimate and the integer period argument for the same polynomial. -/
noncomputable section
namespace Trinomial.PeriodTwelve.RankEight
open Polynomial Trinomial.FiniteApplication Trinomial.Residues
open Trinomial.RankWindow Trinomial.VanishingMoments

/-- Fourier input still needed in §9, uniformly in the unknown multiplier. -/
def MultiplierInput (H : ℕ) (C R : ℝ) (a G : ℕ → ℝ) : Prop :=
  ∀ μ : ℝ, ∃ g : ℤ → ℝ, moments g (H/2-4) ∧
    (∀ j : ℤ, |g j| ≤ C/(1+|(j:ℝ)|)^2) ∧
    (∀ j : ℤ, |g j| ≤ R/(1+|(j:ℝ)|)^(H/2)) ∧
    ∀ n, H^2 ≤ n → 2*n ≤ H^6 →
      P H (Real.exp (-2*μ)) a n = ∑' j : ℤ, g j * normalized G a μ ((n:ℤ)+j).natAbs

def traceCost (H : ℕ) (L ℓ B K₀ C R ε c : ℝ) :=
  let C₀ := K₀*(1+((H^6:ℕ):ℝ))^2
  let F := tolerance17 L ℓ B C₀ ε
  let ξ := max (ℓ/2*ε) F
  cost22 H (H^6) (cost1 H K₀ C R (7*(C₀+ξ)) ξ) F c

variable {H p k N : ℕ} {s : ℤ} {W : ℤ[X]} {Q L δ u : ℤ} {c ℓ t B ε κ g₀ C K₀ R : ℝ}

theorem trace_to_pieces (hH : 32 ≤ H)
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
    (hb : B+|t| ≤ (2:ℝ)^H) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hmu : MultiplierInput H C R (sample W L) (fourier W L))
    (ht : 192*(K (2^(2*H+1)):ℝ)^3*traceCost H L ℓ B K₀ C R ε c < 1) :
    ∃ f, Pieces (dint W) H (H^2) (H^6) (2^H) f := by
  let C₀ := K₀*(1+((H^6:ℕ):ℝ))^2
  have hk : 0 ≤ K₀ := by
    simpa using (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans (h15 0)
  have hlocal : ∀ n : ℕ, 1 ≤ n → n ≤ H^6 → |fourier W L n|+|sample W L n| ≤ C₀ := by
    intro n _ hu
    apply (h15 n).trans
    unfold C₀
    gcongr
  have hg (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ H^6) : |fourier W L n| ≤ C₀ :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans (hlocal n h1 h2)
  have h17 := equation17 hr ha hw hL hl hg h16 h18
  obtain ⟨μ,A,F,hAF,h20⟩ := trace_to_normalized hr ha hn hw hq hc.ne' hl hL hs hd h9 hlocal h16 h18 h
  obtain ⟨g,hm,h2,hh,hconv⟩ := hmu μ
  have h1 : 1 ≤ H^6 := Nat.one_le_pow 6 H (by omega)
  have hF := (abs_nonneg _).trans (h17 1 le_rfl h1)
  have hξ := (abs_nonneg _).trans (h20 1 le_rfl h1)
  have hD : ∀ i, 1 ≤ i → i ≤ H^6 → (dint W i).natAbs ≤ 2^H := by
    intro i hi hu
    have hd' : |(dint W i:ℝ)| ≤ (2:ℝ)^H := by
      calc
        _ = |(dint W i:ℝ)-t+t| := by rw [sub_add_cancel]
        _ ≤ _ := (abs_add_le _ _).trans ((add_le_add (h18 i hi hu) le_rfl).trans hb)
    have hd'' : |dint W i| ≤ (2:ℤ)^H := by exact_mod_cast hd'
    rw [← Int.natCast_natAbs] at hd''
    exact_mod_cast hd''
  exact from_window hH (Real.exp_pos _).le hc hF hD h17 hm hk hξ hR hC h2 hh h15 h20 hAF hconv ht

#print axioms trace_to_pieces
end Trinomial.PeriodTwelve.RankEight

