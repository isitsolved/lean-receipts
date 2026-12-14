import RowAffine8
import FourierInverse8Tail

/-! Closing the affine branch for the actual sequence of a factor.
All remaining side conditions here are scalar inequalities. -/
noncomputable section
open Polynomial Trinomial.Residues Trinomial.RationalTail Trinomial.RankWindow
open Trinomial.FiniteApplication
namespace Trinomial.AffineTail
variable {H p k N : ℕ} {s : ℤ} {W : ℤ[X]} {L : ℤ} {c ℓ t B ε K₀ : ℝ}

def affError (H : ℕ) (U E : ℝ) :=
  lemma3Error (H^4-1+1) (H^6) E (outside (H^6) U E) + 2^(H^4-1)*(12*E)

def affBarrier (H : ℕ) (ℓ U ε E : ℝ) :=
  2^(H^4-1+1)*ε + 2/ℓ*(affError H U E + 2*abCost U E*(12*high (H^4-1)))

def affLoss (H : ℕ) (ℓ U ε E : ℝ) :=
  tailBound (H^4-1) (2^(H^4-1+1)*ε) (2/ℓ) (affError H U E)

theorem trace_affine (hH : 90 ≤ H)
    (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k W)
    (hn : Affine (H^6) (fun n => (dint W n:ℝ))) (hw : k*H^6 < N)
    (hc : 0 < c) (hl : 0 < ℓ) (hL : 0 < (L:ℝ))
    (h15 : ∀ n : ℕ, |fourier W L n|+|sample W L n| ≤ K₀*(1+n)^2)
    (h16 : Approx16 (H^6) (dint W) (yint W) (fourier W L) (2*L*c) t ℓ ε)
    (h18 : ∀ n : ℕ, 1 ≤ n → n ≤ H^6 → |(dint W n:ℝ)-t| ≤ B)
    (ht : 0 ≤ t) (hu : t ≤ 2/3)
    (hbar : affBarrier H ℓ K₀ ε (traceTolerance H L ℓ B K₀ ε) < 1)
    (hsmall : 3*affLoss H ℓ K₀ ε (traceTolerance H L ℓ B K₀ ε) < c) :
    c*t ≤ affLoss H ℓ K₀ ε (traceTolerance H L ℓ B K₀ ε) ∧
    ∃ μ : ℤ, ∀ n, 1 ≤ n → n ≤ H^6 → dint W n = μ*n := by
  let r := H^4-1
  let n := 100*(r+1)
  let E := traceTolerance H L ℓ B K₀ ε
  let a := traceData W L
  have h4 : 4 ≤ H^4 := le_trans (by omega : 4 ≤ H) (Nat.le_self_pow (by decide) H)
  have h6 : 224*H^4 ≤ H^6 := by
    rw [show 6=2+4 from rfl,pow_add]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  have hn0 : 2 ≤ H^6 := by omega
  have hwin : 2*(n+(r+1)*12) ≤ H^6 := by unfold n r;omega
  have hn1 : 0 < n := by unfold n;omega
  have hr3 : 3 ≤ r := by unfold r;omega
  have hk : 0 ≤ K₀ := by
    simpa using (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans (h15 0)
  have hg (j : ℕ) (_ : 1 ≤ j) (hj : j ≤ H^6) :
      |fourier W L j| ≤ K₀*(1+((H^6:ℕ):ℝ))^2 := by
    apply ((le_add_of_nonneg_right (abs_nonneg _)).trans (h15 j)).trans
    gcongr
  have h17 := equation17 hr ha hw hL hl hg h16 h18
  have hE : 0 ≤ E := (abs_nonneg _).trans (h17 1 le_rfl (by omega))
  obtain ⟨ha0,hb0⟩ := trace_inputs hr ha (L:ℝ)
  have he (j : ℕ) : a (-(j:ℤ)) = a j := by simp [a,traceData,reciprocalTrace]
  have ha' (j : ℕ) : |a j| ≤ K₀*(1+(j:ℝ))^2 :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans (h15 j)
  obtain ⟨μ,ν,hD⟩ := affine_integers hn0 hn
  have hf (j : ℕ) (hj : 0 < j) (hj' : j ≤ H^6) :
      |a j-c*((μ:ℝ)*j+ν-t)/j| ≤ E := by
    have h := h17 j hj hj'
    rw [hD j hj hj',Int.cast_add,Int.cast_mul,Int.cast_natCast] at h
    exact h
  have hv := (two_samples hn0 hk hE ha' hf).2
  have h3 := line_comparison hn0 hr3 hwin hb0 he hk hE ha' hf
  have hγ : 2/(1/((L:ℝ)*c)) = 2*L*c := by rw [div_div_eq_mul_div,div_one];ring
  obtain ⟨_,hz,hct⟩ := affine_case ha0 hb0 (yint W) (dint W) μ ν c t
    (1/((L:ℝ)*c)) ℓ ε E _ r (by omega) n rfl hc ht hu hl
    (fun j hj hj' => hD j (by omega) (by omega))
    (fun j hj hj' => by rw [hγ];exact h16 j (by omega) (by omega))
    (fun j hj hj' => h17 j (by omega) (by omega)) h3 (by
      refine lt_of_le_of_lt ?_ hbar
      change _ ≤ 2^(r+1)*ε + 2/ℓ*(affError H K₀ E + 2*abCost K₀ E*(12*high r))
      have hh : 0 ≤ high r := by unfold high; positivity
      unfold affError
      gcongr) hsmall
  exact ⟨hct,μ,fun j hj hj' => by rw [hD j hj hj',hz,add_zero]⟩

#print axioms trace_affine
end Trinomial.AffineTail
