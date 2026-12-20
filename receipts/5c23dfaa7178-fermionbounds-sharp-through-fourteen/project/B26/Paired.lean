import B26.Sectors

/-!
The complete paired-state bound, with arbitrary complex test vectors on the
entire K-particle and (N-K)-particle spaces. The unpaired occupations in
these vectors are included, without assuming a block for either vector.
-/
namespace B26
open Finset
noncomputable section
variable {ι : Type*} [DecidableEq ι]

abbrev Test (ι : Type*) := Finset ι → Finset ι → Coeff ι

def testMass (U : Finset ι) (X : Test ι) :=
  ∑ D ∈ U.powerset, ∑ E ∈ D.powerset, mass (U \ D) (X D E)

def ParticleNumber (U : Finset ι) (k : ℕ) (X : Test ι) :=
  ∀ D ⊆ U, ∀ E ⊆ D, Sized (U \ D) D.card k (X D E)

def pairedCut (U : Finset ι) (X Y : Test ι) (z : Coeff ι) : ℂ :=
  ∑ D ∈ U.powerset, ∑ E ∈ D.powerset, block (U \ D) (X D E) (Y D E) z

lemma sum_bound {α : Type*} (A : Finset α) (f : α → ℂ) (u v : α → ℝ)
    {L : ℝ} (hL : 0 ≤ L) (hu : ∀ i ∈ A, 0 ≤ u i) (hv : ∀ i ∈ A, 0 ≤ v i)
    (h : ∀ i ∈ A, ‖f i‖^2 ≤ L*u i*v i) :
    ‖∑ i ∈ A, f i‖^2 ≤ L * (∑ i ∈ A, u i) * (∑ i ∈ A, v i) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le A f) 2).trans ?_
  simpa only [← mul_sum] using
    (sum_sq_le_sum_mul_sum_of_sq_le_mul A (fun i hi => mul_nonneg hL (hu i hi)) hv h)

theorem paired_bound {U : Finset ι} {k l c : ℕ} {X Y : Test ι} {z : Coeff ι}
    (he : 2*U.card = k+l+2*c) (hx : ParticleNumber U k X) (hy : ParticleNumber U l Y)
    (hz : Sized U 0 (2*c) z) :
    ‖pairedCut U X Y z‖^2 ≤
      yang (k/2) (l/2) c * mass U z * testMass U X * testMass U Y := by
  have hL := mul_nonneg (yang_pos (k/2) (l/2) c).le (mass_nn U z)
  unfold pairedCut testMass
  apply sum_bound _ _ _ _ hL
  · exact fun _ _ => sum_nonneg fun _ _ => mass_nn ..
  · exact fun _ _ => sum_nonneg fun _ _ => mass_nn ..
  intro D hD
  have hd := mem_powerset.mp hD
  apply sum_bound _ _ _ _ hL (fun _ _ => mass_nn ..) (fun _ _ => mass_nn ..)
  intro E hE
  have he' := card_le_card hd
  exact block_bound sdiff_subset (by rw [card_sdiff_of_subset hd]; omega)
    (hx D hd E (mem_powerset.mp hE)) (hy D hd E (mem_powerset.mp hE)) hz

/-- The two constants in B26, combined using the parity of K. -/
def catalogue (m n K : ℕ) : ℝ :=
  (((n-K%2).choose (K/2) : ℝ) * ((m-n+K/2).choose (K/2) : ℝ)) /
    ((m-K%2).choose (K/2) : ℝ)

lemma yang_catalogue {m n K : ℕ} (hm : n ≤ m) (hk : K ≤ 2*n) :
    yang (K/2) ((2*n-K)/2) (m-n) = catalogue m n K := by
  rw [yang_choose]
  unfold catalogue
  rw [show K/2 + (2*n-K)/2 + (m-n) = m-K%2 by omega,
      show K/2 + (2*n-K)/2 = n-K%2 by omega, Nat.add_comm (K/2) (m-n)]

/-- Sharp estimate on every paired input and every particle cut, with the
catalogue's binomial normalization. The holes of the input are indexed by z. -/
theorem paired_yang {U : Finset ι} {n K : ℕ} {X Y : Test ι} {z : Coeff ι}
    (hn : n ≤ U.card) (hk : K ≤ 2*n)
    (hx : ParticleNumber U K X) (hy : ParticleNumber U (2*n-K) Y)
    (hz : Sized U 0 (2*(U.card-n)) z) :
    ‖pairedCut U X Y z‖^2 ≤
      catalogue U.card n K * mass U z * testMass U X * testMass U Y := by
  rw [← yang_catalogue hn hk]
  exact paired_bound (by omega) hx hy hz

end
end B26
