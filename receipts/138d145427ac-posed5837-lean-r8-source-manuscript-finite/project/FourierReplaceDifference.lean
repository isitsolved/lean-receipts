import FourierReplaceSolved

/-! §5. A finite form of the D estimate, retaining the full error budget. -/
noncomputable section
open Real Polynomial Trinomial.FiniteApplication Trinomial.Residues
namespace Trinomial.FourierTrace
variable {p N k n : ℕ} {s : ℤ} {A : ℤ[X]}

theorem D_approx (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A) (hn : 0 < n)
    (hw : step N n * log (2*(N+1)) ≤ 1) (hk : k*n < N) (J : ℕ) :
    let t := A.natDegree / (N+1:ℝ)
    let v := mainExp p N k n
    |(dint A n:ℝ)-t| ≤ (v-1) * (scale A N * √n + totalError p N k n J A) +
      v * step N n * (48 * scale A N * √n * log (2*n) + |offset A|) := by
  intro t v
  let G := convolution (reciprocalTrace (cpoly A).roots) n
  let c := denom p N k n
  let x := (dint A n:ℝ)-t
  let e := (tint A n:ℝ) - x/(v-1) + G/c
  have he : |e| ≤ totalError p N k n J A := integer_T_approx hr ha hn hw hk J
  have ht := T_energy ha (fun _ h => energy_trace hr ha h) n
  rw [real_trace _ hn,tint_eq hr ha hk,Complex.intCast_re] at ht
  have hG : |G| ≤ 48 * scale A N * √n * log (2*n) + |offset A| := by
    have h := (abs_sub (G+offset A) (offset A)).trans (add_le_add (estimate9 hr ha hn) le_rfl)
    rwa [add_sub_cancel_right] at h
  have hv : 1 < v := main_gt hr hn
  have hv' : 0 < v := by linarith
  have hd : 0 < v-1 := by linarith
  have hs : 0 < step N n := by unfold step; positivity
  have hcv : v*step N n * c = v-1 := by
    change v * step N n * ((1-v⁻¹)/step N n) = _
    field_simp
  have h1 : |(v-1)*((tint A n:ℝ)-e)| ≤
      (v-1) * (scale A N * √n + totalError p N k n J A) := by
    rw [abs_mul,abs_of_pos hd]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ht he)) hd.le
  have h2 : |v*step N n * G| ≤
      v*step N n * (48 * scale A N * √n * log (2*n) + |offset A|) := by
    rw [abs_mul,abs_of_pos (mul_pos hv' hs)]
    exact mul_le_mul_of_nonneg_left hG (by positivity)
  have heq : x = (v-1)*((tint A n:ℝ)-e) + v*step N n * G := by
    have hc : 0 < c := denom_pos hr hn
    unfold e
    rw [show v*step N n * G = (v-1)*(G/c) by
      rw [← hcv]; field_simp]
    field_simp
    ring
  change |x| ≤ _
  rw [heq]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

#print axioms D_approx
end Trinomial.FourierTrace
