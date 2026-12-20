import A49.Uniform

/-!
# The common subspace at a pair of erased qubits

We retain both erased qubits as identity factors, so a nullity of 16 on
the physical space means a nullity of 4 on the five remaining qubits.
The two erasures of the complementary projections have the same kernel.
Every vector in this kernel and every Pauli translate on the other site
are annihilated by the corresponding complementary projection.
-/
noncomputable section
namespace A49
open OqpA49 Matrix
open scoped BigOperators ComplexOrder

variable {n K : ℕ} {P : Op (n+1)} {i j : Fin (n+1)} {c d : Axis}

/-- Positive input and positive local gap ensure that a vector killed by
the weighted trace is killed by all four corresponding summands of the
ordinary trace. We use idempotence for the last, vector-valued step. -/
lemma erase_kernel_pauli {A : Op (n+1)} (ha : A.PosSemidef) (hsq : A * A = A)
    (hc : 0 < gap c) {x : QubitIdx (n+1) → ℂ} (hx : erase i c A *ᵥ x = 0)
    (p : Fin 4) : A *ᵥ (gate i p *ᵥ x) = 0 := by
  have hmove : ∀ X, dep i X * adjugate i c = adjugate i c * dep i X :=
    fun X => adjugate_comm i c _ (fun q => dep_comm i q X)
  have hs : dep i (adjugate i c * A * adjugate i c) + (gap c : ℂ) • dep i A =
      (2 : ℂ) • erase i c A := by
    rw [dep_move i _ _ hmove, ← Matrix.mul_assoc, adjugate_sq, sub_mul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, dep_sub, dep_smul, dep_smul,
      sub_add_cancel, erase]
  have h := ha.mul_mul_conjTranspose_same (adjugate i c)
  rw [adjugate_herm] at h
  have hzero := congrArg (fun B : Op (n+1) => star x ⬝ᵥ (B *ᵥ x)) hs
  rw [add_mulVec, dotProduct_add, smul_mulVec (2 : ℂ), hx, smul_zero,
    dotProduct_zero] at hzero
  have hw := ((add_eq_zero_iff_of_nonneg ((dep_pos i h).dotProduct_mulVec_nonneg x)
    (((dep_pos i ha).smul (Complex.zero_le_real.mpr hc.le)).dotProduct_mulVec_nonneg x)).mp
      hzero).2
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at hw
  have hu := (mul_eq_zero.mp hw).resolve_left (Complex.zero_lt_real.mpr hc).ne'
  rw [dep, sum_mulVec, dotProduct_sum] at hu
  have hnonneg (q : Fin 4) (_ : q ∈ (Finset.univ : Finset (Fin 4))) :
      0 ≤ star x ⬝ᵥ ((gate i q * A * gate i q) *ᵥ x) := by
    have hq := ha.mul_mul_conjTranspose_same (gate i q)
    rw [gate_herm] at hq
    exact hq.dotProduct_mulVec_nonneg x
  have hp := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hu p (Finset.mem_univ p)
  apply dotProduct_star_self_eq_zero.mp
  rw [star_mulVec, ha.isHermitian.eq, ← dotProduct_mulVec, mulVec_mulVec, hsq,
    star_mulVec, gate_herm, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
  exact hp

/-- Nullity on the full register. -/
lemma pair_kernel_dim (hi : Detects i P c) (hc : 0 < gap c)
    (ht : P.trace = (K : ℂ)) (j : Fin (n+1)) (d : Axis) :
    16 * K ≤ 3 * Fintype.card (QubitIdx (n+1)) +
      Module.finrank ℂ (LinearMap.ker (erase j d (missing i P c)).mulVecLin) := by
  have hdim := hi.missing_dim hc ht
  have hr : imageDim (erase j d (missing i P c)) ≤ 4 * imageDim (missing i P c) :=
    dep_rank_bound j _ _
  have hnull := LinearMap.finrank_range_add_finrank_ker
    (erase j d (missing i P c)).mulVecLin
  rw [Module.finrank_pi] at hnull
  unfold imageDim at *
  omega

/-- A single space works in both orders, including all Pauli translates. -/
theorem common_pair_space (h : i ≠ j) (hi : Detects i P c) (hj : Detects j P d)
    (hc : 0 < gap c) (he : gap c = gap d) (ht : P.trace = (K : ℂ)) :
    ∃ S : Submodule ℂ (QubitIdx (n+1) → ℂ),
      16 * K ≤ 3 * Fintype.card (QubitIdx (n+1)) + Module.finrank ℂ S ∧
      ∀ x ∈ S, ∀ p : Fin 4,
        missing i P c *ᵥ (gate j p *ᵥ x) = 0 ∧ missing j P d *ᵥ (gate i p *ᵥ x) = 0 := by
  have hd : 0 < gap d := he ▸ hc
  refine ⟨_, pair_kernel_dim hi hc ht j d, ?_⟩
  intro x hx p
  rw [LinearMap.mem_ker, mulVecLin_apply] at hx
  refine ⟨erase_kernel_pauli (hi.missing_pos hc) (hi.missing_proj hc) hd hx p, ?_⟩
  rw [equal_erased_missing h hc he] at hx
  exact erase_kernel_pauli (hj.missing_pos hd) (hj.missing_proj hd) hc hx p

end A49
end
