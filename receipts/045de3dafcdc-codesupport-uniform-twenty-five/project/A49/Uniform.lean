import OqpA49.PauliAlgebra
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Matrix.PosDef

/-!
# Weighted erasure on a single qubit

The four conjugations are left unnormalized. Everything is kept on the
original Hilbert space to compare erasures at different sites.
-/

noncomputable section
namespace A49
open OqpA49
open scoped Matrix BigOperators ComplexOrder

abbrev Op (n : ℕ) := Matrix (QubitIdx n) (QubitIdx n) ℂ

variable {ι : Type*} [Fintype ι]

/-- The rank, in its range formulation. -/
def imageDim (A : Matrix ι ι ℂ) : ℕ :=
  Module.finrank ℂ (LinearMap.range A.mulVecLin)

lemma dim_mul_left (A B : Matrix ι ι ℂ) : imageDim (A * B) ≤ imageDim A := by
  rw [imageDim, imageDim, Matrix.mulVecLin_mul]
  exact Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)

lemma dim_mul_right (A B : Matrix ι ι ℂ) : imageDim (A * B) ≤ imageDim B := by
  rw [imageDim, imageDim, Matrix.mulVecLin_mul, LinearMap.range_comp]
  exact Submodule.finrank_map_le _ _

lemma dim_posDef [DecidableEq ι] {A : Matrix ι ι ℂ} (h : A.PosDef) :
    Fintype.card ι ≤ imageDim A := by
  obtain ⟨U, rfl⟩ := h.isUnit
  have h' := dim_mul_left (U : Matrix ι ι ℂ) (↑(U⁻¹))
  rw [Units.mul_inv, imageDim, Matrix.mulVecLin_one, LinearMap.range_id,
      finrank_top, Module.finrank_pi] at h'
  exact h'

lemma rank_add_bound (A B : Matrix ι ι ℂ) :
    imageDim (A + B) ≤ imageDim A + imageDim B := by
  rw [imageDim, imageDim, imageDim, Matrix.mulVecLin_add]
  refine le_trans (Submodule.finrank_mono
    (t := LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin) ?_)
    (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rintro _ ⟨x, rfl⟩
  exact Submodule.mem_sup.mpr ⟨_, ⟨x, rfl⟩, _, ⟨x, rfl⟩, rfl⟩

lemma projection_trace_eq_rank [DecidableEq ι] {A : Matrix ι ι ℂ} (ha : A * A = A) :
    A.trace = (imageDim A : ℂ) := by
  have hi : IsIdempotentElem A.toLin' := by
    change A.toLin'.comp A.toLin' = A.toLin'
    rw [← Matrix.toLin'_mul, ha]
  rw [← Matrix.trace_toLin'_eq, (LinearMap.IsIdempotentElem.isProj_range _ hi).trace]
  rfl

lemma rank_sum_four (f : Fin 4 → Matrix ι ι ℂ) (d : ℕ)
    (h : ∀ p, imageDim (f p) ≤ d) : imageDim (∑ p, f p) ≤ 4 * d := by
  rw [Fin.sum_univ_four]
  calc
    _ ≤ (imageDim (f 0) + imageDim (f 1)) + imageDim (f 2) + imageDim (f 3) := by
      refine (rank_add_bound _ _).trans (Nat.add_le_add_right ?_ _)
      refine (rank_add_bound _ _).trans (Nat.add_le_add_right ?_ _)
      exact rank_add_bound _ _
    _ ≤ _ := by have := h 0; have := h 1; have := h 2; have := h 3; omega

variable {n : ℕ}
def gate (i : Fin (n+1)) (p : Fin 4) : Op (n+1) :=
  pauliMat (singleAt i p)

def dep (i : Fin (n+1)) (A : Op (n+1)) : Op (n+1) :=
  ∑ p : Fin 4, gate i p * A * gate i p

lemma gate_herm (i : Fin (n+1)) (p : Fin 4) : (gate i p)ᴴ = gate i p :=
  (pauliMat_hermitian _).eq

lemma gate_sq (i : Fin (n+1)) (p : Fin 4) : gate i p * gate i p = 1 :=
  pauliMat_mul_self _

lemma gates_comm {i j : Fin (n+1)} (h : i ≠ j) (p q : Fin 4) :
    gate i p * gate j q = gate j q * gate i p := by
  have hs : commSign (singleAt i p) (singleAt j q) = 1 := by
    apply Finset.prod_eq_one
    intro k _
    by_cases hk : k = i
    · subst k
      simp [singleAt, commSign1, h]
    · simp [singleAt, commSign1, hk]
  rw [gate, gate, pauliMat_comm, hs, Int.cast_one, one_smul]

lemma dep_comm (i : Fin (n+1)) (p : Fin 4) (A : Op (n+1)) :
    dep i A * gate i p = gate i p * dep i A := by
  change (∑ q : Fin 4, pauliMat (singleAt i q) * A * pauliMat (singleAt i q)) *
      pauliMat (singleAt i p) = pauliMat (singleAt i p) *
      (∑ q : Fin 4, pauliMat (singleAt i q) * A * pauliMat (singleAt i q))
  rw [depolarize_eq_tensorId_partialTrace]
  exact tensorId_comm_singleAt i p _

lemma dep_trace (i : Fin (n+1)) (A : Op (n+1)) :
    (dep i A).trace = 4 * A.trace := by
  simp only [dep, Matrix.trace_sum]
  have h : ∀ p, (gate i p * A * gate i p).trace = A.trace := by
    intro p
    rw [Matrix.trace_mul_cycle, gate_sq, Matrix.one_mul]
  simp [h]

lemma dep_dual (i : Fin (n+1)) (A B : Op (n+1)) :
    (dep i A * B).trace = (A * dep i B).trace := by
  simp only [dep, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (gate i p), Matrix.mul_assoc, Matrix.mul_assoc]

lemma dep_sub (i : Fin (n+1)) (A B : Op (n+1)) :
    dep i (A - B) = dep i A - dep i B := by
  simp only [dep, mul_sub, sub_mul, Finset.sum_sub_distrib]

lemma dep_smul (i : Fin (n+1)) (c : ℂ) (A : Op (n+1)) :
    dep i (c • A) = c • dep i A := by
  simp only [dep, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

lemma dep_one (i : Fin (n+1)) : dep i 1 = (4 : ℂ) • 1 := by
  simp only [dep, Matrix.mul_one, gate_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  exact_mod_cast (Nat.cast_smul_eq_nsmul ℂ 4 (1 : Op (n+1))).symm

lemma dep_pos (i : Fin (n+1)) {A : Op (n+1)} (hA : A.PosSemidef) :
    (dep i A).PosSemidef := by
  have h : ∀ p, (gate i p * A * gate i p).PosSemidef := fun p => by
    simpa only [gate_herm] using hA.mul_mul_conjTranspose_same (gate i p)
  rw [dep, Fin.sum_univ_four]
  exact (((h 0).add (h 1)).add (h 2)).add (h 3)

lemma dep_move (i : Fin (n+1)) (A B : Op (n+1))
    (h : ∀ X, dep i X * B = B * dep i X) :
    dep i (A * B) = dep i (B * A) := by
  rw [Matrix.ext_iff_trace_mul_right]
  intro X
  rw [dep_dual, dep_dual, Matrix.mul_assoc A B, ← h, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]

lemma dep_left (i : Fin (n+1)) (A B : Op (n+1))
    (h : ∀ p, gate i p * B = B * gate i p) :
    dep i (B * A) = B * dep i A := by
  simp only [dep, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [← Matrix.mul_assoc, h]

lemma dep_rank_bound (i : Fin (n+1)) (B A : Op (n+1)) :
    imageDim (dep i (B * A)) ≤ 4 * imageDim A := by
  apply rank_sum_four
  intro p
  exact (dim_mul_left _ _).trans
    ((dim_mul_right _ _).trans (dim_mul_right _ _))

lemma dep_twice {i j : Fin (n+1)} (h : i ≠ j) (A : Op (n+1)) :
    dep i (dep j A) = dep j (dep i A) := by
  simp only [dep, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
  calc
    gate i p * (gate j q * A * gate j q) * gate i p =
        (gate i p * gate j q) * A * (gate j q * gate i p) := by
          simp only [Matrix.mul_assoc]
    _ = gate j q * (gate i p * A * gate i p) * gate j q := by
          rw [gates_comm h p q, gates_comm h.symm q p]
          simp only [Matrix.mul_assoc, gates_comm h p q]

end A49
end

/-!
# Erasure weighted by the adjugate of the one-qubit marginal

If the local Bloch vector is c, put B = 1 - c·σ. The map
A ↦ dep i (B A) is positive. Its outputs commute with local gates at i.
Weighted erasures of distinct sites commute.
-/
noncomputable section
namespace A49
open OqpA49
open scoped Matrix BigOperators ComplexOrder

variable {n : ℕ}

abbrev Axis := Fin 3 → ℝ

def bias (i : Fin (n+1)) (c : Axis) : Op (n+1) :=
  ∑ p : Fin 3, (c p : ℂ) • gate i p.succ

def gap (c : Axis) : ℝ := 1 - ∑ p, (c p)^2

def adjugate (i : Fin (n+1)) (c : Axis) : Op (n+1) := 1 - bias i c

def erase (i : Fin (n+1)) (c : Axis) (A : Op (n+1)) :=
  dep i (adjugate i c * A)

lemma gates_same (i : Fin (n+1)) (p q : Fin 4) :
    gate i p * gate i q = (commSign1 p q : ℂ) • (gate i q * gate i p) := by
  have h : commSign (singleAt i p) (singleAt i q) = commSign1 p q := by
    unfold commSign
    rw [Fin.prod_univ_succAbove _ i]
    have hrest : (∏ j : Fin n, commSign1 (singleAt i p (i.succAbove j))
        (singleAt i q (i.succAbove j))) = 1 := by
      apply Finset.prod_eq_one
      intro j _
      simp [singleAt, Fin.succAbove_ne, commSign1]
    rw [hrest, mul_one]
    simp [singleAt]
  rw [gate, gate, pauliMat_comm, h]

lemma gate_zero (i : Fin (n+1)) : gate i 0 = 1 := by
  have h : singleAt i 0 = 0 := by
    funext j
    by_cases hj : j = i <;> simp [singleAt, hj]
  rw [gate, h, pauliMat_zero]

lemma dep_gate (i : Fin (n+1)) (p : Fin 3) : dep i (gate i p.succ) = 0 := by
  have he (q : Fin 4) : gate i q * gate i p.succ * gate i q =
      (commSign1 q p.succ : ℂ) • gate i p.succ := by
    rw [gates_same i q p.succ, Matrix.smul_mul, Matrix.mul_assoc, gate_sq, Matrix.mul_one]
  have hs : (∑ q : Fin 4, commSign1 q p.succ) = 0 := by fin_cases p <;> decide
  simp only [dep, he, ← Finset.sum_smul, ← Int.cast_sum, hs, Int.cast_zero, zero_smul]

lemma bias_sq (i : Fin (n+1)) (c : Axis) :
    bias i c * bias i c = ((∑ p : Fin 3, (c p)^2 : ℝ) : ℂ) • 1 := by
  have h12 : gate i 1 * gate i 2 = -(gate i 2 * gate i 1) := by
    rw [gates_same i 1 2, show commSign1 1 2 = -1 from rfl]
    simp
  have h13 : gate i 1 * gate i 3 = -(gate i 3 * gate i 1) := by
    rw [gates_same i 1 3, show commSign1 1 3 = -1 from rfl]
    simp
  have h23 : gate i 2 * gate i 3 = -(gate i 3 * gate i 2) := by
    rw [gates_same i 2 3, show commSign1 2 3 = -1 from rfl]
    simp
  simp only [bias, Fin.sum_univ_three, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (2 : Fin 3).succ = (3 : Fin 4) from rfl,
    add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, gate_sq,
    h12, h13, h23, Complex.ofReal_add, Complex.ofReal_pow]
  module

lemma adjugate_sq (i : Fin (n+1)) (c : Axis) :
    adjugate i c * adjugate i c = (2 : ℂ) • adjugate i c - (gap c : ℂ) • 1 := by
  simp only [adjugate, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one,
    bias_sq, gap, Complex.ofReal_sub, Complex.ofReal_one]
  module

lemma adjugate_herm (i : Fin (n+1)) (c : Axis) : (adjugate i c)ᴴ = adjugate i c := by
  simp only [adjugate, bias, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, gate_herm, Complex.star_def,
    Complex.conj_ofReal]

lemma adjugate_comm (i : Fin (n+1)) (c : Axis) (A : Op (n+1))
    (h : ∀ p, A * gate i p = gate i p * A) :
    A * adjugate i c = adjugate i c * A := by
  simp only [adjugate, bias, mul_sub, sub_mul, Matrix.mul_one, Matrix.one_mul,
    Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, h]

lemma dep_adj (i : Fin (n+1)) (c : Axis) : dep i (adjugate i c) = (4 : ℂ) • 1 := by
  rw [adjugate, dep_sub, dep_one]
  have h : dep i (bias i c) = 0 := by
    simp only [bias, Fin.sum_univ_three, dep, mul_add, add_mul, Finset.sum_add_distrib,
      Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum]
    have he := dep_gate i
    unfold dep at he
    simp only [he, smul_zero, add_zero]
  rw [h, sub_zero]

lemma erase_one (i : Fin (n+1)) (c : Axis) : erase i c 1 = (4 : ℂ) • 1 := by
  rw [erase, Matrix.mul_one, dep_adj]

lemma erase_sub (i : Fin (n+1)) (c : Axis) (A B : Op (n+1)) :
    erase i c (A-B) = erase i c A - erase i c B := by
  simp only [erase, mul_sub, dep_sub]

lemma erase_smul (i : Fin (n+1)) (c : Axis) (z : ℂ) (A : Op (n+1)) :
    erase i c (z • A) = z • erase i c A := by
  simp only [erase, Matrix.mul_smul, dep_smul]

lemma erase_pos (i : Fin (n+1)) {c : Axis} (hc : 0 ≤ gap c)
    {A : Op (n+1)} (ha : A.PosSemidef) : (erase i c A).PosSemidef := by
  have hmove : ∀ X, dep i X * adjugate i c = adjugate i c * dep i X :=
    fun X => adjugate_comm i c _ (fun p => dep_comm i p X)
  have hs : dep i (adjugate i c * A * adjugate i c) =
      (2 : ℂ) • erase i c A - (gap c : ℂ) • dep i A := by
    rw [dep_move i _ _ hmove, ← Matrix.mul_assoc, adjugate_sq, sub_mul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, dep_sub, dep_smul, dep_smul, erase]
  have h := ha.mul_mul_conjTranspose_same (adjugate i c)
  rw [adjugate_herm] at h
  have h' := (dep_pos i h).add ((dep_pos i ha).smul (Complex.zero_le_real.mpr hc))
  rw [hs, sub_add_cancel] at h'
  have hhalf : (0 : ℂ) ≤ (2 : ℂ)⁻¹ := by
    simp
  have h'' := h'.smul hhalf
  rwa [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul] at h''

lemma erase_commute {i j : Fin (n+1)} (h : i ≠ j) (c d : Axis) (A : Op (n+1)) :
    erase i c (erase j d A) = erase j d (erase i c A) := by
  have hi (p) : gate j p * adjugate i c = adjugate i c * gate j p :=
    adjugate_comm i c _ (gates_comm h.symm p)
  have hj (p) : gate i p * adjugate j d = adjugate j d * gate i p :=
    adjugate_comm j d _ (gates_comm h p)
  have hij : adjugate i c * adjugate j d = adjugate j d * adjugate i c :=
    adjugate_comm j d _ (fun p => (hi p).symm)
  simp only [erase]
  rw [← dep_left j _ _ hi, ← dep_left i (adjugate i c * A) _ hj,
    dep_twice h, ← Matrix.mul_assoc, hij, Matrix.mul_assoc]

end A49
end

/-!
# The weighted image of a code projector

For a code P with gap g at site i, the weighted erasure F satisfies
F² = g F and tr F = 4 K g. For g > 0 this gives a projection of rank 4 K.
-/
noncomputable section
namespace A49
open OqpA49
open scoped Matrix BigOperators ComplexOrder

variable {n K : ℕ} {P : Op (n+1)}

def response (P : Op (n+1)) (K : ℕ) (i : Fin (n+1)) : Axis :=
  fun p => pauliCoeff P (weight1Pauli i p) / (K : ℝ)

lemma gap_response (P : Op (n+1)) (K : ℕ) (i : Fin (n+1)) :
    gap (response P K i) = 1 - blochNormSq P K i := rfl

structure Detects (i : Fin (n+1)) (P : Op (n+1)) (c : Axis) : Prop where
  herm : P.IsHermitian
  proj : P * P = P
  compression : ∀ p : Fin 3, P * gate i p.succ * P = (c p : ℂ) • P

lemma code_detects (hP : IsQuantumCode (n+1) K P) (hK : K ≠ 0) (i : Fin (n+1)) :
    Detects i P (response P K i) := by
  refine ⟨hP.hermitian, hP.idempotent, ?_⟩
  intro p
  obtain ⟨c,hc⟩ := hP.kl _ (pauliWeight_weight1Pauli i p)
  change P * pauliMat (weight1Pauli i p) * P = _
  rw [hc]
  have ht := congrArg Matrix.trace hc
  rw [Matrix.trace_mul_cycle, hP.idempotent, trace_mul_pauliMat_eq_coe hP.hermitian,
    Matrix.trace_smul, hP.trace_eq, smul_eq_mul] at ht
  have hr : (response P K i p : ℂ) = c := by
    simp only [response, Complex.ofReal_div, Complex.ofReal_natCast, ht]
    exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hK)
  rw [hr]

variable {i : Fin (n+1)} {c : Axis}

lemma Detects.dep_mul (h : Detects i P c) :
    dep i P * P = (1 + bias i c) * P := by
  rw [dep, Finset.sum_mul, Fin.sum_univ_succ, gate_zero, Matrix.one_mul,
    Matrix.mul_one, h.proj, add_mul, Matrix.one_mul, bias, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.mul_assoc (gate i p.succ * P), Matrix.mul_assoc, ← Matrix.mul_assoc P,
    h.compression p, Matrix.mul_smul, Matrix.smul_mul]

lemma Detects.bias_mul (h : Detects i P c) :
    P * bias i c * P = ((∑ p, (c p)^2 : ℝ) : ℂ) • P := by
  simp only [bias, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    h.compression, smul_smul, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_smul, pow_two]

lemma Detects.trace_erase (h : Detects i P c) :
    (erase i c P).trace = 4 * ((gap c : ℂ) * P.trace) := by
  have hb : (bias i c * P).trace = ((∑ p, (c p)^2 : ℝ) : ℂ) * P.trace := by
    have ht := congrArg Matrix.trace h.bias_mul
    rw [Matrix.trace_mul_cycle, h.proj, Matrix.trace_mul_comm, Matrix.trace_smul, smul_eq_mul] at ht
    exact ht
  rw [erase, dep_trace, adjugate, sub_mul, Matrix.one_mul, Matrix.trace_sub, hb, gap,
    Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul]

lemma Detects.formula (h : Detects i P c) :
    erase i c P = ((2 : ℂ) • (1 : Op (n+1)) - dep i P) * dep i P := by
  have he : adjugate i c * P = ((2 : ℂ) • (1 : Op (n+1)) - dep i P) * P := by
    rw [adjugate, sub_mul, sub_mul, h.dep_mul, Matrix.smul_mul, add_mul, Matrix.one_mul]
    module
  rw [erase, he]
  apply dep_left
  intro p
  rw [mul_sub, sub_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul,
    dep_comm]

lemma Detects.erase_mul (h : Detects i P c) :
    erase i c P * P = (gap c : ℂ) • P := by
  have hcomm : dep i P * bias i c = bias i c * dep i P := by
    simp only [bias, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, dep_comm]
  have hcomm' : dep i P * (1 + bias i c) = (1 + bias i c) * dep i P := by
    rw [mul_add, add_mul, Matrix.mul_one, Matrix.one_mul, hcomm]
  calc
    erase i c P * P = ((2 : ℂ) • 1 - dep i P) * ((1 + bias i c) * P) := by
        rw [h.formula, Matrix.mul_assoc, h.dep_mul]
    _ = ((2 : ℂ) • (1 + bias i c) - (1 + bias i c) * (1 + bias i c)) * P := by
        rw [← Matrix.mul_assoc, sub_mul, Matrix.smul_mul, Matrix.one_mul, hcomm',
          sub_mul, sub_mul, Matrix.mul_assoc (1 + bias i c), h.dep_mul, Matrix.mul_assoc]
    _ = (gap c : ℂ) • P := by
        simp only [mul_add, add_mul, Matrix.one_mul, Matrix.mul_one, bias_sq, gap,
          Complex.ofReal_sub, Complex.ofReal_one, sub_mul, Matrix.smul_mul]
        module

lemma Detects.erase_sq (h : Detects i P c) :
    erase i c P * erase i c P = (gap c : ℂ) • erase i c P := by
  have hc (p : Fin 4) : gate i p * erase i c P = erase i c P * gate i p :=
    (dep_comm _ _ _).symm
  have hb := adjugate_comm i c (erase i c P) (fun p => (hc p).symm)
  calc
    erase i c P * erase i c P = dep i (erase i c P * (adjugate i c * P)) :=
      (dep_left _ _ _ hc).symm
    _ = (gap c : ℂ) • erase i c P := by
      rw [← Matrix.mul_assoc, hb, Matrix.mul_assoc, h.erase_mul, Matrix.mul_smul,
        dep_smul]
      rfl

def missing (i : Fin (n+1)) (P : Op (n+1)) (c : Axis) : Op (n+1) :=
  1 - (gap c : ℂ)⁻¹ • erase i c P

lemma Detects.missing_proj (h : Detects i P c) (hg : 0 < gap c) :
    missing i P c * missing i P c = missing i P c := by
  have hne := (Complex.zero_lt_real.mpr hg).ne'
  rw [missing, sub_mul, Matrix.one_mul, mul_sub, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, h.erase_sq, smul_smul, smul_smul]
  field_simp
  module

lemma Detects.missing_pos (h : Detects i P c) (hg : 0 < gap c) :
    (missing i P c).PosSemidef := by
  have hP := Matrix.posSemidef_self_mul_conjTranspose P
  rw [h.herm.eq, h.proj] at hP
  have he := (erase_pos i hg.le hP).isHermitian
  have hm : (missing i P c)ᴴ = missing i P c := by
    simp [missing, Matrix.conjTranspose_smul, he.eq]
  have hp := Matrix.posSemidef_self_mul_conjTranspose (missing i P c)
  rwa [hm, h.missing_proj hg] at hp

lemma Detects.missing_dim (h : Detects i P c) (hg : 0 < gap c) (ht : P.trace = (K : ℂ)) :
    imageDim (missing i P c) + 4 * K = Fintype.card (QubitIdx (n+1)) := by
  have hne := (Complex.zero_lt_real.mpr hg).ne'
  have hm := projection_trace_eq_rank (h.missing_proj hg)
  have htr : (missing i P c).trace = (Fintype.card (QubitIdx (n+1)) : ℂ) - 4 * (K : ℂ) := by
    rw [missing, Matrix.trace_sub, Matrix.trace_one, Matrix.trace_smul, smul_eq_mul,
      h.trace_erase, ht]
    field_simp
  rw [htr] at hm
  exact_mod_cast (eq_sub_iff_add_eq.mp hm.symm)

end A49
end

/-!
# Equal local Bloch lengths above three quarters of the Singleton bound

For two distinct sites i and j, both orders of weighted erasure give the
same operator. Subtracting that operator from the scalar 4 gᵢ gives
gᵢ times the j-erasure of the i-complement. This is positive semidefinite
and has rank at most 4 (D - 4 K), strictly less than D when 16 K > 3 D.
Thus 4 gᵢ is its comparison operator's top eigenvalue. Reversing i and j
forces gᵢ = gⱼ. The proof uses positive definiteness of a strict shift
in place of eigenvalue computations.
-/
noncomputable section
namespace A49
open OqpA49
open scoped Matrix BigOperators ComplexOrder

variable {n K : ℕ} {P : Op (n+1)} {i j : Fin (n+1)} {c d : Axis}

lemma erase_missing (hg : 0 < gap c) (P : Op (n+1)) (i j : Fin (n+1)) (d : Axis) :
    (gap c : ℂ) • erase j d (missing i P c) =
      ((gap c : ℂ) * 4) • (1 : Op (n+1)) - erase j d (erase i c P) := by
  have hn := (Complex.zero_lt_real.mpr hg).ne'
  rw [missing, erase_sub, erase_one, erase_smul, smul_sub, smul_smul,
    smul_smul, mul_inv_cancel₀ hn, one_smul]

lemma strict_gap_full_rank (h : i ≠ j) (hj : Detects j P d)
    (hd : 0 < gap d) (hcd : gap d < gap c) :
    Fintype.card (QubitIdx (n+1)) ≤ imageDim (erase j d (missing i P c)) := by
  have hc := hd.trans hcd
  have hs := erase_pos i hc.le (hj.missing_pos hd)
  have he : (gap c : ℂ) • erase j d (missing i P c) =
      (((4 * (gap c - gap d) : ℝ) : ℂ)) • (1 : Op (n+1)) +
      (gap d : ℂ) • erase i c (missing j P d) := by
    rw [erase_missing hc, erase_missing hd, erase_commute h,
      Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_ofNat]
    module
  have hk : 0 < 4 * (gap c - gap d) := mul_pos (by norm_num) (sub_pos.mpr hcd)
  have hpos : ((gap c : ℂ) • erase j d (missing i P c)).PosDef := by
    rw [he]
    exact (Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr hk)).add_posSemidef
      (hs.smul (Complex.zero_le_real.mpr hd.le))
  have hinv : (0 : ℂ) < (gap c : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.zero_lt_real]
    exact inv_pos.mpr hc
  have hp := hpos.smul hinv
  rw [smul_smul, inv_mul_cancel₀ (Complex.zero_lt_real.mpr hc).ne', one_smul] at hp
  exact dim_posDef hp

lemma gap_le_of_large (h : i ≠ j) (hi : Detects i P c) (hj : Detects j P d)
    (ht : P.trace = (K : ℂ)) (hd : 0 < gap d)
    (hl : 3 * Fintype.card (QubitIdx (n+1)) < 16 * K) : gap c ≤ gap d := by
  by_contra! hgt
  have hfull := strict_gap_full_rank h hj hd hgt
  have hdim := hi.missing_dim (hd.trans hgt) ht
  have hr : imageDim (erase j d (missing i P c)) ≤ 4 * imageDim (missing i P c) :=
    dep_rank_bound j _ _
  omega

/-- Any two sites with nonsingular marginals have equal squared Bloch
lengths in a code above three quarters of the Singleton bound. -/
theorem equal_bloch_of_large (hP : IsQuantumCode (n+1) K P)
    (hl : 3 * Fintype.card (QubitIdx (n+1)) < 16 * K)
    (hi : blochNormSq P K i < 1) (hj : blochNormSq P K j < 1) :
    blochNormSq P K i = blochNormSq P K j := by
  by_cases hij : i = j
  · rw [hij]
  have hK : K ≠ 0 := by omega
  have hci := code_detects hP hK i
  have hcj := code_detects hP hK j
  have hgi : 0 < gap (response P K i) := sub_pos.mpr hi
  have hgj : 0 < gap (response P K j) := sub_pos.mpr hj
  have hgap := le_antisymm (gap_le_of_large hij hci hcj hP.trace_eq hgj hl)
    (gap_le_of_large (Ne.symm hij) hcj hci hP.trace_eq hgi hl)
  rw [gap_response, gap_response] at hgap
  exact sub_right_inj.mp hgap

/-- The two erasures of the missing spaces agree after matching the gaps. -/
theorem equal_erased_missing (h : i ≠ j) (hg : 0 < gap c) (he : gap c = gap d) :
    erase j d (missing i P c) = erase i c (missing j P d) := by
  have hd : 0 < gap d := he ▸ hg
  apply smul_right_injective _ (Complex.zero_lt_real.mpr hg).ne'
  dsimp only
  rw [erase_missing hg, he, erase_missing hd, erase_commute h]

end A49
end

/-!
# Removing the local nonsingularity assumption

The identity (B P)ᴴ (B P) = g P gives nonnegativity of the gap, and
if it vanishes, the weighted erasure is zero. In that case all gaps
must vanish above the same threshold.
-/

noncomputable section
namespace A49
open OqpA49
open scoped Matrix BigOperators ComplexOrder

variable {n K : ℕ} {P : Op (n+1)} {i j : Fin (n+1)} {c d : Axis}

lemma Detects.adj_mul (h : Detects i P c) :
    P * adjugate i c * P = (gap c : ℂ) • P := by
  rw [adjugate, mul_sub, Matrix.mul_one, sub_mul, h.proj, h.bias_mul, gap,
    Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]

lemma Detects.adj_norm (h : Detects i P c) :
    (adjugate i c * P)ᴴ * (adjugate i c * P) = (gap c : ℂ) • P := by
  rw [Matrix.conjTranspose_mul, h.herm.eq, adjugate_herm,
    ← Matrix.mul_assoc, Matrix.mul_assoc P, adjugate_sq, mul_sub, sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, h.adj_mul, h.proj, two_smul, add_sub_cancel_right]

lemma Detects.gap_nonneg (h : Detects i P c) (ht : P.trace = (K : ℂ)) (hk : 0 < K) :
    0 ≤ gap c := by
  have hp := (Matrix.posSemidef_conjTranspose_mul_self (adjugate i c * P)).trace_nonneg
  rw [h.adj_norm, Matrix.trace_smul, ht, smul_eq_mul, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, Complex.zero_le_real] at hp
  exact nonneg_of_mul_nonneg_left hp (Nat.cast_pos.mpr hk)

lemma Detects.erase_of_gap_zero (h : Detects i P c) (hz : gap c = 0) :
    erase i c P = 0 := by
  have ha : adjugate i c * P = 0 := by
    apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    rw [h.adj_norm, hz, Complex.ofReal_zero, zero_smul, Matrix.trace_zero]
  simp [erase, ha, dep]

lemma gap_le_any (h : i ≠ j) (hi : Detects i P c) (hj : Detects j P d)
    (ht : P.trace = (K : ℂ))
    (hl : 3 * Fintype.card (QubitIdx (n+1)) < 16 * K) : gap c ≤ gap d := by
  rcases (hj.gap_nonneg ht (by omega)).eq_or_lt with hd|hd
  · by_contra! hgt
    have hc : 0 < gap c := hd.symm ▸ hgt
    have he : erase j d (missing i P c) = (4 : ℂ) • 1 := by
      rw [missing, erase_sub, erase_one, erase_smul, erase_commute h.symm,
        hj.erase_of_gap_zero hd.symm]
      simp [erase, dep]
    have hp : (erase j d (missing i P c)).PosDef := by
      rw [he]
      exact Matrix.PosDef.one.smul (by norm_num : (0 : ℂ) < 4)
    have hfull := dim_posDef hp
    have hdim := hi.missing_dim hc ht
    have hr : imageDim (erase j d (missing i P c)) ≤ 4 * imageDim (missing i P c) :=
      dep_rank_bound j _ _
    omega
  · exact gap_le_of_large h hi hj ht hd hl

/-- Equal single-qubit spectra hold without purity or any symmetry assumption. -/
theorem uniform_bloch (hP : IsQuantumCode (n+1) K P)
    (hl : 3 * Fintype.card (QubitIdx (n+1)) < 16 * K) (i j : Fin (n+1)) :
    blochNormSq P K i = blochNormSq P K j := by
  by_cases h : i = j
  · rw [h]
  have hK : K ≠ 0 := by omega
  have hi := code_detects hP hK i
  have hj := code_detects hP hK j
  have hg := le_antisymm (gap_le_any h hi hj hP.trace_eq hl)
    (gap_le_any (Ne.symm h) hj hi hP.trace_eq hl)
  rw [gap_response, gap_response] at hg
  exact sub_right_inj.mp hg

theorem uniform_seven {Q : Op 7} (hq : IsQuantumCode 7 K Q) (hl : 25 ≤ K)
    (i j : Fin 7) : blochNormSq Q K i = blochNormSq Q K j := by
  exact uniform_bloch (n := 6) hq (by simp [QubitIdx]; omega) i j

theorem uniform_twenty_five {Q : Op 7} (hq : IsQuantumCode 7 25 Q)
    (i j : Fin 7) : blochNormSq Q 25 i = blochNormSq Q 25 j :=
  uniform_seven hq le_rfl i j

end A49
end
