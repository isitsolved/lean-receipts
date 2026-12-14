import RieszOrder8Trace

/-! §7. The first trace of a genuine side is nonzero and has size
at most 2N. Combining this with the fiber divisibility bounds the
support period r by 4 log(2N), quantitatively. -/
noncomputable section
open Polynomial Trinomial.WildBlock
namespace Trinomial.FiniteApplication

variable {p H E L N k r : ℕ} {s : ℤ} {A : ℤ[X]}

lemma first_trace_period_log (h : (p,s,N,k) ∈ remaining) (ha : Side p s N k A)
    (hu : (A.eval 1).natAbs = 1) (hnd : ¬ N ∣ 2*k)
    (hd : (p:ℤ)^((H*r+1)/2) ∣ sint A 1) :
    (r:ℝ)*Real.log ((p:ℝ)^H) ≤ 2*Real.log (2*(N:ℝ)) := by
  have hp : p.Prime := h.1
  have hp0 : 0 < p := hp.pos
  have hn : sint A 1 ≠ 0 := by
    intro he
    apply trace_nonzero h ha hu hnd
    rw [sint_eq ha.monic,he,Int.cast_zero]
  have hs : ‖powerTrace (cpoly A).roots 1‖ ≤ N*(2:ℝ) := by
    apply moment_bound ha _ (by norm_num)
    intro z hz
    simpa using (open_annulus h (side_eq ha hz)).2.le
  rw [sint_eq ha.monic,Complex.norm_intCast] at hs
  have ht : |sint A 1| ≤ (N:ℤ)*2 := by exact_mod_cast hs
  rw [← Nat.cast_pow,Int.natCast_dvd] at hd
  have hpow : p^((H*r+1)/2) ≤ 2*N := by
    apply (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hd).trans
    rw [mul_comm]
    rw [← Int.natCast_natAbs] at ht
    exact_mod_cast ht
  have hlog := Real.log_le_log (by positivity : 0 < (p:ℝ)^((H*r+1)/2))
    (show (p:ℝ)^((H*r+1)/2) ≤ 2*(N:ℝ) by exact_mod_cast hpow)
  rw [Real.log_pow] at hlog ⊢
  have hb : (H:ℝ)*r ≤ 2*(((H*r+1)/2:ℕ):ℝ) := by
    exact_mod_cast (show H*r ≤ 2*((H*r+1)/2) by omega)
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p from hp.pos)
  linarith [mul_le_mul_of_nonneg_right hb (Real.log_nonneg hp1)]

variable {F : Type*} [Field F] (v : AddValuation F (WithTop ℚ))
  [CharZero F] [TopologicalSpace F] {I : Finset F} {ω : F}

theorem fiber_period_bound (h : (p,s,N,k) ∈ remaining) (ha : Side p s N k A)
    (hu : (A.eval 1).natAbs = 1) (hnd : ¬ N ∣ 2*k)
    (hv : v p = 1) (hh : 0 < H) (hl : ¬p ∣ L) (hlpos : 0 < L)
    (hc : ∀ b : ℕ, IsClosed {x : F | ↑(b:ℚ) ≤ v x})
    (hz : ∀ ζ ∈ I, ζ^L = -(s:F)) (hr : 0 < r)
    (hw : IsPrimitiveRoot ω r) (hω : ∀ ζ ∈ I, ω*ζ ∈ I)
    (he : TraceExpansion A p H E L 1 I (blockCoefficient F L)) :
    (r:ℝ) ≤ 4 * Real.log (2*(N:ℝ)) := by
  have hd := fiber_trace_divides v h.1 hv hh h.2.1 hl hlpos (hc _) hz hr hw hω he.1
  have hlog := first_trace_period_log h ha hu hnd hd
  have hp2 : 2 ≤ p := (show Nat.Prime p from h.1).two_le
  have hp : 2 ≤ (p:ℝ)^H := by
    exact_mod_cast (hp2.trans (Nat.le_self_pow hh.ne' _))
  have h2 : 1 ≤ 2 * Real.log 2 := by
    have ht := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [Real.log_inv] at ht
    linarith
  have hl2 : 1 ≤ 2 * Real.log ((p:ℝ)^H) := by
    linarith [Real.log_le_log (by norm_num : (0:ℝ) < 2) hp]
  linarith [mul_le_mul_of_nonneg_left hl2 (by positivity : 0 ≤ (r:ℝ))]

#print axioms first_trace_period_log
#print axioms fiber_period_bound
end Trinomial.FiniteApplication

