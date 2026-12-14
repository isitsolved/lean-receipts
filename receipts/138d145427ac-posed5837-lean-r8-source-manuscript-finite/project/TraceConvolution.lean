import FiniteDegree
import InfiniteCommutator

/-! §§5, 8, 11. Equation (24) for the actual traces, with no analytic
premises. Either proper side of the factorization is allowed. -/
noncomputable section
open Polynomial Trinomial.FiniteApplication
namespace Trinomial.Residues

def reciprocalTrace (Z : Multiset ℂ) (k : ℤ) : ℝ :=
  if k = 0 then 0 else (Z.map fun z => (z⁻¹^k.natAbs).re).sum

def traceData (A : ℤ[X]) (L : ℝ) (k : ℤ) :=
  reciprocalTrace (cpoly A).roots k / L

private lemma geom {r : ℝ} (hr : 0 ≤ r) (hl : r < 1) :
    Summable (fun k : ℤ => r^k.natAbs) ∧
    Summable (fun k : ℤ => |(k:ℝ)| *r^k.natAbs) := by
  have h0 := summable_geometric_of_lt_one hr hl
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (r:=r)
    (by rwa [Real.norm_eq_abs,abs_of_nonneg hr])
  constructor
  · rw [summable_int_iff_summable_nat_and_neg]
    simpa using And.intro h0 h0
  · rw [summable_int_iff_summable_nat_and_neg]
    simpa using And.intro h1 h1

theorem trace_summable (Z : Multiset ℂ) (hz : ∀ z ∈ Z, 1 < ‖z‖) :
    Summable (reciprocalTrace Z) ∧ Summable (moment (reciprocalTrace Z)) := by
  induction Z using Multiset.induction_on with
  | empty =>
    have h : reciprocalTrace 0 = fun _ => 0 := by funext k; simp [reciprocalTrace]
    have h' : moment (fun _ => 0) = fun _ => 0 := by funext k; simp [moment]
    rw [h,h']; exact ⟨summable_zero,summable_zero⟩
  | cons z Z ih =>
    obtain ⟨ha,hb⟩ := ih (fun w hw => hz w (Multiset.mem_cons_of_mem hw))
    let f (k : ℤ) := if k = 0 then (0:ℝ) else (z⁻¹^k.natAbs).re
    have hef : reciprocalTrace (z ::ₘ Z) = fun k => f k + reciprocalTrace Z k := by
      funext k
      unfold reciprocalTrace f
      split_ifs <;> simp
    have hlt : ‖z⁻¹‖ < 1 := by
      rw [norm_inv]; exact inv_lt_one_of_one_lt₀ (hz z (Multiset.mem_cons_self _ _))
    obtain ⟨h0,h1⟩ := geom (norm_nonneg _) hlt
    have bound (k : ℤ) : ‖f k‖ ≤ ‖z⁻¹‖^k.natAbs := by
      unfold f
      split_ifs
      · rw [norm_zero]; positivity
      rw [Real.norm_eq_abs,← norm_pow]
      exact Complex.abs_re_le_norm _
    rw [hef]
    refine ⟨(Summable.of_norm_bounded h0 bound).add ha,?_⟩
    have hf : Summable (moment f) := by
      apply Summable.of_norm_bounded h1
      intro k
      rw [moment,norm_mul,Real.norm_eq_abs (k:ℝ)]
      exact mul_le_mul_of_nonneg_left (bound _) (abs_nonneg _)
    exact (hf.add hb).congr (by intro k; simp [moment,mul_add])

theorem trace_inputs {p N k : ℕ} {s : ℤ} {A : ℤ[X]} (hr : (p,s,N,k) ∈ remaining)
    (ha : Side p s N k A) (L : ℝ) :
    Summable (traceData A L) ∧ Summable (moment (traceData A L)) := by
  obtain ⟨h0,h1⟩ := trace_summable (cpoly A).roots
    (fun z hz => (open_annulus hr (side_eq ha hz)).1)
  exact ⟨h0.div_const L,(h1.div_const L).congr (by intro k; simp [moment,traceData,mul_div_assoc])⟩

theorem formula24 {p N k : ℕ} {s : ℤ} {A : ℤ[X]} (hr : (p,s,N,k) ∈ remaining)
    (ha : Side p s N k A) (L : ℝ) (d : ℕ) (hd : 0 < d) (h n : ℕ) :
    let a := traceData A L
    diff d (h+1) (fun m => (m:ℝ)*convolution a m) n =
      convolution (zDiff d (h+1) (moment a)) n + diff d h (strip d a) n := by
  obtain ⟨h0,h1⟩ := trace_inputs hr ha L
  exact commutator_infinite h0 h1 d hd h n

#print axioms trace_summable
#print axioms trace_inputs
#print axioms formula24
end Trinomial.Residues
