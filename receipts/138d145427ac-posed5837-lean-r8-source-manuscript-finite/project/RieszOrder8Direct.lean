import RieszOrder8Row
import RieszOrder8Selected
import SupportGroup8Transform

/-! A direct route from the support of the first row to p^(H*r) | S₁.
No valued-field expansion occurs. The same proof handles both sides in
the shorter-side selection. -/
noncomputable section
open Polynomial Real Trinomial.LocalBlock8 Trinomial.RowDerivative Trinomial.LabelSupport
namespace Trinomial.FiniteApplication
variable {p E H L u v r N k : ℕ} {s : ℤ} {A B A₁ B₁ : ℤ[X]}

theorem RowPair.residue_trace (hr : (p,s,N,k) ∈ remaining)
    (f : RowPair p s N k A B L E H u v)
    (φ : ZMod (p^H) →+* ZMod p) (hl : ¬p ∣ L) (hr0 : 0 < r) (hrL : r ∣ L)
    (hrow : ∀ i, ((row (p^H) E u 0 A).map φ).coeff i ≠ 0 → r ∣ i) :
    (p:ℤ)^(H*r) ∣ sint A 1 := by
  have hp : p.Prime := hr.1
  let _ : Fact p.Prime := ⟨hp⟩
  have hn : 0 < N := hr.2.2.1
  have he : 0 < E := by have := f.above; omega
  have hh := f.positive
  have hd : 0 < L := by rw [f.count]; exact Nat.add_pos_left f.first _
  have ha0 : (A.coeff 0).natAbs = p^(H*u) := by rw [pow_mul]; exact f.constA
  have hb0 : (B.coeff 0).natAbs = p^(H*v) := by
    have ht0 := constant_eval (p:=p) (k:=k) hn hr.2.1
    rw [f.product,eval_mul,Int.natAbs_mul,← coeff_zero_eq_eval_zero,ha0,
      f.splitk,mul_comm L H,f.count,mul_add,pow_add] at ht0
    rw [coeff_zero_eq_eval_zero]
    exact Nat.mul_left_cancel (pow_pos hp.pos _) ht0
  have hprod : A*B = X^(E*L+1)-X^(E*L)-C (s*(p:ℤ)^(H*L)) := by
    rw [← f.product,triZ,f.splitN,f.splitk,mul_comm L E,mul_comm L H]
  have hfg : form p E H (E*(H*u)) A * form p E H (E*(H*v)) B =
      -X^(E*L) - C (s:ZMod p) := by
    obtain ⟨hlo,hf,_⟩ := trinomial hr.2.1 he hh hd hprod
    have hw : E*(H*L) = E*(H*u)+E*(H*v) := by rw [f.count]; ring
    rw [hw] at hlo hf
    obtain ⟨ha,ha'⟩ := weight_constant E ha0
    obtain ⟨hb,hb'⟩ := weight_constant E hb0
    obtain ⟨hx,hy⟩ := min_unique he ha'.symm hb'.symm ha hb hlo
    rwa [form_mul he hx hy] at hf
  have hc := initial_coprime φ he hh f.regA f.regB hl hr.2.1 hfg
  have hsA : ∀ i, (form p E H (E*(H*u)) A).coeff i ≠ 0 → E*r ∣ i := by
    rw [initial_row φ he hh f.regA]
    intro i hi
    rw [coeff_expand he] at hi
    split at hi
    · rename_i hdiv
      exact (Nat.mul_dvd_mul_left E (hrow _ hi)).trans (by rw [Nat.mul_div_cancel' hdiv])
    · exact (hi rfl).elim
  have htop : (form p E H (E*(H*u)) A).coeff (E*u) ≠ 0 := by
    rw [coeff_form,← f.degA,f.left.monic.coeff_natDegree,f.degA]
    exact part_ne_iff.mpr ⟨one_ne_zero,by rw [wt,padicValInt.one]; ring⟩
  have hru := Nat.dvd_of_mul_dvd_mul_left he (hsA _ htop)
  have hrv : r ∣ v := (Nat.dvd_add_right hru).mp (f.count ▸ hrL)
  have hA : form p E H (E*(H*u)) A ≠ 0 := fun h => htop (by rw [h,coeff_zero])
  have hsB := initial_partner he hh hrL hA hsA hfg
  have hdiv := (residue_divisibility hp hr.2.1 he hh hr0 hru hrv f.count hd f.left.monic
    f.degA ha0 hb0 hprod hc hsA hsB).1
  have heq : A.natDegree = E*r*(u/r) := by rw [f.degA,mul_assoc,Nat.mul_div_cancel' hru]
  have hlt : (A.natDegree-1)/(E*r) < u/r := by
    apply (Nat.div_lt_iff_lt_mul (Nat.mul_pos he hr0)).mpr
    rw [mul_comm,← heq]
    have := f.left.pos
    omega
  rw [sint_one f.left.monic f.left.pos,dvd_neg]
  apply dvd_trans _ (hdiv _)
  apply pow_dvd_pow
  exact Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hlt)

lemma RowPair.selected_size (hr : (p,s,N,k) ∈ remaining)
    (f : RowPair p s N k A B L E H u v) (hm : 100000000 ≤ Mlog N) :
    1/5*Mlog N ≤ log (L:ℝ) ∧ 2*k < N := by
  obtain ⟨D,hD,_⟩ := choose_shorter hr f.left f.unit f.splitN f.splitk f.first
    (by rw [f.count];exact Nat.lt_add_of_pos_right f.second)
    (f.degA.trans (mul_comm _ _)) (f.congruences hr).2
  exact selected_log_length hr hm hD

theorem RowPair.row_period_bound (h : (p,s,N,k) ∈ remaining)
    (f : RowPair p s N k A B L E H u v) (hm : 100000000 ≤ Mlog N)
    (φ : ZMod (p^H) →+* ZMod p) (hl : ¬p ∣ L) (hr0 : 0 < r) (hrL : r ∣ L)
    (hrow : ∀ i, ((row (p^H) E u 0 A).map φ).coeff i ≠ 0 → r ∣ i) :
    (r:ℝ) ≤ 2*Mlog N := by
  have hs := f.residue_trace h φ hl hr0 hrL hrow
  have hk := (f.selected_size h hm).2
  have hp : p.Prime := h.1
  have hk0 : 0 < k := h.2.2.2.1
  have hnd : ¬ N ∣ 2*k := fun hd => hk.not_ge (Nat.le_of_dvd (by positivity) hd)
  have hn : sint A 1 ≠ 0 := by
    intro he
    apply trace_nonzero h f.left f.unit hnd
    rw [sint_eq f.left.monic,he,Int.cast_zero]
  have hnorm : ‖powerTrace (cpoly A).roots 1‖ ≤ N*(2:ℝ) := by
    apply moment_bound f.left _ (by norm_num)
    intro z hz
    simpa using (open_annulus h (side_eq f.left hz)).2.le
  rw [sint_eq f.left.monic,Complex.norm_intCast] at hnorm
  have ht : |sint A 1| ≤ (N:ℤ)*2 := by exact_mod_cast hnorm
  rw [← Int.natCast_natAbs] at ht
  rw [← Nat.cast_pow,Int.natCast_dvd] at hs
  have hpow : 2^r ≤ 2*N := by
    rw [mul_comm]
    apply (Nat.pow_le_pow_left hp.two_le r).trans
    apply (Nat.pow_le_pow_right hp.pos (Nat.le_mul_of_pos_left _ f.positive)).trans
    apply (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hs).trans
    exact_mod_cast ht
  have hlog := log_le_log (by positivity : (0:ℝ) < 2^r)
    (show (2:ℝ)^r ≤ 2*(N:ℝ) by exact_mod_cast hpow)
  rw [log_pow] at hlog
  have ht2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [log_inv] at ht2
  unfold Mlog
  linarith [mul_le_mul_of_nonneg_left ht2 (by positivity : 0 ≤ (r:ℝ))]

#print axioms RowPair.residue_trace
#print axioms RowPair.row_period_bound
end Trinomial.FiniteApplication
