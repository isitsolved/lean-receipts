import RieszOrder8Direct
import RowComplement8

/-! §7, symmetric branch. If one side has at most two blocks, the
first Fourier estimate forces its integral difference to be zero.
This is independent of which of A and B is the shorter polynomial. -/
noncomputable section
open Polynomial Real Trinomial.Uniform Trinomial.FourierTrace
namespace Trinomial.FiniteApplication
variable {p E H L u v N k : ℕ} {s : ℤ} {A B W : ℤ[X]}

lemma RowPair.large_scales (hr : (p,s,N,k) ∈ remaining)
    (f : RowPair p s N k A B L E H u v) (hm : 100000000 ≤ Mlog N) :
    Mlog N^20 ≤ (E:ℝ) ∧ 12 ≤ (L:ℝ) := by
  have ht := (f.selected_size hr hm).1
  have hl : 0 < L := by rw [f.count]; exact Nat.add_pos_left f.first _
  have hl' := log_le_sub_one_of_pos (by positivity : (0:ℝ) < L)
  refine ⟨?_,by linarith⟩
  have hn : 0 < N := hr.2.2.1
  have hb := beats_thousand (by positivity : (0:ℝ) < N) rfl hm
  have hlb := (f.bound hr hm).1
  have hm1 : 1 ≤ Mlog N := by linarith
  by_contra! h
  apply hb.not_ge
  calc
    (N:ℝ) = L*(E:ℝ) := by exact_mod_cast f.splitN
    _ ≤ (E*Mlog N^40)*E := mul_le_mul_of_nonneg_right hlb.le (by positivity)
    _ ≤ (Mlog N^20*Mlog N^40)*Mlog N^20 := by gcongr
    _ = Mlog N^80 := by ring
    _ ≤ _ := pow_le_pow_right₀ hm1 (by decide)

lemma small_side_scale {M D : ℝ} (hm : 100000000 ≤ M)
    (he : M^20 ≤ D) (hd : (W.natDegree:ℝ) ≤ 3*D) (hM : M = Mlog N) :
    scale W N + M^14 ≤ 2*D/M^6 := by
  have hm0 : 0 < M := by linarith
  have hm1 : 1 ≤ M := by linarith
  have hd0 : 0 < D := lt_of_lt_of_le (by positivity) he
  have h1 : 97200*M^13 ≤ D := by
    calc
      _ ≤ M*M^13 := by gcongr; linarith
      _ = M^14 := by ring
      _ ≤ _ := (pow_le_pow_right₀ hm1 (by decide : (14:ℕ) ≤ 20)).trans he
  have h2 : 180 * √(W.natDegree * M) * M^6 ≤ D := by
    apply le_of_pow_le_pow_left₀ (n:=2) (by decide) hd0.le
    rw [mul_pow,mul_pow,sq_sqrt (by positivity)]
    calc
      _ ≤ 180^2*(3*D*M)*(M^6)^2 := by gcongr
      _ = 97200*M^13*D := by ring
      _ ≤ D*D := mul_le_mul_of_nonneg_right h1 hd0.le
      _ = _ := by ring
  have h3 : scale W N ≤ 180*√(W.natDegree*M) := by
    rw [hM]
    exact mul_le_mul_of_nonneg_right WindowBridge.scale_bound (sqrt_nonneg _)
  rw [le_div_iff₀ (by positivity),add_mul,← pow_add]
  change scale W N*M^6 + M^20 ≤ _
  linarith [mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ M^6)]

lemma small_side_first (hr : (p,s,N,k) ∈ remaining)
    (f : RowPair p s N k A B L E H u v) (hm : 100000000 ≤ Mlog N)
    (hw : Side p s N k W) (hd : W.natDegree ≤ 2*E+1) : dint W 1 = 0 := by
  let M := Mlog N
  change 100000000 ≤ M at hm
  obtain ⟨he,hL⟩ := f.large_scales hr hm
  change M^20 ≤ (E:ℝ) at he
  have hm0 : 0 < M := by linarith
  have hm1 : 1 ≤ M := by linarith
  have hN : 0 < N := hr.2.2.1
  have hE : 1 ≤ (E:ℝ) := (one_le_pow₀ hm1).trans he
  have hE0 : 0 < (E:ℝ) := by linarith
  have he10 : M^10 ≤ E := (pow_le_pow_right₀ hm1 (by decide : (10:ℕ) ≤ 20)).trans he
  have hL1 : 1 ≤ (L:ℝ) := by linarith
  have hLN : L ≤ N := Nat.le_of_dvd hN ⟨E,f.splitN⟩
  have hl := (trace_height hr f.left f.first
    (by rw [f.count];exact Nat.lt_add_of_pos_right f.second) hLN (f.congruences hr).2).2.2
  have hd' : (W.natDegree:ℝ) ≤ 3*E := by
    have : (W.natDegree:ℝ) ≤ 2*(E:ℝ)+1 := by exact_mod_cast hd
    linarith
  have hdeg : (W.natDegree:ℝ) ≤ (E:ℝ)^2*M^5 := by
    calc
      _ ≤ (E:ℝ)*3 := by linarith
      _ ≤ (E:ℝ)^2*M^5 :=
        mul_le_mul (by nlinarith)
          ((by linarith : 3 ≤ M).trans (le_self_pow₀ hm1 (by decide))) (by norm_num) (by positivity)
  let U := √(√(L:ℝ))
  have hU : 1 ≤ U := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hL1)
  have hf : U^4 = L := by
    unfold U
    rw [show 4=2*2 from rfl,pow_mul,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  have d := make_base hr hw f.splitN f.splitk hm he10 hL1 hl hdeg (n:=1)
    le_rfl (by simpa using (one_le_pow₀ hm1 : 1 ≤ M^2)) hU hf
  obtain ⟨J,hb⟩ := bias_small d
  have ht : totalError p N k 1 J W ≤ M^14 :=
    (total_small d hb).trans (div_le_self (by positivity) (by nlinarith))
  have hdif := d_level d (one_le_pow₀ hm1) ht
  rw [Nat.cast_one,Real.sqrt_one,mul_one] at hdif
  have hs := small_side_scale hm he hd' (show M=Mlog N from rfl)
  have hscale : 0 ≤ scale W N := by unfold scale; positivity
  have hsmall : |(dint W 1:ℝ)-W.natDegree/((N:ℝ)+1)| ≤ 1/4 := by
    apply hdif.trans
    calc
      _ ≤ (6*M^3/E)*(200*M*(2*E/M^6)) :=
        mul_le_mul d.smallstep (mul_le_mul_of_nonneg_left hs (by positivity))
          (by positivity) (by positivity)
      _ = 2400/M^2 := by field_simp;ring
      _ ≤ _ := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have ht0 : 0 ≤ (W.natDegree:ℝ)/((N:ℝ)+1) := by positivity
  have ht1 : (W.natDegree:ℝ)/((N:ℝ)+1) ≤ 1/4 := by
    rw [div_le_iff₀ (by positivity),f.splitN,Nat.cast_mul]
    linarith [mul_le_mul_of_nonneg_right hL hE0.le]
  have hfinal : |(dint W 1:ℝ)| < 1 := by
    obtain ⟨ha,hb'⟩ := abs_le.mp hsmall
    rw [abs_lt]
    constructor <;> linarith
  have hv : |dint W 1| < 1 := by exact_mod_cast hfinal
  obtain ⟨_,_⟩ := abs_lt.mp hv
  omega

#print axioms small_side_first
end Trinomial.FiniteApplication

