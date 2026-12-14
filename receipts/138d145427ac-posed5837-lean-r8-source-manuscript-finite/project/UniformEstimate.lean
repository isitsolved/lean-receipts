import UniformAssembly
import UniformBias
import UniformTaylor
import UniformG
import UniformExp
import UniformD
import UniformInputs

/-! §5. Discharge the error budget on the entire M² window. -/
noncomputable section
open Polynomial Real Trinomial.FiniteApplication Trinomial.FourierTrace Trinomial.FinalWindow
namespace Trinomial.Uniform
variable {p N k n E L H : ℕ} {s : ℤ} {A : ℤ[X]} {M U : ℝ}

theorem error_from_data {E L : ℝ} (d : Data p N k n A M E L U) :
    ∃ J, residualBound p N k n J A ^ 4 * L ≤ M ^ 4 := by
  obtain ⟨J,hb⟩ := bias_small d.toBase
  have ht := total_small d.toBase hb
  exact ⟨J,residual_small d ht (exp_correction d) (d_bound d ht) (g_correction d)⟩

theorem uniform_eight (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A)
    (hN : N=L*E) (hk : k=L*H) (hm : 100000000 ≤ Mlog N)
    (he : Mlog N ^ 10 ≤ E) (hL : Mlog N ^ 200 ≤ L) (hl : log ((p:ℝ)^H) ≤ 3*Mlog N)
    (hd : (A.natDegree:ℝ) ≤ (E:ℝ)^2 * Mlog N ^ 5)
    {U : ℝ} (hu : Mlog N ^ 50 ≤ U) (hf : U^4 = L) (hrel : U*Mlog N ^ 40 ≤ E)
    (hn : 1 ≤ n) (hn' : (n:ℝ) ≤ Mlog N ^ 2) :
    WindowBridge.Eq8 A N L (log ((p:ℝ)^H)) (Mlog N) n := by
  apply eight_from_budget hr ha hN hk hm he hl hn hn'
  exact error_from_data (make_data hr ha hN hk hm he hL hl hd hn hn' hu hf hrel)

theorem growth_E (hr : (p,s,N,k) ∈ remaining) (hN : N=L*E) (hk : k=L*H)
    (hm : 100000000 ≤ Mlog N) : Mlog N ^ 10 ≤ E := by
  have hp : 0 < N := hr.2.2.1
  have hn := WindowGrowth.beats_power (by positivity : (0:ℝ)<N) rfl hm
  have hg := size_obstruction hr hN hk (by change 6 ≤ Mlog N; linarith)
  have h1 : 1 ≤ Mlog N := by linarith
  by_contra! h
  apply hn.not_ge
  refine hg.le.trans ?_
  change 100*(E:ℝ)^3*Mlog N ^5 ≤ Mlog N ^ 604
  calc
    _ ≤ Mlog N*(Mlog N ^10)^3*Mlog N ^5 := by gcongr;linarith
    _ = Mlog N^36 := by ring
    _ ≤ _ := pow_le_pow_right₀ h1 (by decide)

lemma beats_thousand {M x : ℝ} (hx : 0 < x) (hm : M = log (2*x))
    (hM : 100000000 ≤ M) : M^1000 < x := by
  have hm0 : 0 < M := by linarith
  have hlt := log_le_self (by positivity : (0:ℝ) ≤ M/10000)
  rw [log_div hm0.ne' (by norm_num)] at hlt
  have hlog : log M ≤ M/5000 := by
    linarith [log_le_self (by norm_num : (0:ℝ) ≤ 10000)]
  apply (log_lt_log_iff (by positivity) hx).mp
  rw [log_pow]
  rw [log_mul (by norm_num) hx.ne'] at hm
  norm_num
  linarith [log_le_self (by norm_num : (0:ℝ) ≤ 2)]

#print axioms uniform_eight
#print axioms growth_E
end Trinomial.Uniform
