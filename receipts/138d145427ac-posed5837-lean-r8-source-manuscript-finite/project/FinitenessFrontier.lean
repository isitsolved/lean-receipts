import UniformEstimate
import UniformSeven
import UniformShortSide

/-! Final R7 interface. The two Fourier windows, including the scale of
their errors, are now consequences of the elementary frame conditions.
What is still needed is a local selection and the estimate for ct. -/
noncomputable section
open Polynomial Real Trinomial.FinalWindow Trinomial.FourierTrace
  Trinomial.WindowBridge Trinomial.Uniform
namespace Trinomial.FiniteApplication
variable {p N k E L H u : ℕ} {s : ℤ} {A B : ℤ[X]}

/-- B may be A itself. The last two inequalities express selection of
the side with fewer blocks, allowing for the extra simple root. -/
structure Selected (p : ℕ) (s : ℤ) (N k : ℕ) (A B : ℤ[X]) (L E H u : ℕ) :
    Prop extends Frame p s N k A B L E H u where
  half : 2*B.natDegree ≤ N+2
  smaller : B.natDegree ≤ A.natDegree+1

def ct (p L H : ℕ) (B : ℤ[X]) : ℝ := B.natDegree/(2*(L:ℝ)^2*log ((p:ℝ)^H))

lemma growth_L (hr : (p,s,N,k) ∈ remaining) (hm : 100000000 ≤ Mlog N)
    (f : Selected p s N k A B L E H u)
    (he : Mlog N ^ 10 ≤ E) (hl : log ((p:ℝ)^H) ≤ 3*Mlog N)
    (hd : (B.natDegree:ℝ) ≤ (E:ℝ)^2 * Mlog N ^ 5) :
    Mlog N ^ 200 ≤ L := by
  have hN : 0 < N := hr.2.2.1
  have h1 : 1 ≤ Mlog N := by linarith
  have hL1 : 1 ≤ (L:ℝ) := by exact_mod_cast (show 1 ≤ L by have := f.positive; have := f.proper;omega)
  have hE1 : 1 ≤ (E:ℝ) := (one_le_pow₀ h1).trans he
  have hn := beats_thousand (by positivity : (0:ℝ)<N) rfl hm
  have hn3 : 3 ≤ N := by
    have hx : 3 ≤ (N:ℝ) := le_trans (by linarith : 3 ≤ Mlog N)
      ((le_self_pow₀ h1 (by decide : (1000:ℕ) ≠ 0)).trans hn.le)
    exact_mod_cast hx
  let U := √(√(L:ℝ))
  have hU : 1 ≤ U := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hL1)
  have hf : U^4 = L := by
    unfold U
    rw [show 4=2*2 from rfl,pow_mul,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  have d := make_base hr f.chosen f.splitN f.splitk hm he hL1 hl hd (n:=1)
    le_rfl (by simpa using (one_le_pow₀ h1 : 1 ≤ Mlog N ^2)) hU hf
  obtain ⟨J,hb⟩ := bias_small d
  have ht := d_first d (total_small d hb)
  exact seven_growth_full hm hn hL1 hE1 (by exact_mod_cast f.splitN)
    ((lower_first hn3 f.splitN f.degree f.half).trans ht)

/-- A selected tuple of large degree must satisfy (11) and a quantitative
lower bound for ct. No instance of (7), (8), (9) or (10) is an input. -/
theorem ratio_and_mass (hr : (p,s,N,k) ∈ remaining) (hm : 100000000 ≤ Mlog N)
    (f : Selected p s N k A B L E H u) :
    (L:ℝ) < E*Mlog N^40 ∧ 1 < ct p L H B * Mlog N ^ 202 := by
  have hN : 0 < N := hr.2.2.1
  have hLN : L ≤ N := Nat.le_of_dvd hN ⟨E,f.splitN⟩
  have hl := (trace_height hr f.first f.positive f.proper hLN f.congruence).2.2
  have he := growth_E hr f.splitN f.splitk hm
  have hd : (A.natDegree:ℝ) ≤ (E:ℝ)^2*Mlog N^4 :=
    WindowGrowth.degree_upper hr f.first f.unit f.splitN f.splitk (by change 6 ≤ Mlog N;linarith)
  have h1 : 1 ≤ Mlog N := by linarith
  have h2 : (A.natDegree:ℝ)+1 ≤ (E:ℝ)^2*Mlog N^5 := by
    have ha : (1:ℝ) ≤ A.natDegree := degree_one_le f.first
    rw [pow_succ (Mlog N) 4,← mul_assoc]
    exact le_trans (by linarith : (A.natDegree:ℝ)+1 ≤ (E:ℝ)^2*Mlog N^4 * 2)
      (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  have hdA := (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)).trans h2
  have hdB : (B.natDegree:ℝ) ≤ (E:ℝ)^2*Mlog N^5 :=
    le_trans (by exact_mod_cast f.smaller : (B.natDegree:ℝ) ≤ A.natDegree+1) h2
  have hL := growth_L hr hm f he hl hdB
  obtain ⟨U,hu,hf,hrel⟩ := fourth_scale hr f.first f.unit f.splitN f.splitk hm hL hd
  have ha8 := fun (n : ℕ) (hn : 1 ≤ n) (hn' : (n:ℝ) ≤ Mlog N^2) =>
    uniform_eight hr f.first f.splitN f.splitk hm he hL hl hdA hu hf hrel hn hn'
  have hb8 := fun (n : ℕ) (hn : 1 ≤ n) (hn' : (n:ℝ) ≤ 6*Mlog N) =>
    uniform_eight hr f.chosen f.splitN f.splitk hm he hL hl hdB hu hf hrel hn
      (hn'.trans (by nlinarith))
  have h : ¬ ((L:ℝ) < E*Mlog N^40 → ct p L H B * Mlog N ^ 202 ≤ 1) :=
    fun hct => two_windows hr f.first f.unit f.chosen f.splitN f.splitk f.degree
      (by change 10000 ≤ Mlog N;linarith) he hL hl hd (fun _ => ha8) hct (fun _ => hb8)
  exact ⟨by by_contra hn;exact h fun hh => False.elim (hn hh),
    lt_of_not_ge (fun hs => h fun _ => hs)⟩

/-- Explicit open input. A block selection and small ct must hold for
the same pair of sides. Only the large-ratio case needs the decay. -/
def selection_and_decay : Prop :=
  ∃ cutoff : ℕ, ∀ p s N k, cutoff ≤ N → (p,s,N,k) ∈ remaining → 2*k < N →
    ∃ (A B : ℤ[X]) (L E H u : ℕ), Selected p s N k A B L E H u ∧
      ((L:ℝ) < E*Mlog N^40 → ct p L H B * Mlog N ^ 202 ≤ 1)

theorem finite_of_selection_and_decay (h : selection_and_decay) : remaining.Finite := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨b,hb⟩ := slope_cutoff 2
  obtain ⟨d,hd⟩ := exists_nat_gt (exp 100000000)
  apply degree_criterion.mpr
  refine ⟨max (max b c) d,?_⟩
  intro p s N k hr
  by_contra! hN
  have hs : 2*k < N := by
    by_contra! h
    have := hb p s N k hr (by omega)
    omega
  obtain ⟨A,B,L,E,H,u,hf,he⟩ := hc p s N k (by omega) hr hs
  have hm : 100000000 ≤ Mlog N := by
    have h1 : (d:ℝ) < N := by exact_mod_cast (show d < N by omega)
    have h2 : 0 < (N:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) d]
    exact (le_log_iff_exp_le (by positivity : (0:ℝ) < 2*N)).mpr (by linarith)
  obtain ⟨hα,hct⟩ := ratio_and_mass hr hm hf
  exact hct.not_ge (he hα)

theorem original_of_selection_and_decay (h : selection_and_decay) : counterexamples.Finite :=
  finite_counterexamples (finite_of_selection_and_decay h)

#print axioms growth_L
#print axioms ratio_and_mass
#print axioms finite_of_selection_and_decay
#print axioms original_of_selection_and_decay
end Trinomial.FiniteApplication
