import DegreeLower
import DegreeEscape

/-! §§2,4. An unconditional quantitative obstruction for every common
divisor of N and k. No p-adic block hypothesis or asymptotic input. -/
noncomputable section
open Polynomial Real
namespace Trinomial.FiniteApplication
variable {p N k E L H : ℕ} {s : ℤ}

theorem size_obstruction (hr : (p,s,N,k) ∈ remaining)
    (hN : N=L*E) (hk : k=L*H) :
    let M := log (2*(N:ℝ))
    6 ≤ M → (N:ℝ) < 100*(E:ℝ)^3*M^5 := by
  intro M hm
  obtain ⟨A,ha,hu⟩ := unit_at_one hr
  have h5 := lower_via_traces hr ha hu hN hk (by change 2 ≤ M;linarith)
  have hd := WindowGrowth.degree_upper hr ha hu hN hk hm
  have hn : 0 < N := hr.2.2.1
  have he : 0 < E := by
    apply Nat.pos_of_ne_zero
    intro h;rw [hN,h,mul_zero] at hn;omega
  have hm0 : 0 < M := by linarith
  calc
    (N:ℝ) = (L:ℝ)*E := by exact_mod_cast hN
    _ < 100*A.natDegree*M*E := mul_lt_mul_of_pos_right h5 (by positivity)
    _ ≤ 100*((E:ℝ)^2*M^4)*M*E := by gcongr
    _ = _ := by ring

theorem reduced_growth (hr : (p,s,N,k) ∈ remaining) :
    let M := log (2*(N:ℝ))
    6 ≤ M → (N:ℝ) < 100*((N/N.gcd k:ℕ):ℝ)^3*M^5 :=
  size_obstruction hr (Nat.mul_div_cancel' (Nat.gcd_dvd_left N k)).symm
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right N k)).symm

theorem original_growth {m : ℕ} (hr : (p,m,k) ∈ counterexamples) :
    let M := log (4*(m:ℝ))
    6 ≤ M → 2*(m:ℝ) < 100*((m/m.gcd k:ℕ):ℝ)^3*M^5 := by
  have h1 : 2*m = 2*m.gcd k * (m/m.gcd k) := by
    rw [mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left m k)]
  have h2 : 2*k = 2*m.gcd k * (k/m.gcd k) := by
    rw [mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_right m k)]
  have ht := size_obstruction ((mem_iff p m k).mp hr).2 h1 h2
  push_cast at ht
  rw [show 2*(2*(m:ℝ)) = 4*m by ring] at ht
  exact ht

#print axioms reduced_growth
#print axioms original_growth
end Trinomial.FiniteApplication
