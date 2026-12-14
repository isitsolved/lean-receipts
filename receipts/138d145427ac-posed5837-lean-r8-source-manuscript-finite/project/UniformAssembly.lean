import FourierData

/-! Combine the error terms on a fourth-root scale U = L^(1/4). -/
noncomputable section
open Polynomial Real Trinomial.FiniteApplication Trinomial.FourierTrace Trinomial.FinalWindow
namespace Trinomial.Uniform
variable {p N k n E L H : ℕ} {s : ℤ} {A : ℤ[X]} {M U : ℝ}

theorem fourth_scale (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A)
    (hu : (A.eval 1).natAbs = 1) (hN : N=L*E) (hk : k=L*H)
    (hm : 100000000 ≤ Mlog N) (hL : Mlog N ^ 200 ≤ L)
    (hd : (A.natDegree:ℝ) ≤ (E:ℝ)^2 * Mlog N ^ 4) :
    ∃ U : ℝ, Mlog N ^ 50 ≤ U ∧ U^4 = L ∧ U*Mlog N ^ 40 ≤ E := by
  let M := Mlog N
  have h1 : 1 ≤ M := by change 100000000 ≤ M at hm;linarith
  have h0 : 0 < M := by linarith
  let U := √(√(L:ℝ))
  have hU : 0 ≤ U := by unfold U; positivity
  have hf : U^4 = L := by
    rw [show 4=2*2 from rfl,pow_mul]
    unfold U
    rw [sq_sqrt (by positivity),sq_sqrt (by positivity)]
  have hl : M^50 ≤ U := by
    apply le_of_pow_le_pow_left₀ (show 4 ≠ 0 by decide) hU
    rw [hf,← pow_mul]
    exact hL
  have hU' : 0 < U := lt_of_lt_of_le (by positivity) hl
  refine ⟨U,hl,hf,?_⟩
  have hh := lower_via_traces hr ha hu hN hk (by change 2 ≤ M;linarith)
  have hs : U^2 ≤ (E:ℝ)*M^3 := by
    apply le_of_pow_le_pow_left₀ (show 2 ≠ 0 by decide) (by positivity)
    rw [← pow_mul,hf]
    calc
      _ ≤ 100*(A.natDegree:ℝ)*M := hh.le
      _ ≤ M*((E:ℝ)^2*M^4)*M := by gcongr;change 100000000 ≤ M at hm;linarith
      _ = _ := by ring
  apply le_of_mul_le_mul_right _ (pow_pos h0 3)
  rw [mul_assoc,← pow_add]
  exact (mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ h1 (by decide : 40+3 ≤ 50)).trans hl)
    hU).trans (by rw [← sq]; exact hs)

lemma aggregate {E : ℝ} (hm : 100000000 ≤ M) (hu : M^50 ≤ U) (hr : U*M^40 ≤ E) :
    2*M^2*(M^14/U^2) + M^6/E*M^12 + (M^15/E + M^15/U^2) ≤ M/U := by
  have h1 : 1 ≤ M := by linarith
  have h0 : 0 < M := by linarith
  have hu0 : 0 < U := lt_of_lt_of_le (by positivity) hu
  have he0 : 0 < E := lt_of_lt_of_le (by positivity) hr
  have h16 : M^16 / U^2 ≤ 1/U := by
    rw [div_le_div_iff₀ (by positivity) hu0,one_mul,sq]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ h1 (by decide : 16 ≤ 50)).trans hu) hu0.le
  have h15 : M^15 / U^2 ≤ 1/U := le_trans (by gcongr;norm_num) h16
  have h18 : M^18 / E ≤ 1/U := by
    rw [div_le_div_iff₀ he0 hu0,one_mul,mul_comm]
    exact le_trans (by gcongr;norm_num) hr
  have h15' : M^15/E ≤ 1/U := le_trans (by gcongr;norm_num) h18
  have hg : 5/U ≤ M/U := by gcongr;linarith
  rw [show 2*M^2*(M^14/U^2)=2*(M^16/U^2) by ring,show M^6/E*M^12=M^18/E by ring]
  rw [show (5:ℝ)/U = 5*(1/U) by ring] at hg
  linarith

theorem residual_small {E L : ℝ} (d : Data p N k n A M E L U) {J : ℕ}
    (ht : totalError p N k n J A ≤ M^14/U^2)
    (he : |(n:ℝ)*(2/(mainExp p N k n - 1)+1) - ((N:ℝ)+1)/log ((p:ℝ)^k)| ≤ M^6/E)
    (hd : |(dint A n:ℝ) - A.natDegree/((N:ℝ)+1)| ≤ M^12)
    (hg : |2*(n:ℝ)*(1/log ((p:ℝ)^k)-1/denom p N k n)*rawG A n| ≤ M^15/E + M^15/U^2) :
    residualBound p N k n J A ^ 4 * L ≤ M ^ 4 := by
  obtain ⟨s,hr,ha⟩ := d.tuple
  have hp : 0 < M := by linarith [d.big]
  have hu : 0 < U := lt_of_lt_of_le (by positivity) d.ulo
  have ht0 : 0 ≤ totalError p N k n J A := (abs_nonneg _).trans
    (integer_T_approx hr ha d.nlo d.short d.integral J)
  have hupp : residualBound p N k n J A ≤ M/U := by
    unfold residualBound
    dsimp only
    rw [abs_mul (_ - _) (_ - _)]
    refine le_trans (add_le_add (add_le_add ?_ ?_) hg) (aggregate d.big d.ulo d.relative)
    · exact mul_le_mul (mul_le_mul_of_nonneg_left d.nhi (by norm_num)) ht ht0 (by positivity)
    · exact mul_le_mul he hd (abs_nonneg _) ((abs_nonneg _).trans he)
  have hlo : 0 ≤ residualBound p N k n J A := by unfold residualBound;dsimp only;positivity
  rw [← d.fourth,← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hlo hu.le) ((le_div_iff₀ hu).mp hupp) 4
#print axioms fourth_scale
#print axioms residual_small
end Trinomial.Uniform
