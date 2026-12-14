import ReducedGrowth

/-! Effective finite boxes for every fixed reduced exponent, not a
uniform finite box. This is a consequence of §§2 and 4 alone. -/
noncomputable section
open Polynomial Real Trinomial.FinalWindow
namespace Trinomial.FiniteApplication
variable {p N k E L H m : ℕ} {s : ℤ}

def cap (e : ℕ) : ℕ := 100*e^3*(62+6*Nat.log 2 e)^5

lemma logarithm_ceiling {x : ℝ} (hx : 0 < x) (he : 1 ≤ E)
    (hm : 6 ≤ log (2*x)) (hg : x < 100*(E:ℝ)^3*log (2*x)^5) :
    log (2*x) ≤ 62+6*(Nat.log 2 E:ℝ) := by
  let M := log (2*x)
  have hp : 0 < M := by change 6 ≤ M at hm; linarith
  have h2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have hc := log_le_log (by norm_num : (0:ℝ)<200) (by norm_num : (200:ℝ) ≤ 2^8)
  have hd := log_le_log (by norm_num : (0:ℝ)<10) (by norm_num : (10:ℝ) ≤ 2^4)
  rw [log_pow] at hc hd
  norm_num at hc hd
  have ht := log_le_sub_one_of_pos (by positivity : (0:ℝ)< M/10)
  rw [log_div hp.ne' (by norm_num)] at ht
  have he' : (0:ℝ) < E := by exact_mod_cast he
  have he1 := log_le_log he'
    (by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) E).le :
        (E:ℝ) ≤ 2^(Nat.log 2 E+1))
  rw [log_pow,Nat.cast_add_one] at he1
  have hE : log (E:ℝ) ≤ Nat.log 2 E + (1:ℝ) := he1.trans
    (mul_le_of_le_one_right (by positivity) (by linarith))
  have h : 2*x ≤ 200*(E:ℝ)^3*M^5 := by
    change x < 100*(E:ℝ)^3*M^5 at hg
    linarith
  have hh := log_le_log (by positivity) h
  rw [log_mul (by positivity) (by positivity : M^5 ≠ 0),
    log_mul (by norm_num) (by positivity : (E:ℝ)^3 ≠ 0),log_pow,log_pow] at hh
  change M ≤ _ at hh ⊢
  norm_num at hh
  linarith

theorem effective_degree (hr : (p,s,N,k) ∈ remaining) (hN : N=L*E) (hk : k=L*H) :
    N < cap E := by
  have hn : 0 < N := hr.2.2.1
  have hp : 0 < (N:ℝ) := by positivity
  have he : 1 ≤ E := Nat.pos_of_ne_zero (by intro h;rw [hN,h,mul_zero] at hn;omega)
  by_cases hm : 6 ≤ log (2*(N:ℝ))
  · have hg := size_obstruction hr hN hk hm
    have h := logarithm_ceiling hp he hm hg
    have hx : (N:ℝ) < 100*(E:ℝ)^3*(62+6*(Nat.log 2 E:ℝ))^5 := hg.trans_le (by
      have : 0 ≤ log (2*(N:ℝ)) := by linarith
      gcongr)
    unfold cap
    exact_mod_cast hx
  · have h : N < 2^12 := by
      have hh : log (N:ℝ) < log ((2:ℝ)^12) := by
        rw [log_pow]
        have hd := log_le_log hp (by linarith : (N:ℝ) ≤ 2*N)
        norm_num
        linarith [log_half (le_refl 2)]
      exact_mod_cast (log_lt_log_iff hp (by norm_num)).mp hh
    apply h.trans_le
    unfold cap
    calc
      _ ≤ 100*1^3*(62:ℕ)^5 := by norm_num
      _ ≤ _ := by gcongr;omega

theorem effective_original (hr : (p,m,k) ∈ counterexamples) :
    2*m < cap (m/m.gcd k) := by
  have h1 : 2*m = 2*m.gcd k * (m/m.gcd k) := by
    rw [mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left m k)]
  have h2 : 2*k = 2*m.gcd k * (k/m.gcd k) := by
    rw [mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_right m k)]
  exact effective_degree ((mem_iff p m k).mp hr).2 h1 h2

theorem irreducible_above_cap (hp : p.Prime) (hp3 : 3 ≤ p) (hm : 0 < m)
    (hk : 0 < k) (h : cap (m/m.gcd k) ≤ 2*m) :
    Irreducible (X*(X^2+1)^m + C ((p:ℚ)^k) : ℚ[X]) := by
  by_contra hc
  exact h.not_gt (effective_original (p:=p) (m:=m) (k:=k) ⟨hp,hp3,hm,hk,hc⟩)

#print axioms effective_degree
#print axioms effective_original
#print axioms irreducible_above_cap
end Trinomial.FiniteApplication
