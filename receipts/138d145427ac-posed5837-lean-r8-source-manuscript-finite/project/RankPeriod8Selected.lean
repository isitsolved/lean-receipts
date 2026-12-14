import RankPeriod8Rank
import FinitenessFrontier

/-! From a selected frame to the complete uniform window, including
a degree bound for the smaller side and polynomial versions of (15),(18). -/
noncomputable section
namespace Trinomial.PeriodTwelve.RankEight.UniformWindow
open Polynomial Real Trinomial.FiniteApplication Trinomial.Residues
open Trinomial.RankWindow Trinomial.Uniform Trinomial.FourierTrace Trinomial.FinalWindow

variable {p N k L E r J u : ℕ} {σ : ℤ} {A B : ℤ[X]} {U : ℝ}

theorem of_selected (hr : (p,σ,N,k) ∈ remaining) (hm : 100000000 ≤ Mlog N)
    (f : Selected p σ N k A B L E r u) (hj : (J:ℝ) ≤ Mlog N ^ 2) :
    ∃ U, UniformWindow p N k L E r J σ B U := by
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
  have hdB : (B.natDegree:ℝ) ≤ (E:ℝ)^2*Mlog N^5 :=
    le_trans (by exact_mod_cast f.smaller : (B.natDegree:ℝ) ≤ A.natDegree+1) h2
  have hL := growth_L hr hm f he hl hdB
  obtain ⟨U,hu,hf,hrel⟩ := fourth_scale hr f.first f.unit f.splitN f.splitk hm hL hd
  refine ⟨U,hr,f.chosen,f.splitN,f.splitk,hm,hL,hl,hdB,hu,hf,hrel,?_,hj⟩
  have hp : p.Prime := hr.1
  have hr' : (r:ℝ) ≤ 6*Mlog N := by
    change log ((p:ℝ)^r) ≤ 3*Mlog N at hl
    rw [log_pow] at hl
    nlinarith [log_half (by exact_mod_cast hp.two_le : (2:ℝ) ≤ p),Nat.cast_nonneg (α:=ℝ) r]
  have hlt : (r:ℝ)*J < E := by
    calc
      _ ≤ 6*Mlog N*Mlog N^2 := by gcongr
      _ < Mlog N*Mlog N*Mlog N^2 := by gcongr;linarith
      _ = Mlog N^4 := by ring
      _ ≤ _ := (pow_le_pow_right₀ h1 (by decide : 4 ≤ 10)).trans he
  rw [f.splitk,f.splitN,mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left (by exact_mod_cast hlt) (lt_trans f.positive f.proper)

variable (w : UniformWindow p N k L E r J σ B U)
include w

theorem ratio (f : Selected p σ N k A B L E r u) :
    1 ≤ alpha E L * Mlog N ^ 40 := by
  have hl : 0 < (L:ℝ) := by exact_mod_cast w.lpos
  rw [alpha,div_mul_eq_mul_div,le_div_iff₀ hl,one_mul]
  exact (ratio_and_mass w.hr w.hm f).1.le

theorem center_le (f : Selected p σ N k A B L E r u) :
    traceCenter B N ≤ 2/3 := by
  have hN : 2 ≤ N := by
    have he := w.epos
    have hL : 2 ≤ L := by have := f.positive;have := f.proper;omega
    rw [w.hN]
    exact hL.trans (Nat.le_mul_of_pos_right _ he)
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hf : 2*(B.natDegree:ℝ) ≤ N+2 := by exact_mod_cast f.half
  unfold traceCenter
  rw [div_le_iff₀ (by positivity)]
  linarith


omit w in
lemma degree_from_first {s L E M l : ℝ}
    (hs : 1 ≤ s) (hL : 1 ≤ L) (he : 1 ≤ E) (hm : 100000000 ≤ M)
    (hl' : l ≤ 3*M)
    (h : s/(L*E+1)/2 ≤ 10000*l*(√(s*M)+1)/E) :
    s ≤ L^2*M^5 := by
  have hm1 : 1 ≤ M := by linarith
  have hs0 : 0 < s := by linarith
  have he0 : 0 < E := by linarith
  have hs1 : 1 ≤ √(s*M) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith)
  rw [div_div,div_le_div_iff₀ (by positivity) he0] at h
  have h1 : s ≤ L*M^2*√(s*M) := by
    apply le_of_mul_le_mul_right _ he0
    calc
      _ ≤ 10000*l*(√(s*M)+1)*(2*(L*E+1)) := by linarith
      _ ≤ 10000*(3*M)*(2*√(s*M))*(2*(2*(L*E))) := by gcongr <;> nlinarith
      _ = L*(240000*M)*√(s*M)*E := by ring
      _ ≤ _ := by gcongr;nlinarith
  apply le_of_mul_le_mul_right _ hs0
  have h2 := pow_le_pow_left₀ hs0.le h1 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at h2
  rw [← pow_two]
  exact h2.trans_eq (by ring)

theorem seven (f : Selected p σ N k A B L E r u) :
    (B.natDegree:ℝ) ≤ (L:ℝ)^2*Mlog N^5 := by
  have hm := w.mpos
  have he : 1 ≤ (E:ℝ) := by exact_mod_cast w.epos
  have hL : 1 ≤ (L:ℝ) := by exact_mod_cast w.lpos
  have hsq : ((1:ℕ):ℝ) ≤ Mlog N^2 := by rw [Nat.cast_one];exact one_le_pow₀ hm
  have h8 := uniform_eight w.hr w.ha w.hN w.hk w.hm w.e_bound w.hL w.hl w.hd
    w.hu w.hf w.hrel le_rfl hsq
  have hk : k*1 < N := by
    have hp : p.Prime := w.hr.1
    have hr' : (r:ℝ) ≤ 6*Mlog N := by
      have h := w.hl
      rw [log_pow] at h
      nlinarith [log_half (by exact_mod_cast hp.two_le : (2:ℝ) ≤ p),Nat.cast_nonneg (α:=ℝ) r]
    have hre : (r:ℝ) < E := by
      refine hr'.trans_lt (lt_of_lt_of_le ?_ w.e_bound)
      exact lt_of_lt_of_le (by nlinarith [w.hm] : 6*Mlog N < Mlog N^2)
        (pow_le_pow_right₀ hm (by decide))
    rw [mul_one,w.hk,w.hN]
    exact Nat.mul_lt_mul_of_pos_left (by exact_mod_cast hre) w.lpos
  have h10 := ten_fixed w.hr w.ha w.hN w.hk (by change 10000 ≤ Mlog N;linarith [w.hm])
    w.e_bound w.hL w.hl le_rfl hsq h8
  rw [rawD_eq w.hr w.ha hk,Nat.cast_one,mul_one,Real.sqrt_one,mul_one] at h10
  have hd := (half_distance (D:=dint B 1) (w.center_le f)).trans h10
  apply degree_from_first (degree_one_le w.ha) hL he w.hm w.hl
  rw [← Nat.cast_mul,← w.hN]
  exact hd

theorem fifteen_poly (f : Selected p σ N k A B L E r u) (n : ℕ) :
    |fourier B L n| + |sample B L n| ≤ Mlog N ^ 8*(1+n)^2 :=
  w.fifteen_power (b:=7) (w.seven f) (by decide) n

theorem size18_poly (f : Selected p σ N k A B L E r u) :
    size18 J (Mlog N) (alpha E L) (log ((p:ℝ)^r)) 20000 ≤ Mlog N^40 := by
  let M := Mlog N
  have hm : 100000000 ≤ M := w.hm
  have hm' : 1 ≤ M := by linarith
  have ha := w.ratio f
  have he := w.epos
  have hL := w.lpos
  have ha0 : 0 < alpha E L := by unfold alpha;positivity
  have hs : √(M/alpha E L) ≤ M^21 := by
    rw [Real.sqrt_le_left (by positivity),div_le_iff₀ ha0]
    calc
      _ ≤ M * (alpha E L*M^40) := le_mul_of_one_le_right (by positivity) ha
      _ = M^41 * alpha E L := by ring
      _ ≤ _ := by rw [← pow_mul];gcongr;norm_num
  have hj : (J:ℝ) ≤ M^2 := w.hj
  have hl : log ((p:ℝ)^r) ≤ 3*M := w.hl
  have hpos := w.logpos
  unfold size18
  calc
    _ ≤ 20000*(M^2)^2*(3*M)*M^21 := by gcongr
    _ = 60000*M^26 := by ring
    _ ≤ M*M^26 := by gcongr;linarith
    _ = M^27 := by ring
    _ ≤ _ := pow_le_pow_right₀ hm' (by decide)

theorem eighteen_poly (f : Selected p σ N k A B L E r u) {n : ℕ} (hi : 1 ≤ n) (hi' : n ≤ J) :
    |(dint B n:ℝ)-traceCenter B N| ≤ Mlog N^40 :=
  (w.eighteen hi hi').trans (w.size18_poly f)

#print axioms of_selected
#print axioms ratio
#print axioms center_le
#print axioms seven
#print axioms fifteen_poly
#print axioms size18_poly
#print axioms eighteen_poly
end Trinomial.PeriodTwelve.RankEight.UniformWindow

