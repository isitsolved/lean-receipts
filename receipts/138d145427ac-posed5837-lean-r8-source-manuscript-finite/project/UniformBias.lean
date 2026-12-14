import FourierData

/-! §5. A single cutoff controls the second radial replacement uniformly.
The factor λ in the error is paired with the geometric tail denominator. -/
noncomputable section
open Polynomial Real Trinomial.FiniteApplication Trinomial.FourierTrace
namespace Trinomial.Uniform
variable {p N k n : ℕ} {A : ℤ[X]} {M E L U : ℝ}

def cutoff (E M : ℝ) := ⌈100*E*M⌉₊

private lemma ranges (d : Base p N k n A M E L U) :
    1 ≤ M ∧ 1 ≤ E ∧ 1 ≤ L ∧ 1 ≤ U ∧ 1 ≤ (N:ℝ) := by
  have hm : 1 ≤ M := by linarith [d.big]
  have he : 1 ≤ E := (one_le_pow₀ hm).trans d.elo
  refine ⟨hm,he,d.oneL,d.oneU,?_⟩
  rw [d.shape]
  exact one_le_mul_of_one_le_of_one_le d.oneL he

lemma lamE_bounds (d : Base p N k n A M E L U) :
    1/4 ≤ lam p N k * E ∧ lam p N k * E ≤ 3*M := by
  obtain ⟨hm,he,hl,_,hn⟩ := ranges d
  have he0 : 0 ≤ E := by linarith
  have hmn : 0 ≤ M := by linarith
  have hp : 0 < (N:ℝ)+1 := by positivity
  rw [lam,div_mul_eq_mul_div,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor
  · have hh := mul_le_mul_of_nonneg_right d.blo he0
    nlinarith [d.shape]
  · have hh := mul_le_mul_of_nonneg_right d.bhi he0
    linarith [congrArg (fun x : ℝ => 3*M*x) d.shape]

lemma cutoff_bounds (d : Base p N k n A M E L U) :
    ((n+cutoff E M : ℕ):ℝ) ≤ E*M^2 ∧ ((n+cutoff E M : ℕ):ℝ) ≤ N*M^2 := by
  obtain ⟨hm,he,hl,_,_⟩ := ranges d
  have he0 : 0 < E := by linarith
  have hm0 : 0 < M := by linarith
  have hhi := Nat.ceil_lt_add_one (by positivity : 0 ≤ 100*E*M)
  have hmul : M^2+1 ≤ E*M := by
    have h3 : M^2 ≤ E := (pow_le_pow_right₀ hm (by decide : 2 ≤ 10)).trans d.elo
    nlinarith [d.big]
  have haux := mul_le_mul_of_nonneg_left (by linarith [d.big] : 101 ≤ M)
    (by positivity : 0 ≤ E*M)
  have h1 : ((n+cutoff E M : ℕ):ℝ) ≤ E*M^2 := by
    rw [Nat.cast_add,cutoff]
    linarith [d.nhi]
  have hen : E ≤ (N:ℝ) := d.shape.symm ▸ le_mul_of_one_le_left he0.le hl
  exact ⟨h1,h1.trans (mul_le_mul_of_nonneg_right hen (sq_nonneg M))⟩

lemma cutoff_scale (d : Base p N k n A M E L U) :
    scale A N * √((n+cutoff E M : ℕ):ℝ) ≤ E*M^2*U^2 := by
  obtain ⟨hm,he,_,_,_⟩ := ranges d
  have he0 : 0 < E := by linarith
  have hm0 : 0 < M := by linarith
  have hs : √(N:ℝ) * √((n+cutoff E M : ℕ):ℝ) ≤ E*M*U^2 := by
    rw [←sqrt_mul (by positivity),sqrt_le_iff]
    refine ⟨by positivity,(mul_le_mul_of_nonneg_left (cutoff_bounds d).1
      (by positivity : 0 ≤ (N:ℝ))).trans_eq ?_⟩
    rw [d.shape,←d.fourth]
    ring
  refine (mul_le_mul_of_nonneg_right d.scaleN (by positivity :
    0 ≤ √((n+cutoff E M : ℕ):ℝ))).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hs hm0.le).trans_eq ?_
  ring

lemma cutoff_head (d : Base p N k n A M E L U) :
    let J := cutoff E M
    n * lam p N k * (scale A N * √((n+J : ℕ):ℝ)) * (1+log ((n+J:ℕ):ℝ)) ≤
      9*M^6*U^2 := by
  obtain ⟨hm,he,_,_,hN⟩ := ranges d
  obtain ⟨s,hr,_⟩ := d.tuple
  have ht := lam_pos hr
  have hn : 1 ≤ ((n+cutoff E M:ℕ):ℝ) := by
    exact_mod_cast (show 1 ≤ n+cutoff E M from d.nlo.trans (Nat.le_add_right _ _))
  have hlog : 1+log ((n+cutoff E M:ℕ):ℝ) ≤ 3*M := by
    have hN0 : 0 < (N:ℝ) := by linarith
    have hm0 : 0 < M := by linarith
    have hh := log_le_log (by linarith : 0 < ((n+cutoff E M:ℕ):ℝ)) (cutoff_bounds d).2
    rw [log_mul hN0.ne' (pow_ne_zero _ hm0.ne'),log_pow,Nat.cast_ofNat] at hh
    have hmass := log_le_log hN0 (by linarith : (N:ℝ) ≤ 2*N)
    linarith [d.mass,Real.log_le_sub_one_of_pos hm0]
  have hl0 := log_nonneg hn
  have hs0 : 0 ≤ scale A N := by unfold scale; positivity
  have he0 : 0 < E := by linarith
  have hm0 : 0 < M := by linarith
  dsimp only
  calc
    _ ≤ M^2 * lam p N k * (E*M^2*U^2) * (3*M) := by
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right d.nhi ht.le)
        (cutoff_scale d) (by positivity) (by positivity)) hlog (by linarith) (by positivity)
    _ = (lam p N k * E) * (3*M^5*U^2) := by ring
    _ ≤ 3*M * (3*M^5*U^2) :=
      mul_le_mul_of_nonneg_right (lamE_bounds d).2 (by positivity)
    _ = _ := by ring

lemma geometric_cost (x : ℝ) (hx : 0 < x) :
    x * (1-exp (-x/3))⁻¹ ≤ x+3 := by
  have hr : 0 < 1-exp (-x/3) := sub_pos.mpr
    (exp_lt_one_iff.mpr (by linarith))
  rw [mul_inv_le_iff₀ hr]
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (x/3)) (exp_pos (-x/3)).le
  rw [←exp_add,show -x/3+x/3 = 0 by ring,exp_zero] at h
  linarith

lemma cutoff_decay (d : Base p N k n A M E L U) :
    envelope p N k ^ (cutoff E M + 1) ≤ (2*(N:ℝ))⁻¹ := by
  obtain ⟨hm,he,_,_,hn⟩ := ranges d
  obtain ⟨s,hr,_⟩ := d.tuple
  have ht := lam_pos hr
  have h1 := mul_le_mul_of_nonneg_right (Nat.le_ceil (100*E*M)) ht.le
  have h2 := mul_le_mul_of_nonneg_right (lamE_bounds d).1
    (by linarith : 0 ≤ M)
  have hN : 0 < 2*(N:ℝ) := by linarith
  have hid : (2*(N:ℝ))⁻¹ = exp (-M) := by rw [exp_neg,d.mass,exp_log hN]
  rw [envelope,←exp_nat_mul,hid,exp_le_exp,Nat.cast_add,Nat.cast_one,cutoff]
  linarith

lemma cutoff_tail (d : Base p N k n A M E L U) :
    n * lam p N k * A.natDegree * envelope p N k ^ (cutoff E M+1) *
      (1-envelope p N k)⁻¹ ≤ 6*M^3 := by
  obtain ⟨hm,he,_,_,hn⟩ := ranges d
  obtain ⟨s,hr,ha⟩ := d.tuple
  have ht := lam_pos hr
  have ht1 : lam p N k ≤ 3*M :=
    (le_mul_of_one_le_right ht.le he).trans (lamE_bounds d).2
  have ht2 : lam p N k * (1-envelope p N k)⁻¹ ≤ 6*M := by
    exact (geometric_cost _ ht).trans (by linarith)
  have hv : 0 < envelope p N k := exp_pos _
  have hd : (A.natDegree:ℝ) ≤ N := by exact_mod_cast ha.small
  have hbd : A.natDegree * envelope p N k ^ (cutoff E M+1) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (cutoff_decay d)
      (by positivity : 0 ≤ (A.natDegree:ℝ))).trans ?_
    rw [mul_inv_le_iff₀ (by linarith : 0 < 2*(N:ℝ))]
    linarith
  have hm0 : 0 < M := by linarith
  calc
    _ = (lam p N k * (1-envelope p N k)⁻¹) *
        (n * (A.natDegree * envelope p N k ^ (cutoff E M+1))) := by ring
    _ ≤ (6*M) * (M^2 * 1) := by
      exact mul_le_mul ht2 (mul_le_mul d.nhi hbd (by positivity) (by positivity))
        (by positivity) (by positivity)
    _ = _ := by ring

theorem bias_cutoff (d : Base p N k n A M E L U) :
    biasBound p N k n (cutoff E M) A ≤ M^12*U^2 := by
  obtain ⟨hm,_,_,hu,_⟩ := ranges d
  have hp := pow_le_pow_right₀ hm (by decide : 3 ≤ 6)
  have hu1 : 1 ≤ U^2 := one_le_pow₀ hu
  have ht : M^3 ≤ M^6*U^2 := hp.trans
    (le_mul_of_one_le_right (by positivity) hu1)
  have h15 : 15 ≤ M^6 :=
    (by linarith [d.big] : 15 ≤ M).trans (le_self_pow₀ hm (by decide))
  unfold biasBound
  calc
    _ ≤ 9*M^6*U^2 + 6*M^3 := add_le_add (cutoff_head d) (cutoff_tail d)
    _ ≤ 15*(M^6*U^2) := by linarith
    _ ≤ M^6*(M^6*U^2) := mul_le_mul_of_nonneg_right h15 (by positivity)
    _ = _ := by ring

theorem bias_small (d : Base p N k n A M E L U) :
    ∃ J : ℕ, biasBound p N k n J A ≤ M^12*U^2 :=
  ⟨cutoff E M,bias_cutoff d⟩

#print axioms bias_small
end Trinomial.Uniform
