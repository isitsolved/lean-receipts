import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CapRootGap101
open Polynomial
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {a:ℂ} {u m v A:ℝ} {p q:Polynomial ℂ} {j i d:ℕ}

def w (p:Polynomial ℂ) (u:ℝ) (i:ℕ) := ‖p.coeff i‖*u^i
def top (p:Polynomial ℂ) (u m:ℝ) (j:ℕ) :=
  0<w p u j ∧ ∀ i, i≠j → m*w p u i ≤ w p u j

theorem pos (p:Polynomial ℂ) (i:ℕ) (hu:0<u) : 0≤w p u i := by
  unfold w
  positivity

theorem top.max (h:top p u m j) (hu:0<u) (hm:1≤m) (i:ℕ) : w p u i≤w p u j := by
  by_cases he:i=j
  · rw [he]
  exact (le_mul_of_one_le_left (pos _ _ hu) hm).trans (h.2 _ he)

theorem step (p:Polynomial ℂ) (a:ℂ) (i:ℕ) (hu:0<u) :
    let x:=w ((X-C a)*p) u i
    let r:=w (X*p) u i
    let l:=‖a‖*w p u i
    x≤r+l ∧ r≤x+l ∧ l≤x+r := by
  simp only [w,sub_mul,coeff_sub,coeff_C_mul]
  have z:=pow_nonneg hu.le i
  have h:=mul_le_mul_of_nonneg_right (norm_sub_le ((X*p).coeff i) (a*p.coeff i)) z
  have h₁:=mul_le_mul_of_nonneg_right (norm_sub_norm_le ((X*p).coeff i) (a*p.coeff i)) z
  have h₂:=mul_le_mul_of_nonneg_right (norm_sub_norm_le (a*p.coeff i) ((X*p).coeff i)) z
  rw [norm_sub_rev] at h₂
  rw [norm_mul] at h h₁ h₂
  exact ⟨by linarith only [h],by linarith only [h₁],by linarith only [h₂]⟩

theorem shift (p:Polynomial ℂ) (i:ℕ) :
    w (X*p) u (i+1)=u*w p u i := by
  rw [w,coeff_X_mul,w,pow_succ]
  ring
theorem zero (p:Polynomial ℂ) : w (X*p) u 0=0 := by simp [w]
theorem top.X (h:top p u m j) (hu:0<u) :
    top (Polynomial.X*p) u m (j+1) := by
  refine ⟨by rw [shift];exact mul_pos hu h.1,?_⟩
  intro i hi
  cases i with
  | zero => rw [zero,mul_zero];exact pos _ _ hu
  | succ i =>
    rw [shift,shift,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.2 i (by omega)) hu.le

theorem pay {x y z b c u:ℝ} (hm:1≤m) (hx:0<x)
    (hz:4*m*z≤x) (main:x≤b+z) (off:c≤y+u) (hy':4*m*y≤x) (hu:4*m*u≤x)
    (hn:0≤z) : 0<b ∧ m*c≤b := by
  have hmz:=mul_le_mul_of_nonneg_right hm hn
  have hmm:=mul_le_mul_of_nonneg_left off (show 0≤m by linarith only [hm])
  constructor <;> linarith

theorem small (h:top p u (4*m) j) (hu:0<u) (hm:1≤m) (ha:4*m*‖a‖≤u) :
    top ((X-C a)*p) u m (j+1) := by
  have k:=h.X hu
  have hs (i:ℕ) : 4*m*(‖a‖*w p u i)≤w (X*p) u (j+1) := by
    rw [shift,←mul_assoc]
    exact mul_le_mul ha (h.max hu (by linarith) i) (pos _ _ hu) hu.le
  have rr (i:ℕ) (hi:i≠j+1) := pay hm k.1
    (hs (j+1)) (step p a (j+1) hu).2.1 (step p a i hu).1 (k.2 i hi) (hs i)
    (mul_nonneg (norm_nonneg _) (pos _ _ hu))
  exact ⟨(rr 0 (by omega)).1,fun i hi=>(rr i hi).2⟩

theorem large (h:top p u (4*m) j) (hu:0<u) (hm:1≤m) (ha:4*m*u≤‖a‖) :
    top ((X-C a)*p) u m j := by
  have hp:0<‖a‖:=lt_of_lt_of_le (by positivity) ha
  have hs (i:ℕ) : 4*m*w (X*p) u i≤‖a‖*w p u j := by
    cases i with
    | zero => rw [zero,mul_zero];exact mul_nonneg hp.le h.1.le
    | succ i =>
      rw [shift,←mul_assoc]
      exact mul_le_mul ha (h.max hu (by linarith) i) (pos _ _ hu) hp.le
  have rr (i:ℕ) (hi:i≠j) := pay hm (mul_pos hp h.1)
    (hs j) (step p a j hu).2.2 ((step p a i hu).1.trans_eq (add_comm _ _))
    (by rw [mul_left_comm];exact mul_le_mul_of_nonneg_left (h.2 i hi) hp.le) (hs i)
    (pos _ _ hu)
  exact ⟨(rr (j+1) (by omega)).1,fun i hi=>(rr i hi).2⟩
theorem gap (hu:0<u) (hv:u≤v) (hm:1≤m) (ha:4^d*m≤A)
    (np:p≠0) (hd:p.natDegree≤d)
    (avoid:∀a:ℂ,p.eval a=0 → A*‖a‖≤u ∨ A*v≤‖a‖) :
    ∃j≤d, top p u m j ∧ top p v m j := by
  induction d generalizing m p with
  | zero =>
    refine ⟨0,le_rfl,?_⟩
    have hp : p=C (p.coeff 0) := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd)
    have he:p.coeff 0 ≠ 0:=by
      intro hz
      apply np
      rw [hp,hz,map_zero]
    have go (r:ℝ) : top p r m 0:=by
      refine ⟨by simpa [w] using norm_pos_iff.mpr he,?_⟩
      intro i hi
      rw [hp]
      simp [w,coeff_C,hi]
    exact ⟨go _,go _⟩
  | succ d ih =>
    by_cases low:p.natDegree≤d
    · obtain ⟨i,hi,w⟩:=ih hm (le_trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤4) (Nat.le_succ d))
        (show 0≤m by linarith)) ha) np low avoid
      exact ⟨i,by omega,w⟩
    have nd:p.degree≠0:=fun h=>low (le_trans
      (le_of_eq (natDegree_eq_zero_iff_degree_le_zero.mpr h.le)) (Nat.zero_le d))
    obtain ⟨a,hroot⟩:=IsAlgClosed.exists_root p nd
    have hrad:=avoid _ hroot
    obtain ⟨q,hq⟩:=dvd_iff_isRoot.mpr hroot
    rw [hq] at np hd avoid ⊢
    have qn:q≠0:=right_ne_zero_of_mul np
    rw [natDegree_mul (left_ne_zero_of_mul np) qn,natDegree_X_sub_C] at hd
    have grow:4^d*(4*m)≤A:=by rw [←mul_assoc,←pow_succ]; exact ha
    obtain ⟨i,hi,h₁,h₂⟩:=ih (by linarith only [hm]:1≤4*m) grow qn (by omega)
      (fun x hx=>avoid x (by rw [eval_mul,hx,mul_zero]))
    have h₀:4*m≤A:=(le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (by norm_num: (1:ℝ)≤4) (n:=d))).trans grow
    have hv':0<v:=lt_of_lt_of_le hu hv
    rcases hrad with small'|large'
    · have h:4*m*‖a‖≤u:=(mul_le_mul_of_nonneg_right h₀ (norm_nonneg _)).trans small'
      exact ⟨i+1,by omega, small h₁ hu hm h,small h₂ hv' hm (h.trans hv)⟩
    have h:4*m*v≤‖a‖:=(mul_le_mul_of_nonneg_right h₀ hv'.le).trans large'
    exact ⟨i,by omega,large h₁ hu hm ((mul_le_mul_of_nonneg_left hv (by positivity)).trans h),
      large h₂ hv' hm h⟩
end
end CapRootGap101
#print axioms CapRootGap101.step
#print axioms CapRootGap101.small
#print axioms CapRootGap101.large
#print axioms CapRootGap101.gap
