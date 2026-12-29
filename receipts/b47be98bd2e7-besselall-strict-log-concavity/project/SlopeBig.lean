import SlopeLift
import SlopeProp
import SlopeSmall

namespace BesselSlope
noncomputable section
set_option maxHeartbeats 3600000

lemma G_total (t : ℝ) (N : ℕ) :
    ∀ m k : ℕ, k+m=N → 1 ≤ k → 2 ≤ m → 3*((k:ℝ)+m)-5 ≤ t →
      R t k m * G t k m ≤ G t (k+1) (m-1) := by
  induction N using Nat.strong_induction_on with
  | h N outer =>
    intro m
    induction m using Nat.strong_induction_on with
    | h m inner =>
      intro k heq hk hm ht
      have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
      have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
      have ht' : 0 < t := by linarith
      by_cases hk1 : k = 1
      · subst k
        rw [G_one_left ht' (by omega), mul_one]
        have hc := G_ge_C ht' (k:=1+1) (m:=m-1) (by omega) (by omega)
        rw [Nat.cast_sub (by omega : 1 ≤ m)] at hc
        push_cast at hc ⊢
        exact le_trans (R_first ht' hm') (by norm_num; exact hc)
      have hk2 : (2:ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
      have hg : R t ((k:ℝ)-1) m * G t (k-1) m ≤ G t k (m-1) := by
        have h := outer (k-1+m) (by omega) m (k-1) rfl (by omega) hm
        rw [Nat.cast_sub hk,Nat.cast_one,Nat.sub_add_cancel hk] at h
        exact h (by linarith)
      have hs : 1 ≤ R t ((k:ℝ)+1) ((m:ℝ)-1) :=
        R_ge_one (by linarith) (by linarith) (by linarith)
      have hne : 2 ≤ m-1 → R t ((k:ℝ)+1) ((m:ℝ)-1) * G t (k+1) (m-1) ≤
          G t (k+2) (m-1-1) := by
        intro h
        have h0 := inner (m-1) (by omega) (k+1) (by omega) (by omega) h
        rw [Nat.cast_add,Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one] at h0
        exact h0 (by linarith)
      have hH : C ((k:ℝ)+1) ((m:ℝ)-1) ≤ G t (k+1) (m-1) := by
        have h := G_ge_C ht' (k:=k+1) (m:=m-1) (by omega) (by omega)
        rw [Nat.cast_add,Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one] at h
        exact h
      have hH' := G_gt_one ht' (k:=k+1) (m:=m-1) (by omega) (by omega)
      have hR : 1 ≤ R t k m := R_ge_one hk' (by linarith) (by linarith)
      have hT : 1 ≤ R t ((k:ℝ)-1) m := R_ge_one (by linarith) (by linarith) (by linarith)
      have hE : 1 ≤ E t k := E_ge_one ht' hk2
      have hF : 1 ≤ E t ((k:ℝ)+1) := E_ge_one ht' (by linarith)
      have hB : 1 + E t ((k:ℝ)+1) * (R t ((k:ℝ)-1) m * G t (k-1) m) *
          (1-1/(R t ((k:ℝ)+1) ((m:ℝ)-1)*G t (k+1) (m-1))) ≤ G t (k+1) (m-1) := by
        refine le_trans ?_ (G_next ht' hk hm hs hne)
        have hpos : 1 ≤ R t ((k:ℝ)+1) ((m:ℝ)-1)*G t (k+1) (m-1) :=
          one_le_mul_of_one_le_of_one_le hs hH'.le
        exact add_le_add_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hg (zero_le_one.trans hF)) (sub_nonneg.mpr
            ((div_le_iff₀ (zero_lt_one.trans_le hpos)).mpr (by simpa)))) _
      have hrec : G t k m = 1+E t k*G t (k-1) m*(1-1/G t (k+1) (m-1)) := by
        have h := G_step ht' (k:=k-1) (m:=m-1) (by omega) (by omega)
        rw [Nat.sub_add_cancel hk, Nat.sub_add_cancel (by omega : 1 ≤ m),
            show k-1+2=k+1 by omega, Nat.cast_sub hk, Nat.cast_one, sub_add_cancel] at h
        exact h
      rw [hrec]
      exact propagate hH' hR hs hT hE hF hB (lifted hk2 hm' ht hH)

lemma ratio_step {t : ℝ} {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m)
    (ht : 3*((k:ℝ)+m)-5 ≤ t) :
    ratio t (k+1) (m-1) - ratio t k m ≤ 1 / ((k:ℝ)+m) := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have ht' : 0 < t := by linarith
  have hA := G_total t (k+m) m k rfl hk hm ht
  have hp := G_pos ht' (k:=k+1) (m:=m-1) (by omega)
  have hq := G_pos ht' (k:=k) (m:=m) hk
  have hB := B_pos ht' hk' (by linarith : (1:ℝ) ≤ m)
  have hC : C ((k:ℝ)+1) ((m:ℝ)-1) ≤ G t (k+1) (m-1) := by
    have h := G_ge_C ht' (k:=k+1) (m:=m-1) (by omega) (by omega)
    rw [Nat.cast_add,Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one] at h
    exact h
  have hp' : 0 < (k:ℝ)+m := by linarith
  unfold ratio
  rw [Nat.cast_add,Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one]
  calc
    _ ≤ (B t ((k:ℝ)+1) ((m:ℝ)-1) - R t k m * B t k m) / G t (k+1) (m-1) := by
        rw [sub_div]
        refine sub_le_sub_left ?_ _
        rw [div_le_div_iff₀ hp hq]
        simpa [mul_assoc,mul_left_comm,mul_comm] using mul_le_mul_of_nonneg_left hA hB.le
    _ ≤ (C ((k:ℝ)+1) ((m:ℝ)-1) / ((k:ℝ)+m)) / G t (k+1) (m-1) :=
        div_le_div_of_nonneg_right (slope_aux hk' hm' ht) hp.le
    _ ≤ _ := by
        rw [div_le_iff₀ hp,div_mul_eq_mul_div,one_mul]
        exact div_le_div_of_nonneg_right hC hp'.le

end
end BesselSlope
