import Erdos404.Q2Reduced
open scoped Classical
open Finset Erdos404.Strip
namespace Erdos404.Three.Reduced
noncomputable section
set_option maxHeartbeats 1200000

lemma exponents {M L : ℕ} (lo : 2147483649 ≤ L)
    (eq : M = L-1+2*(L/4010-12)) :
    (M+2)*10000 + (L+1)*873 ≤ 380*(rows M*10000/233) := by
  have h := cap_small (by omega : 2147483648 ≤ M)
  unfold rows
  omega

lemma power {M L Y C : ℕ} (lo : 2147483649 ≤ L)
    (eq : M = L-1+2*(L/4010-12)) (small : Y < 3^(L+1))
    (h : 2^M < 4*(C * 6^(M-rows M))) :
    Y^873 < C^10000 := by
  have h6 : 6^(rows M) < 3^(M+2)*C := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ (6:ℕ)^(M-rows M) from Nat.zero_le _)
    rw [← pow_add,Nat.add_sub_of_le (by unfold rows;omega : rows M ≤ M)]
    rw [show (6:ℕ)^M=3^M*2^M by rw [← mul_pow];rfl,pow_add]
    refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h (by positivity : 0 < 3^M)) ?_
    calc
      _ = (3^M*4*C)*6^(M-rows M) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by decide : 4 ≤ 3^2)))
  have bound : 3^((M+2)*10000+(L+1)*873) ≤ (6^rows M)^10000 := by
    refine (Nat.pow_le_pow_right (by decide : 0 < 3) (exponents lo eq)).trans ?_
    rw [pow_mul,← pow_mul (6:ℕ)]
    refine (Nat.pow_le_pow_left (by decide +kernel : 3^380 ≤ 6^233) _).trans ?_
    rw [← pow_mul (6:ℕ)]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_div_le _ _)
  have hh := bound.trans_lt (Nat.pow_lt_pow_left h6 (by omega : 10000 ≠ 0))
  rw [pow_add,mul_pow,← pow_mul] at hh
  have ht : 3^((L+1)*873) < C^10000 := Nat.lt_of_mul_lt_mul_left hh
  rw [pow_mul] at ht
  exact (Nat.pow_le_pow_left small.le _).trans_lt ht

def Rich (Y M x : ℕ) := ∃ U : Finset (Finset ℕ), Y^873 < U.card^10000 ∧
    ∀ S ∈ U, (∀ n ∈ S, (x < n ∧ n ≤ x+3*M+5) ∧ ¬target M x ∣ n.factorial) ∧
      target M x ∣ x.factorial + ∑ n ∈ S, n.factorial

theorem rich3 {Y : ℕ} (h : 2147483649 ≤ Nat.log 3 Y) :
    let M := Nat.log 3 Y - 1 + 2*(Nat.log 3 Y / 4010 - 12)
    floorRate 3 2147483648 ≤ (((Icc 1 Y).filter (Rich Y M)).card:ℝ)/Y := by
  intro M
  refine (reduced3 h).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨u,U,c,v⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨u,U,power h rfl (Nat.lt_pow_succ_log_self (by decide : 1 < 3) Y) c,v⟩
end
end Erdos404.Three.Reduced
