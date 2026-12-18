import Supercongruences.Bridge

/-!
# Checked instances

Each theorem is the stated congruence at one prime `p` and level `r`, proved by exact rational
arithmetic in the kernel (`decide +kernel`, checked by the kernel; no compiled evaluation). Instances, not proofs for all `p`, `r`.
-/

namespace Supercongruences

set_option maxRecDepth 100000

theorem vanHamme51_5_1 : VanHamme51 5 1 := by
  simp only [VanHamme51, Ksum_eq_S]; decide +kernel

theorem vanHamme51_5_2 : VanHamme51 5 2 := by
  simp only [VanHamme51, Ksum_eq_S]; decide +kernel

theorem vanHamme51_5_3 : VanHamme51 5 3 := by
  simp only [VanHamme51, Ksum_eq_S]; decide +kernel

theorem vanHamme51_7_1 : VanHamme51 7 1 := by
  simp only [VanHamme51, Ksum_eq_S]; decide +kernel

theorem vanHamme51_7_2 : VanHamme51 7 2 := by
  simp only [VanHamme51, Ksum_eq_S]; decide +kernel

theorem vanHamme51_7_3 : VanHamme51 7 3 := by
  simp only [VanHamme51, Ksum_eq_S]; decide +kernel

theorem vanHamme51_11_1 : VanHamme51 11 1 := by
  simp only [VanHamme51, Ksum_eq_S]; decide +kernel

theorem vanHamme51_11_2 : VanHamme51 11 2 := by
  simp only [VanHamme51, Ksum_eq_S]; decide +kernel

theorem vanHamme51_13_1 : VanHamme51 13 1 := by
  simp only [VanHamme51, Ksum_eq_S]; decide +kernel

theorem vanHamme51_13_2 : VanHamme51 13 2 := by
  simp only [VanHamme51, Ksum_eq_S]; decide +kernel

theorem vanHamme53_5_1 : VanHamme53 5 1 := by
  simp only [VanHamme53, Ksum_eq_S]; decide +kernel

theorem vanHamme53_5_2 : VanHamme53 5 2 := by
  simp only [VanHamme53, Ksum_eq_S]; decide +kernel

theorem vanHamme53_5_3 : VanHamme53 5 3 := by
  simp only [VanHamme53, Ksum_eq_S]; decide +kernel

theorem vanHamme53_7_1 : VanHamme53 7 1 := by
  simp only [VanHamme53, Ksum_eq_S]; decide +kernel

theorem vanHamme53_7_2 : VanHamme53 7 2 := by
  simp only [VanHamme53, Ksum_eq_S]; decide +kernel

theorem vanHamme53_7_3 : VanHamme53 7 3 := by
  simp only [VanHamme53, Ksum_eq_S]; decide +kernel

theorem vanHamme53_11_1 : VanHamme53 11 1 := by
  simp only [VanHamme53, Ksum_eq_S]; decide +kernel

theorem vanHamme53_11_2 : VanHamme53 11 2 := by
  simp only [VanHamme53, Ksum_eq_S]; decide +kernel

theorem vanHamme53_13_1 : VanHamme53 13 1 := by
  simp only [VanHamme53, Ksum_eq_S]; decide +kernel

theorem vanHamme53_13_2 : VanHamme53 13 2 := by
  simp only [VanHamme53, Ksum_eq_S]; decide +kernel

end Supercongruences
