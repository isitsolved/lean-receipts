import HLaws
namespace Han.Cert
open Polynomial

theorem laws_initial {g : ℕ → ℤ} (hg : Model g) : Laws (table g 0) := by
  have g1 : g 1 = -2 := by simpa [hg.zero] using hg.odd 0
  have g2 : g 2 = -3 := by simpa [prev, hg.zero, g1] using hg.even 1
  have g3 : g 3 = 4 := by simpa [g1] using hg.odd 1
  have g4 : g 4 = -1 := by simpa [prev, g2, g1] using hg.even 2
  have g5 : g 5 = 6 := by simpa [g2] using hg.odd 2
  have h (i : ℕ) : col g 1 i = prev g i := by simp [col, E]
  have z (i : ℕ) : col g 0 i = 0 := by simp [col, E]
  constructor <;> simp only [table, P_zero, Q_zero, one_mul, mul_zero, h, z] <;>
    norm_num [prev, hg.zero, g1, g2, g3, g4, g5]

end Han.Cert
