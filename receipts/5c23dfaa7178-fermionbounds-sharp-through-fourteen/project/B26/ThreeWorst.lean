import B26.Mixed
import Mathlib.Tactic.LinearCombination

/-!
Combining two adjacent contractions, the self-transfer test, and the
centered estimate at a possible largest-ratio violation.
-/
namespace B26.Color
open Finset B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {b c : ℕ} {y x : State ι} {D : ℝ}

lemma yang_move (a b c : ℕ) :
    ((a:ℝ)+1)*(b+c+1) * yang (a+1) b c =
      ((a:ℝ)+c+1)*(b+1) * yang a (b+1) c := by
  unfold yang
  rw [show a+1+b = a+b+1 by omega,show a+1+c = a+c+1 by omega,
    show a+(b+1) = a+b+1 by omega,show b+1+c = b+c+1 by omega]
  simp only [fac_succ,Nat.cast_add,mul_div_assoc']
  have ha := fac_pos a
  have hb := fac_pos b
  have hc := fac_pos c
  have hd := fac_pos (a+b+1+c)
  field_simp

lemma yang_single (b c : ℕ) :
    yang 1 b c = ((b:ℝ)+1)*(c+1)/(b+c+1) := by
  unfold yang
  rw [show 1+b = b+1 by omega, show 1+c = c+1 by omega,show b+1+c = b+c+1 by omega]
  simp only [fac_succ, Nat.cast_add, Nat.cast_zero,zero_add,fac_zero,one_mul]
  have hb := fac_pos b
  have hc := fac_pos c
  have hd := fac_pos (b+c)
  field_simp

lemma self_factor (hb : 1 ≤ b) (c : ℕ) :
    2*((b:ℝ)+c) * factor (2*b+1-2) (2*c) (2+1+2) =
      b*(c+2) * factor (2*b+1) 3 (2*c) := by
  unfold factor
  rw [show (2*b+1-2)/2=b-1 by omega,show (2*b+1)/2=b by omega,
    show 2*c/2=c by omega,show (2+1+2)/2=2 by decide,show 3/2=1 by decide,
    yang_swap b 1, ← yang_cycle]
  have e := yang_move 1 (b-1) c
  rw [Nat.sub_add_cancel hb,Nat.cast_sub hb] at e
  push_cast at e
  linarith only [e]

lemma center_factor (hb : 1 ≤ b) (c : ℕ) :
    ((b:ℝ)+1)*(c+1) * factor 3 (2*b+1-2) (2*c+2) =
      b*(c+2) * factor 3 (2*b+1) (2*c) := by
  unfold factor
  rw [show (2*b+1-2)/2=b-1 by omega,show (2*b+1)/2=b by omega,
    show (2*c+2)/2=c+1 by omega,show 2*c/2=c by omega,show 3/2=1 by decide,
    yang_single,yang_single,Nat.cast_sub hb]
  push_cast
  rw [show (b:ℝ)-1+(c+1)+1=b+c+1 by ring]
  ring

theorem Worst.three_gain (h : Worst 3 (2*b+1) (2*c) y x D) :
    cutOverlap x y = Fock.sq (wedge y x) - 1 + firstMoment y x := by
  have e := three_order h.dx x
  rw [h.orthogonal (by decide),h.nx,h.ny,(sq_zero_iff _).mpr rfl] at e
  unfold firstMoment
  linarith only [e]

theorem Worst.three_lower (h : Worst 3 (2*b+1) (2*c) y x D) (hb : 1 ≤ b) :
    ((c:ℝ)+2) * (Fock.sq (wedge y x) - 1) ≤ c * cutOverlap x y := by
  have e := h.first_two (by decide) (by omega)
  push_cast at e
  have g := h.three_gain
  unfold firstMoment at g
  linear_combination e/4 - ((c:ℝ)+2)*g

theorem Worst.three_self (h : Worst 3 (2*b+1) (2*c) y x D) (hb : 1 ≤ b) :
    2*((b:ℝ)+c)*cutOverlap x y ≤ b*(c+2)*selfEnergy y := by
  apply le_of_mul_le_mul_left _ (factor_pos (2*b+1) 3 (2*c))
  have e := mul_le_mul_of_nonneg_left (h.flip.self_transfer (by omega))
    (show 0 ≤ 2*((b:ℝ)+c) by positivity)
  rw [← mul_assoc _ (factor _ _ (2+1+2)), self_factor hb c] at e
  linarith only [e]

lemma center_scalar {b c F E S T : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (hf : 0 < F)
    (he : (b+1)*(c+1)*E = b*(c+2)*F)
    (ha : (F - F/(c+1))^2 * T ≤ E *
      (F*(3-S+T)-2*(F/(c+1))*3*F+(F/(c+1))^2*(3+2*c))) :
    (b+1)*(c+1)*c^2*T ≤ b*(c+2)*((c+1)^2*(3-S+T)-(4*c+3)*F) := by
  have e : c^2*F^2*T ≤ E*F*((c+1)^2*(3-S+T)-(4*c+3)*F) := by
    have hc' : 0 < (c+1)^2 := by positivity
    have a := mul_le_mul_of_nonneg_left ha hc'.le
    field_simp at a
    linarith only [mul_le_mul_of_nonneg_left a hf.le]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hf)
  have a := mul_le_mul_of_nonneg_left e (show 0 ≤ (b+1)*(c+1) by positivity)
  rw [← mul_assoc _ (E*F), ← mul_assoc _ E, he] at a
  linarith only [a]

theorem Worst.three_center (h : Worst 3 (2*b+1) (2*c) y x D) (hb : 1 ≤ b) :
    ((b:ℝ)+1)*(c+1)*c^2*cutOverlap x y ≤
      b*(c+2)*(((c:ℝ)+1)^2*(3-selfEnergy y+cutOverlap x y) -
        (4*c+3)*Fock.sq (wedge y x)) := by
  have hp : 0 < (b:ℝ) := by exact_mod_cast hb
  apply center_scalar (E:=D*factor 3 (2*b+1-2) (2*c+2)) hp (by positivity) h.positive
  · rw [h.sharp]
    linear_combination D * center_factor hb c
  have e := h.centered_transfer (by decide) (by omega) (Fock.sq (wedge y x) / (c+1))
  rw [h.toMaximizes.mixed,show 2-selfEnergy y+firstMoment y x+Fock.sq (wedge y x) =
    3-selfEnergy y+cutOverlap x y by linarith only [h.three_gain]] at e
  push_cast at e
  exact e

lemma gain_scalar {b c F S T : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (hle : b ≤ 3*c+2)
    (hl : (c+2)*(F-1) ≤ c*T)
    (hs : 2*(b+c)*T ≤ b*(c+2)*S)
    (ht : (b+1)*(c+1)*c^2*T ≤ b*(c+2)*((c+1)^2*(3-S+T)-(4*c+3)*F)) :
    F ≤ (b+1)*(c+1)/(b+c+1) := by
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_left _ (show 0 < (3*c+2)*(c+2) by positivity)
  have a := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hle)
  have d := mul_le_mul_of_nonneg_left hs (sq_nonneg (c+1))
  linear_combination (c+1)*a + d + ht

theorem Worst.no_three (h : Worst 3 (2*b+1) (2*c) y x D)
    (hb : 1 ≤ b) (hle : b ≤ 3*c+2) : False := by
  have e := gain_scalar (b:=(b:ℝ)) (c:=(c:ℝ)) (by exact_mod_cast hb) (by positivity)
    (by exact_mod_cast hle) (h.three_lower hb) (h.three_self hb) (h.three_center hb)
  rw [← yang_single,h.sharp,factor,show (2*b+1)/2=b by omega,show 2*c/2=c by omega,
    show 3/2=1 by decide] at e
  exact (not_lt.mpr e) (lt_mul_of_one_lt_left (yang_pos ..) h.large)

theorem all_through_twelve {m n K : ℕ} (he : Fintype.card ι = 2*m)
    (hm : m ≤ 6) (hn : n ≤ m) (hk : K ≤ 2*n) :
    DensityBound ι (2*n) K (catalogue m n K) := by
  apply all_of_no_worst he hn hk
  intro p q r hh x y D h
  have hd := h.dim
  unfold Hard at hh
  have hp : p = 5 := by omega
  have hq : q = 3 := by omega
  have hr : r = 4 := by omega
  subst p q r
  exact Worst.no_three (b:=2) (c:=2) h.flip (by decide) (by decide)

end
end B26.Color
